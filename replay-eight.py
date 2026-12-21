"""Optional local Indago replay after ./verify-eight.sh. Pass the path to Check.lean."""
import json, os, pathlib, re, subprocess, sys, tempfile
root = pathlib.Path(__file__).resolve().parent
sources = {str(p.relative_to(root).with_suffix('')).replace('/', '.'): p
           for pattern in ('Overlap.lean', 'Overlap/*.lean', 'LengthEight.lean', 'LengthEight/*.lean')
           for p in root.glob(pattern)}
order = []
def add(name):
    if name in order:
        return
    for dep in re.findall(r'^(?:public )?import\s+([\w.]+)', sources[name].read_text(), re.M):
        if dep in sources:
            add(dep)
    order.append(name)
for name in sorted(sources):
    add(name)
args = [m + '=' + str(root/'.lake/build/lib/lean'/(m.replace('.', '/')+'.olean')) for m in order]
lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=root, text=True).strip()
with tempfile.TemporaryDirectory() as work:
    proc = subprocess.run([lean, '-Dlinter.deprecated=false', '--run',
                           str(pathlib.Path(sys.argv[1]).resolve()), *args],
                          cwd=work, check=True, stdout=subprocess.PIPE, env=dict(os.environ, LEAN_PATH=''))
modules = json.loads(proc.stdout)['modules']
assert set(order) == {mod['module'] for mod in modules}
for mod in modules:
    assert not mod['rejections'], mod['module']
decls = [d for mod in modules for d in mod['declarations']]
for d in decls:
    assert not d.get('kernel_error'), d['name']
print(len(modules), 'modules,', sum(t['kind']=='theorem' for t in decls),
      'theorems, zero rejections, zero kernel errors.')
