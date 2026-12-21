import deeper
from deeper import *
seen=set()
def merge_letters(W,lim):
 if lim<=0:return
 alphabet=set(''.join(W))
 for a,b in combinations(sorted(alphabet),2):
  Q=[w.replace(a,b) for w in W]
  if any(set(w)<=set(Q[0][:7]) for w in Q):continue
  t=canonword(tuple(map(canon,Q)))
  if t in seen or not compatible(Q,8):continue
  seen.add(t)
  solve(Q,lim)
deeper.solve=merge_letters
for n in range(2,6):
 deeper.search(n)
 print('Letter identifications',n,len(seen),flush=True)
