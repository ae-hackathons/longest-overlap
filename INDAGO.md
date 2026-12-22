# Verification record

## Length-eight extension

On 22 December 2026 a clean extraction of the [proof package](length-eight-proof.zip) passed both verification scripts. The [local replay](verification-eight.txt) checked 797 theorem declarations in 123 modules with zero rejections and zero kernel errors. After running both scripts, use `python3 replay-eight.py /absolute/path/to/Check.lean` with the checker linked below.

The separate Python checker regenerated 7,432 table rows. The [proof guide](SHARED-CYCLES.md) identifies the unformalized coverage argument. A successful replay of a conditional theorem leaves its hypotheses in place.

## Original construction

Lean 4.35.0 built the nine modules. [The verification log](verification.txt) lists the axiom dependencies of fourteen central results. They use only standard Lean axioms. The construction and inequalities have proofs independent of the demo.

On 20 December 2026 a separate local replay with [Indago's Check.lean at 5411ece](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) reported 87 theorem declarations, no module rejections and no theorem kernel errors. The diagnostic stream was empty. This is a local verification report. We have no hosted review or external endorsement.

After building with the stable toolchain, set CHECKER to the absolute path of the linked Check.lean file and run the following from the project directory.

```bash
modules=(Overlap.Windows Overlap.Rule Overlap.Words Overlap.Bounds Overlap.Circuits Overlap.Ceiling Overlap.Play Overlap.Unique Overlap)
args=()
for m in "${modules[@]}"; do
  part=$(printf '%s' "$m" | tr . /)
  args+=("$m=$PWD/.lake/build/lib/lean/$part.olean")
done
LEAN_PATH="" lean -Dlinter.deprecated=false --run "$CHECKER" "${args[@]}" > local-replay.json
```

The [JavaScript tests](test.cjs) exercise two complete traces on each of seven examples, reject a nonmaximum proposal and a wrong join, and check the construction for lengths 8 through 110. These checks cover the demo independently. They do not establish the infinite family.
