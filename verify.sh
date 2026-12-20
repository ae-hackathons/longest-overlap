#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
lean --version
lake build Overlap
report=$(lake env lean -DautoImplicit=false -DwarningAsError=true Overlap.lean)
printf '%s\n' "$report"
for name in forced_overlap sharp realizes ceiling ceiling8 ceiling9 family ratio uniform_gap bound8 bound9 eight nine every_length
do
  expected="[propext, Classical.choice, Quot.sound]"
  if [ "$name" = "forced_overlap" ]; then expected="[propext, Quot.sound]"; fi
  printf "%s\n" "$report" | grep -Fxq "'Overlap.$name' depends on axioms: $expected"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Overlap.lean Overlap/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'All fourteen checks passed.'
