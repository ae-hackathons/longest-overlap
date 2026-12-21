#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
unset LEAN_PATH
lean --version
lake build LengthEight
report=$(lake env lean -DautoImplicit=false -DwarningAsError=true LengthEight.lean)
printf '%s\n' "$report"
for name in ledger paired_ceiling six_ceiling exact_reduction \
  girth_six necessary_cycle Eight.family_exact Eight.fifteen \
  Eight.palette_exact Eight.unrestricted_iff exit_sum open_count \
  universal combined hybrid_exact necessary_local \
  structured_exact structured_bound sharper_reduction comparison \
  eleven_fourths Stars.near Stars.spaced Stars.four_slots \
  Stars.round_star Stars.two_stars Stars.tiny Stars.two_tiny \
  Stars.seven_attachments Stars.required_mix Stars.small_host Stars.long_funded \
  Stars.protected_exact Stars.necessary Stars.table_ok Stars.entry_ok \
  Stars.Mixed.priced Stars.Mixed.from_receipts Stars.Mixed.two_mixed Stars.all_lengths \
  Stars.mixed_funded Stars.ExampleStar.local_obstruction Stars.multilevel Stars.separated_bound \
  Stars.separated_exact Stars.required_budget Stars.separated_groups Stars.occupancy \
  Stars.uniform_size Stars.packed Stars.many_hosts Stars.dense
do
  expected="[propext, Classical.choice, Quot.sound]"
  case "$name" in Stars.table_ok)
    grep -Fxq "'Overlap.$name' does not depend on any axioms" <<< "$report"
    continue;;
  ledger|comparison|eleven_fourths|Stars.near|Stars.spaced|Stars.entry_ok) expected="[propext, Quot.sound]";; esac
  grep -Fxq "'Overlap.$name' depends on axioms: $expected" <<< "$report"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Overlap.lean Overlap/*.lean LengthEight.lean LengthEight/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'All 52 length-eight checks passed.'
