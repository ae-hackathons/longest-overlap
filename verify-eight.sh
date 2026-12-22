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
  Stars.uniform_size Stars.packed Stars.many_hosts Stars.dense \
  Stars.traceEnds Stars.Cuts.checked Stars.Cuts.detected Stars.Cuts.normalize \
  Stars.Cuts.mark_agrees Stars.Cuts.free_check Stars.Cuts.source Stars.Cuts.free_cost \
  Stars.attachments Stars.cluster_cost Stars.cluster_bound Stars.network_bound \
  Stars.network_levels Stars.extend_separated Stars.admissible_exact Stars.necessary_network \
  Stars.cluster_six Stars.cluster_sharp Stars.Five.obstruction Stars.traceTokens \
  Stars.fifthCheck Stars.private_paid Stars.mixture_cost Stars.mixture_bound Stars.mixed_exact Stars.Double.two_host_sharp \
  Stars.Exchange.token_perm Stars.Exchange.net Stars.Exchange.incompatible \
  Stars.Exchange.Credit.realize Stars.Exchange.touching Stars.Exchange.nearby \
  Stars.Exchange.five Stars.Exchange.six_common Stars.Exchange.by_site \
  Stars.Exchange.label_chain Stars.Exchange.shared_fives Stars.Exchange.fives_bound \
  Stars.Exchange.Budget.result Stars.Exchange.Budget.cover Stars.Exchange.nine_near \
  Stars.Exchange.ordered_three Stars.Exchange.three_cost Stars.Exchange.longer \
  Stars.Exchange.near_host Stars.Exchange.seven_impossible Stars.Exchange.shape6 \
  Stars.Exchange.islands_bound Stars.Exchange.too_short Stars.Exchange.lower25 \
  Stars.Exchange.cell Stars.Exchange.price_cost Stars.Exchange.adjusted_bound \
  Stars.Exchange.open_bound Stars.Exchange.open_only Stars.Exchange.no_hazard \
  Stars.Exchange.short_opens Stars.Exchange.remaining Stars.Exchange.extended_exact \
  Stars.Exchange.gap_bound Stars.Exchange.exact_penalty Stars.Exchange.cost_needed \
  Stars.Exchange.sparse Stars.Exchange.broader_exact Stars.Exchange.any_two \
  Stars.Exchange.any_three \
  Stars.Exchange.route_bound Stars.Exchange.bounded_walks \
  Stars.Exchange.obstruction Stars.Exchange.isolated \
  Stars.Exchange.cascade_needed Stars.Exchange.open_barrier \
  Stars.Exchange.local_of_cascade Stars.Exchange.single_budget \
  Stars.Exchange.input_obstruction Stars.Exchange.routed_exact \
  Stars.Exchange.diagonal Stars.Exchange.district_data \
  Stars.Exchange.districts_bound Stars.Exchange.certified_bound \
  Stars.Exchange.covered_exact Stars.Exchange.residual_obstruction \
  Stars.Passage.cover_walk Stars.Passage.regular_trail Stars.Passage.short_cycle \
  Stars.Passage.same_checked Stars.Passage.close_opposite Stars.Passage.join_state \
  Stars.Passage.split_regular Stars.Passage.bridge_checked Stars.Passage.five_cost \
  Stars.Passage.crossing Stars.Passage.paid Stars.Passage.regular_bound \
  Stars.Passage.shortcut Stars.Passage.rates_le Stars.Passage.indirect \
  Stars.Passage.five_rate Stars.Passage.visit Stars.Passage.perturbation \
  Stars.Passage.split_finish Stars.Passage.residual_mix Stars.Passage.low_overlap \
  Stars.Passage.tax_distance Stars.Passage.required_tax Stars.Passage.no_regular \
  Stars.Passage.remainder_size Stars.Passage.forest_complement Stars.Passage.joint_checked \
  Stars.Passage.shape Stars.Passage.pairs_cost Stars.Passage.pairs_bound \
  Stars.Passage.shortcut6 Stars.Passage.share_cost Stars.Passage.costP \
  Stars.Passage.long_indirect Stars.Passage.rebate_bound Stars.Passage.schedule_bound \
  Stars.Passage.shortage_bound Stars.Passage.single_link Stars.Passage.double_needed \
  Stars.Passage.best_exists Stars.Passage.optimal_cycle Stars.Passage.extend_route \
  Stars.Passage.duality Stars.Passage.endpoints Stars.Passage.demand_type \
  Stars.Passage.matching_bound Stars.Passage.matching_needed Stars.Passage.chain_risk \
  Stars.Passage.independent_needed Stars.Passage.six_needed Stars.Passage.input_risk \
  Stars.Passage.excludes Stars.Passage.combined_exact Stars.Passage.joint_obstruction \
  Stars.Passage.Stress.expensive_safe Stars.Passage.Stress.capacity Stars.Passage.Stress.method_limit \
  Ordered.realizes_hit Ordered.best_hit Ordered.overlap Ordered.spell_order \
  Ordered.spell Ordered.advance Ordered.order Ordered.move_uniform \
  Ordered.best_length Ordered.realize_best Ordered.optimum_order Ordered.best_exists \
  Ordered.linear_iff Ordered.ask_le Ordered.paid_part Ordered.check_cross \
  Ordered.price_spec Ordered.price_lift Ordered.both_of_mem Ordered.charge_piece \
  Ordered.pre_first Ordered.post_last Ordered.step_mid Ordered.raised_lift \
  Ordered.mass_eq Ordered.raised_eq Ordered.level_bound Ordered.closed_le \
  Ordered.join_max Ordered.max_next Ordered.Stage.long Ordered.Stage.run \
  Ordered.split_step Ordered.divide Ordered.pre_append Ordered.post_append \
  Ordered.joined_mass Ordered.conserve Ordered.unique5 Ordered.post_bound \
  Ordered.layer_bound Ordered.join_floor Ordered.floor_join Ordered.floor_mono \
  Ordered.charge_flank Ordered.funded_bound Ordered.reduced_bound Ordered.on_infix \
  Ordered.from_border Ordered.save_merged Ordered.save_stage Ordered.weight_le \
  Ordered.charged_period Ordered.seven_charge Ordered.six_charge Ordered.raw_charge \
  Ordered.periodic_bound Ordered.no_short_period Ordered.transfer_step Ordered.slack_path \
  Ordered.slack_lower Ordered.gap_le Ordered.lower_floor Ordered.ordered_bound \
  Ordered.linear_bound Ordered.Tight.head Ordered.tight_from_visits Ordered.every_optimum \
  Ordered.realize_tight Ordered.every_best Ordered.coexistence Ordered.last_change \
  Ordered.cuts_pass Ordered.path_result Ordered.cut_bound Ordered.affine \
  Ordered.palette Ordered.disjoint_gap Ordered.colors_paid Ordered.pair_size \
  Ordered.paired Ordered.pair_gain Ordered.pair_saves Ordered.pair_exact \
  Ordered.heavy_pool Ordered.heavy_input Ordered.sharp_path Ordered.order_limit \
  Ordered.sufficient Ordered.test_of_order Ordered.ordered_exact Ordered.obstruction \
  Ordered.exit_append Ordered.link_left Ordered.link_right Ordered.gain_append \
  Ordered.compare_order Ordered.rotate_bound Ordered.skip_bound Ordered.triple_bound \
  Ordered.last_member Ordered.head_member Ordered.forced Ordered.run_infix \
  Ordered.run_covers Ordered.forced_savings Ordered.greedy_optimal Ordered.Cross.flip \
  Ordered.move_max Ordered.zero_finish Ordered.keep_cross Ordered.left_join \
  Ordered.zero_split Ordered.split_back Ordered.greedy_split Ordered.grow \
  Ordered.slice_gain Ordered.split_best Ordered.gain_cat Ordered.opt_split \
  Ordered.smaller Ordered.connected_witness Ordered.piecewise_bound Ordered.union_exact \
  Ordered.remaining_iff \
  Ordered.floor_length Ordered.tight_linked Ordered.slack_cap Ordered.full_saturation Ordered.closed_bill Ordered.witness_layers Ordered.price_limit
do
  expected="[propext, Classical.choice, Quot.sound]"
  case "$name" in Ordered.exit_append|Ordered.link_left|Ordered.link_right|Ordered.compare_order|\
  Ordered.head_member|Ordered.Cross.flip|\
  Stars.table_ok|Stars.Passage.bridge_checked)
    grep -Fxq "'Overlap.$name' does not depend on any axioms" <<< "$report"
    continue;;
  Ordered.move_uniform|Ordered.pre_first|Ordered.Tight.head|Ordered.last_member|\
  Ordered.run_infix|Ordered.run_covers|\
  Stars.Cuts.free_check|Stars.extend_separated) expected="[propext]";;
  Ordered.best_hit|Ordered.both_of_mem|Ordered.post_last|Ordered.mass_eq|\
  Ordered.join_max|Ordered.max_next|Ordered.Stage.long|Ordered.Stage.run|\
  Ordered.split_step|Ordered.divide|Ordered.pre_append|Ordered.post_append|\
  Ordered.joined_mass|Ordered.conserve|Ordered.unique5|Ordered.join_floor|\
  Ordered.floor_join|Ordered.floor_mono|Ordered.on_infix|Ordered.from_border|\
  Ordered.save_merged|Ordered.save_stage|Ordered.gap_le|Ordered.affine|\
  Ordered.palette|Ordered.pair_size|Ordered.pair_saves|Ordered.gain_append|\
  Ordered.rotate_bound|Ordered.skip_bound|Ordered.triple_bound|Ordered.forced|\
  Ordered.move_max|Ordered.zero_finish|Ordered.keep_cross|Ordered.zero_split|\
  Ordered.grow|Ordered.slice_gain|Ordered.gain_cat|\
  Ordered.closed_bill|Stars.Passage.Stress.capacity|Stars.Passage.short_cycle|Stars.Passage.same_checked|Stars.Passage.joint_checked|\
  Stars.Passage.shape|Stars.Passage.pairs_cost|\
  Stars.Exchange.incompatible|Stars.Exchange.touching|Stars.Exchange.nearby|\
  Stars.Exchange.six_common|Stars.Exchange.by_site|Stars.Exchange.nine_near|\
  Stars.Exchange.ordered_three|Stars.Exchange.three_cost|Stars.Exchange.seven_impossible|\
  Stars.Exchange.shape6|Stars.Exchange.too_short|Stars.Exchange.any_two|\
  Stars.Exchange.any_three|Stars.Exchange.diagonal|\
  Stars.fifthCheck|Stars.private_paid|Stars.Cuts.checked|Stars.Cuts.normalize|Stars.Cuts.mark_agrees|Stars.Cuts.source|\
  ledger|comparison|eleven_fourths|Stars.near|Stars.spaced|Stars.entry_ok) expected="[propext, Quot.sound]";; esac
  grep -Fxq "'Overlap.$name' depends on axioms: $expected" <<< "$report"
done
if grep -En '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe)([^[:alnum:]_]|$)' Overlap.lean Overlap/*.lean LengthEight.lean LengthEight/*.lean; then
  echo 'Review flagged source.' >&2
  exit 1
fi
echo 'All 323 length-eight checks passed.'
