# Shared five-step attachments and short open trails

**The unrestricted value is unresolved in this work.** We prove a bound for any number of connected eight-step hosts with shared five-step attachments, classify the host lengths for a four-step and a five-step attachment, and derive a necessary condition on the original input. The last condition looks only at trails of at most seven edges. The lower-bound family still approaches 25/12.

[The follow-up](PASSAGES.md) removes the five-letter second match between distinct trails from the obstruction below. It also bounds repeated matches by a maximum-weight assignment and gives a verified limitation of that bound.

## Problem and scope

Take N distinct eight-letter words. At each merge join two current words with the largest available suffix-to-prefix overlap. All ties and both directions are allowed. Let G be the final length and O the shortest length containing every input. Our target is 12G ≤ 25O. Each input is an edge from its first seven letters to its last seven. A sequence of p consecutive edges spells a word of length p + 7. A trail uses each edge at most once. A closed trail has equal first and last seven letters. Two closed trails touch when they share a seven-letter window, including an internal one.

After the seven-letter merges, the remaining words partition the edges into trails. This is a residual list. The [reduction](LengthEight/Reduction.lean) and [accounting proof](LengthEight/Credit.lean) let us reason about every continuation, including merges across different groups. An input-level bound needs to cover every possible residual list, even when a particular run has an easy decomposition.

The main theorem [covered_exact](LengthEight/Districts.lean) proves that **the supremum on Covered is 25/12**. This class includes the earlier classes, inputs passing the direct test below, and inputs for which every residual list has one of the formal certificates in `Certified`. The [matching family](LengthEight/Family8.lean) has minimum length 12r + 7 and maximum greedy length 25r for every positive r. The theorem [residual_obstruction](LengthEight/Districts.lean) states what a counterexample would have to evade.

## A test before running Greedy

[InputTest](LengthEight/InputTest.lean) proves that **every counterexample has at least one of these patterns**.

1. Two edge-disjoint closed trails, each with one to six edges.
2. An open trail y with a six-letter border and at most four edges, or a five-letter border and at most two edges.
3. Open trails x, y, z with successive suffix-to-prefix matches of lengths k and j. Here x has at most seven edges, 4 ≤ k ≤ 6, and y and z are different. Either j = 6 and y and z have at most five edges combined, or j = 5 and both have one edge. The two matches must also satisfy the strict inequality below.

All the open trails in this test start where the input has more outgoing than incoming edges and end where it has more incoming than outgoing edges. A border is a common prefix and suffix. In item 3, x may coincide with y or z. The test imposes no disjointness condition between those open trails. All words in each trail must be distinct input edges.

For word length |w| in letters, define

    A(w) = floor(max(48, 248 − 13|w|) / 2)
    B(w) = 72 − floor(max(48, 247 − 13|w|) / 2)
    H(x,y,k) = 24 if x ≠ y and k = 6
               18 if x ≠ y and k = 5
                0 otherwise
    D(x,y,k) = A(y) + 25k − 175 − B(x) − H(x,y,k)

The strict inequality in item 3 is D(x,y,k) + max(0,D(y,z,j)) > 0. These are necessary conditions only. For example, a single input ABABABAB has a six-letter border and passes the second pattern. Greedy and the optimum both have length eight.

**Why the test works.** If item 1 fails, at most one short closed trail occurs in any residual list. Its cost is at most 71, and longer closed trails have nonpositive cost. The open-trail argument below allows cost 81 unless two successive matches exceed the stated threshold. Checking the possible lengths for those two matches yields items 2 and 3. The input degree conditions follow from [terminals](LengthEight/Obstruction.lean).

## The shared five-step theorem

Take any positive number of closed eight-step hosts. Order them so each after the first touches at least one earlier host. Each host must have a separate, assigned four-step closed trail touching it. Add **any number of five-step closed trails**, each touching at least one host. Multiple contacts and shared letters are allowed. Count each trail once. When these trails form the whole residual list, [shared_fives and fives_bound](LengthEight/SharedFive.lean) give

    12G ≤ 25N + 19
    12G + 156 ≤ 25O.

The second line uses O ≥ N + 7. The constant 19 is an upper bound. We have not shown it is sharp. The [partition rules](LengthEight/Frontier.lean) allow up to nine such groups even with extra contacts between groups, since 9 × 19 ≤ 175. More groups fit when other pieces have negative cost.

If the input edges in different groups have overlap at most six in both directions, [districts_bound](LengthEight/Districts.lean) allows **arbitrarily many** groups. For n groups it gives 12G + 6n ≤ 25O. An optimal cover must pay for moving between groups, giving O ≥ N + n by [multilevel](LengthEight/Levels.lean). The theorem does not require disjoint alphabets.

### How the bound is proved

**Account for merges.** A p-step trail contributes 84 − 13p to 12G − 25N before subsequent savings. Assign each later merge of overlap k to the two ends it uses, charging each k. If the left and right charges on a trail are l and r, subtract 6(l + r) from its contribution. For any pair a,b the overlap from a to b is at most

    max(a.r, b.l, min(a.l, b.r)).

[Credit](LengthEight/Credit.lean) proves this by reversing merges. [Exchange](LengthEight/Exchange.lean) proves that for each actual charged string of length three through five, the left and right counts agree. Choose a price of +2 or −2 for each such string, zero otherwise. Add the right price and subtract the left price from the savings credited to a trail. Across the full list this changes nothing.

**Use the actual strings.** If the two directional overlaps of a pair sum to at least five, [FivePairs](LengthEight/FivePairs.lean) proves that the pair can receive at least 32 units of credit. Six or more charged letters already suffice since each contributes at least 16/3. At exactly five, one direction has a tight overlap of at least three. One end pays its full length. The other trail carries at most two charged letters. We can price the tight string to raise the credit from 30 to 32. Opposite requests for the same price from disjoint pairs would give an overlap of at least three between two trails each carrying at most two charged letters. The displayed bound rules this out. Thus we can choose all requested prices together.

**Match attachments across hosts.** After rotation, the host and its four-step trail have cyclic bases `a m c d a m c x` and `a m c d`, with d ≠ x. [Spine](LengthEight/Spine.lean) recovers the common ordered triple (a,m,c) and one of the two remaining letters from each seven-letter window of the host. A new touching host shares that triple and at least one of the two letters. The assigned four-step labels d must be distinct, since a repeated one duplicates an input edge. Thus n hosts use at most n + 1 labels, with at most one outside those assigned to four-step trails.

[FiveSites](LengthEight/FiveSites.lean) checks every position where a five-step trail can touch the host. If m = a or m = c, it receives one of the host's two labels. The delicate positions are offsets 2 and 6. The lemma `diagonal` extends the common window one letter forwards or backwards around the five-cycle to recover a regular label. If m differs from both a and c, only a single exceptional type is possible, with base `c a a m c`. Two five-step trails of the same type or label would repeat an input edge. Either way, **at most one five-step trail is left unmatched in the whole group**.

A five-step trail matched to a four-step trail shares six consecutive letters with it. Their two directional overlaps sum to at least five. Their combined cost is at most 32 + 19 − 32 = 19. The eight-step host contributes −20, giving a total of at most −1. An unpaired host with its four-step attachment contributes at most zero by [pair_budget](LengthEight/Budget.lean). The one possible leftover five-step trail costs at most 19.

## Other host lengths

This table assumes **one closed four-step trail and one closed five-step trail** both touch the same closed host, all with disjoint input edges. The results for six and eight describe whole residual lists under the stated grouping conditions.

| Host steps | Lean result |
|---|---|
| 1–5 | [Impossible](LengthEight/Frontier.lean) because an input edge repeats. |
| 6 | [Forced form](LengthEight/SixShape.lean) up to rotation, with bases `a m a a a m`, `a m a a`, `a a m a m` and a ≠ m. Each five-letter window determines (a,m). Distinct groups have different pairs because of the four-cycle. [For n such groups](LengthEight/SixIslands.lean), O ≥ N + 3n and 12G + 18n ≤ 25O. |
| 7 | [Impossible](LengthEight/Seven.lean) by checking the possible relative positions and excluding repeated input edges. |
| 8 | The connected-group theorem above permits extra five-step trails. |
| 9 | [Every valid placement](LengthEight/Nine.lean) forces the four- and five-step trails to share six letters. |
| 9 and above | [Each triple](LengthEight/OtherHosts.lean) contributes at most −5. These triples may be combined freely. |

More generally, two touching closed trails of at least 12 steps combined have nonpositive cost. Any three closed trails with one touching the other two have cost at most −5 if they take at least 19 steps combined. At exactly 19 steps the cyclic order of the two contacts forces at least two charged letters. At 20 steps or more even the unadjusted cost is at most −8. These are the lemmas `any_two` and `any_three`.

## Open trails and chains of matches

We can use the closed-trail bounds alongside arbitrary open trails. Let d be a bound supplied by [Sections](LengthEight/Frontier.lean) for the closed trails, with d = 0 for the empty list. For each open x take the largest positive D(x,y,k) over open y and directed matches of length k ≤ 6, including y = x. Use zero if none is positive. Call this value e(x), and use zero for closed trails. [Exact_penalty](LengthEight/Exceptions.lean) proves

    12G + 103 ≤ 25O + d + Σ e(x).

For self matches e is bounded by 46. For distinct trails a match contributes at most 22, or at most 3 when k ≤ 5. Thus if all residual trails are open, a counterexample needs at least three positive sources. The same arithmetic in `sparse` gives at least five sources if all self contributions vanish, and at least 35 when only distinct five-letter matches contribute.

**Proof idea.** Give each seven-letter vertex a value F between 0 and 72. Let each input edge from u to v cost 25 + F(u) − F(v). We make sure the value rises by at most 25 per edge, so skipping unused windows never increases the bill. Summing over the cover cancels internal values and costs at most 25(O − 7) + 72 = 25O − 103. The values also cancel on closed trails. [OpenMass](LengthEight/OpenMass.lean) constructs F by taking the largest permissible offer from open trail starts, discounted by 25 per missing letter. [OpenPrice](LengthEight/OpenPrice.lean) uses the overlap bound on charged ends to finance the discounts H. [OpenBound](LengthEight/OpenBound.lean) combines both accounts.

**Passing costs along a chain.** A match may have negative D. This can pay for a later positive one. Choose nonnegative integer amounts t(x) and offsets f(x) between 0 and K, with K ≤ 103. For every directed match between open trails require

    D(x,y,k) + f(y) ≤ t(x) + f(x).

[Walks](LengthEight/Walks.lean) proves 12G + 103 ≤ 25O + d + Σ t(x) + K. It also proves that suitable offsets exist exactly when every finite walk has accumulated cost at most K. Compute the walk cost backwards from zero by adding D − t(x) at each step and replacing negative results by zero. The walk can revisit a trail. It is a constraint on matches, independent of which merges Greedy actually uses.

If no two consecutive matches have a positive second cost and a positive combined cost, taking f(x) = e(x) on the list and t = 0 works with K = 22. A positive self match would violate the two-match test by repeating itself. Hence [isolated](LengthEight/Chains.lean) proves 12G + 81 ≤ 25O + d even for arbitrarily many isolated positive matches. With only open trails, [open_barrier](LengthEight/Chains.lean) requires all three conditions simultaneously for a counterexample. It needs three or more positive sources, a violating pair of successive matches, and a finite walk with cost above 103 at t = 0.

## What is missing

An input may have two short closed trails with disjoint edges, repeated positive self matches, or longer interacting chains of open matches. Some configurations connect host groups through attachments without connecting the hosts themselves. We have no proof that every residual list in these cases admits a certificate, and no legal run has been found that beats 25/12. The equivalence [unrestricted_iff](LengthEight/Supremum.lean) still requires eliminating every such run or exhibiting one.

## Reproduce

Use Lean 4.35.0. Run `./verify-eight.sh` and `./verify.sh` in the extracted [source package](length-eight-proof.zip). The [log](verification-eight.txt) reports the named axiom checks and separate Indago replay. The results above do not depend on the earlier external mixed-length enumeration.

The exploratory [missing-window search](experiments8/search_holes.py) runs with `python3 experiments8/search_holes.py`. It tries hosts of 8–12 steps with one or two side cycles of 1–6 steps and omits one to three edges. The run counted 382,535 template and deletion choices, including equivalent ones, and returned no candidate. It restricts attachment locations, letter identifications and repeated-copy merge schedules. These trials are separate from the Lean proof and do not establish an upper bound.
