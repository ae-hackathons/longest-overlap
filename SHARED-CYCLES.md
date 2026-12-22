# When several short cycles meet a longer one

[The next proof](EXCHANGE.md) removes the private-letter requirement for a family of five-step attachments. It also gives results for other host lengths and a test on short open trails.

**Status.** The unrestricted length-eight supremum is still undecided here. The exact value on the class `Separated` below is **25/12**, proved in Lean. A separate computer-assisted argument excludes every single host of at least six steps with any mixture of attached cycles of one through six steps. Its finite enumeration and the reduction to that enumeration have not been fully formalized in Lean.

The [touching-host follow-up](TOUCHING.md) handles unbounded connected groups with four- and six-step attachments, plus three patterns with a private letter and a five-step attachment. It extends the input class covered by the exact result.

## What is being bounded?

Given distinct eight-letter words, repeatedly join two different current words using the longest available suffix-to-prefix match. Ties are unrestricted. Write G for the final length, O for the shortest length containing all the input words, and N for the number of inputs. The target is 12G ≤ 25O for every input and every run. The [earlier family](LENGTH-EIGHT.md) already approaches equality.

Each input is an edge from its first seven symbols to its last seven. After all seven-letter joins, we have trails of distinct edges. A trail of p edges spells p + 7 letters. A closed trail has the same first and last seven symbols. We call a closed trail chosen as a center a host. Each attachment is a different closed trail sharing at least one seven-symbol vertex with the host. The attachments can also meet each other. Each edge belongs to just one trail.

The following bounds concern the **entire residual list** or a partition of it. They allow every subsequent merge order, including merges between groups. For an input-level guarantee we must cover every residual list it admits. [Reduction](LengthEight/Reduction.lean) proves how to pass between these statements and runs on the original input.

## Results proved in Lean

| Shape of the residual list | Bound or test | File |
|---|---|---|
| One host of at least 6 steps, at most 7 attachments of lengths 1–6 | 12G ≤ 25O | [Decision](LengthEight/Decision.lean) |
| One host of 6 or 7 steps, any number of attachments of lengths 1–6 | 12G + 1 ≤ 25O | [Host](LengthEight/Host.lean) |
| Two hosts of at least 6 steps each, all attachments of lengths 1–3 | 12G + 7 ≤ 25O | [Decision](LengthEight/Decision.lean) |
| Two hosts of at least 4 steps each, all attachments of lengths 4–6 | 12G + 7 ≤ 25O | [Forest](LengthEight/Forest.lean) |
| Any number of hosts of at least 336 steps, attachments of lengths 4–6 | Each group pays its full cost | [Round](LengthEight/Round.lean) and [Forest](LengthEight/Forest.lean) |
| Hosts of at least 7 steps, one attachment length per host in 1–6, average at least 21/5 attachments per host | 12G + 175 ≤ 25O | [Uniform](LengthEight/Uniform.lean) |
| Any number of groups as in the fourth row, cross-group input overlaps at most 3 in either direction | 12G ≤ 25O | [Separated](LengthEight/Separated.lean) |

**Why spacing works.** Choose a contact site for each attachment around the host. Two attachments of the same length q must be at least 8 − q steps apart in both directions. Otherwise the two periodic words agree on q successive letters. Repeating these letters gives the same eight-letter edge in both trails, violating distinctness. [Spacing](LengthEight/Spacing.lean) proves the collision and [Uniform](LengthEight/Uniform.lean) sums the gaps, including the wrap. For a host of p ≥ 7 steps with t attachments of length q we get p ≥ (8 − q)t, so p + qt ≥ 8t. Across k hosts and T attachments the input count satisfies N ≥ 8T. Even before counting later savings, G ≤ N + 7(k + T) and O ≥ N + 7. Thus

    12G + 175 + 20T + 13(N − 8T) ≤ 25O + 84k.

This also covers sparser configurations when N − 8T is large enough. Hosts may share vertices, and q can differ between hosts.

**How later merges help.** [Credit](LengthEight/Credit.lean) records the overlap used at each end of each residual piece, writing s for their sum. Each join is counted at both ends. A piece of p steps contributes 84 − 13p − 6s to the difference 12G − 25N. The whole list may therefore spend 175 units since O ≥ N + 7. A pair of pieces receives at least the sum of its two directional maximum overlaps in recorded savings, even if the two never merge directly.

For attachment lengths q and r at equal or adjacent sites, [Contacts](LengthEight/Contacts.lean) forces q + r + s₁ + s₂ ≥ 14. For q in 4–6, [FourSlots](LengthEight/FourSlots.lean) uses this and spacing to cap the contribution in any four consecutive sites at 51. There can be at most one 4, two 5s and two 6s. Low savings force additional separation. In the largest possible count pattern each two-site half contains a 5 and a 6, requiring at least three savings per half. Summing the four-site bound counts every attachment four times. With the host included the cost is at most 84 − p/4.

For shorter periods [Arcs](LengthEight/Arcs.lean) bounds the two endpoint contributions on an arc of d steps by 26d with a possible extra 25 in explicitly listed cases. [Rim](LengthEight/Rim.lean) adds the arcs in cyclic order. Each endpoint is counted twice. There is no extra charge for lengths 1–3 alone. For general mixtures, allocating 13 units per attachment suffices, so seven attachments fit within 84 + 7 × 13 = 175.

**An independent lower bound on O.** At each level t from 1 through 7, label the original inputs so that any overlap of length at least 8 − t forces equal labels. Let cₜ count distinct labels at that level. [Levels](LengthEight/Levels.lean) proves

    O ≥ N + c₁ + c₂ + … + c₇.

Scan a cover from the left, removing an input when first seen. When its label disappears from the remaining inputs at level t, the next remaining word must start at least t + 1 positions later. If several levels lose a label at once, the largest such t pays for all of them. The last word has eight positions available. This proves the bound without counting space twice. For k groups separated by overlaps of at most three, the first four levels each allow k labels. The resulting 100k units cover the cost of k groups at up to 84 each.

[Forest](LengthEight/Forest.lean) permits sums and permutations of group certificates. [Separated](LengthEight/Separated.lean) requires every residual decomposition to meet either the earlier structural criterion or a forest budget covered by 175 or by 25 times the sum of label counts. The theorem `separated_exact` combines this upper bound with the earlier family. This definition uses no optimum or greedy output. The uniform-period result is a separate sufficient test.

## A failed strengthening, checked in Lean

One might try to prove 12G ≤ 25N for every group so that the costs always add. [ExampleStar](LengthEight/ExampleStar.lean) disproves this. Take all eight-letter windows of the three words below, encoding B, C, D, H by 0, 1, 2, 3.

    DCBCHCBCDCBCHCB
    BCDCBCDCBCD
    DCBCHCDCBCHCD

There are 18 distinct inputs. The two shorter cycles meet the host at CBCDCBC and CDCBCHC. Join the second word to the first with overlap D, then append the third with zero overlap. Lean verifies the full greedy run, including assembly from individual inputs. Its length is 38, giving 12 × 38 = 456 > 450 = 25 × 18. The cover CBCDCBCDCBCHCDCBCHCBCDCBC is optimal at 25 letters. The actual ratio 38/25 is well below 25/12.

## Mixed lengths and the remaining formal gap

For p ≥ 8 choose one contact per attachment and slide an eight-site window around the host. The following argument supplies the hypothesis `Mixed.LocalCoverage` of [Mixed](LengthEight/Mixed.lean) externally.

1. Read 16 consecutive letters of the periodic host. Sites 1 through 8 each start a seven-letter vertex, with one padding letter on either side of the union. Even across the wrap every eight-letter substring is a host edge. At a site i with period q force equality of letters i+j and i+j+q for 0 ≤ j < 7−q. A period cannot occur twice there by spacing.
2. Give each forced equality class its own symbol. Any actual host identifies some of these symbols. The q-letter base at the site determines the q edges of the attachment by repetition. Reject a repeated attachment edge or a match with a host edge. Further identifications preserve equality, so rejection is permanent, even on a partial block. Host-to-host duplicates are allowed in this test, enlarging the search.
3. [The checker](experiments8/audit_stars.py) enumerates every subset of the six periods, then every sequence of eight surviving choices with prefix pruning. It finds 10,468 decorated blocks. Encode a site by its smallest period or zero when empty. This yields 7,432 eight-digit patterns, allowing leading zeroes.
4. For every attachment the seven-letter endpoint is one of the q cyclic phases of its base. A suffix-prefix match between endpoints is still a match after identifying symbols. For any disjoint matching of pairs, the sum of both directional overlaps over its pairs bounds the total savings s from below. For each pattern the checker tests that the raw sum of 84 − 13q minus six times these savings is at most the row cap. It branches on phases and computes maximum-weight matchings by subsets. A branch ends as soon as its partial matching suffices for every continuation. Of the blocks, 8,406 require savings. The check visits 1,302,046 phase branches and separately regenerates all table rows.
5. The source and destination potentials depend only on the first and last seven digits respectively. The checker verifies consistency across 2,922 states. Consecutive windows give consecutive states, returning to the first after p shifts. [StarTable](LengthEight/StarTable.lean) checks every inequality 9 × cap + source ≤ 920 + destination by kernel reduction. In [Mixed](LengthEight/Mixed.lean) the potentials cancel and every attachment is counted eight times. The total attachment cost is at most 115p/9. Adding the host gives at most 84 − 2p/9.

Thus the computer-assisted bound covers one host of any length p ≥ 6, with the smaller lengths handled directly in Lean. It also covers two hosts of at least eight steps each. **Lean proves the table arithmetic and the implication from valid local rows.** It does not prove that every actual configuration supplies those rows. The separate Python check and the reduction above are still required. In particular `all_lengths`, `Mixed.two_mixed` and `mixed_funded` take an explicit hypothesis.

The unrestricted gap includes systems of many small, mutually touching hosts, short cycles attached through other short cycles, and residual lists with short open trails. A counterexample to a local inequality does not decide the global question.

## Reproduction

Use Lean 4.35.0 and Python 3.10 or later. Run the following from the unpacked directory.

```sh
./verify-eight.sh
./verify.sh
python3 experiments8/audit_stars.py
```

The [verification log](verification-eight.txt) also includes an optional Indago replay, described in [the earlier notes](LENGTH-EIGHT.md). The audit uses only the Python standard library. The proof has no Mathlib dependency.
