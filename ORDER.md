# Which overlaps can coexist in a shortest superstring?

**The unrestricted ratio for length eight remains undecided here.** This local proof gives an exact description of optimal orders, a new bound on every Greedy run, a reduction to connected inputs and an infinite family showing why this bound alone cannot settle the problem.

Take a finite list I of N distinct eight-letter words. A cover is a string containing each word contiguously. Write O for the shortest cover length and G for the length produced by repeatedly joining a pair at a maximum available directed suffix-to-prefix overlap. Any tie order is allowed. Symbols are natural numbers so the alphabet size is unrestricted. The conjectured supremum G/O is 25/12. The [existing family](LENGTH-EIGHT.md) proves the lower bound.

## What counts as a simultaneous match?

Designate one occurrence of each input word in a shortest cover and list the words in order of their starting positions. For adjacent words x,y let k(x,y) be the longest suffix of x matching a prefix of y, measured in letters. Because x and y are distinct, k ranges from 0 to 7. Write gain(J) for the sum of k over consecutive pairs of an order J. Then

    O = 8N − max_J gain(J).

The proof goes both ways. Reading a cover from left to right, take the first available occurrence of a word still needed. The distance to the next chosen start is at least 8 − k. Conversely, any permutation can be spelled by appending just the unmatched part of each next word. In a shortest cover all these inequalities must be equalities. The first chosen word begins at the start, the last ends at the end, and the distance is exactly 8 − k at every step.

[Every optimum admits such a tight order, and every maximizing order is realized](LengthEight/ExactSteps.lean). The theorem `coexistence` allows any predicate on the order, including a specified list of consecutive pairs. A path can use at most one incoming and one outgoing contact per word, and cannot contain a directed cycle. This statement concerns one chosen occurrence per input. A string may have extra occurrences. No assumption requires a Greedy piece to stay together in the optimum.

There are [additional necessary inequalities](LengthEight/BlockOrder.lean). Write AB for the overlap of the last word of a nonempty block A with the first of block B. In a maximizing order split into three nonempty blocks A,B,C, moving B to either end gives

    AC + max(CB, BA) ≤ AB + BC.

In four blocks A,B,C,D, interchanging B and C gives

    AC + CB + BD ≤ AB + BC + CD.

In particular, if x precedes y with a nonempty block between them, some outgoing match from x to another word and some incoming match to y from another word must together be worth at least k(x,y). This last test is directional.

## A bound that uses the entire order

For each input word w, a period p means that positions p apart agree wherever both exist. A period need not divide eight. Define P(w) by the shortest period and D(k) by the length of a consecutive overlap.

| Shortest period | 1 | 2 | 3 | 4 | 5 | 6 | 7 or 8 |
|---|---:|---:|---:|---:|---:|---:|---:|
| P | 71 | 46 | 22 | 10 | 4 | 1 | 0 |

| Overlap k | 0 | 1 | 2 | 3 | 4 | 5 to 7 |
|---|---:|---:|---:|---:|---:|---:|
| D | 104 | 79 | 54 | 29 | 4 | 0 |

For **every** Greedy run and **every** maximizing order J, [linear_bound](LengthEight/PathSlack.lean) and [realize_best](LengthEight/OptimalOrder.lean) give

    12G + 104 + Σ_J D(k) ≤ 25O + Σ_I P(w).

This holds with 8N − gain(J) in place of O for any permutation J. Thus a violation requires the total period charge to exceed 104 plus the transition charges in every optimal order. A single optimal order passing the test suffices to bound all runs. In particular, [no_short_period](LengthEight/PeriodicBound.lean) proves 12G + 104 ≤ 25O whenever no word has period one through six. Overlaps between different words can still be arbitrarily numerous.

### How the bound is proved

1. [Split the run](LengthEight/SixPhase.lean) just after all seven-letter joins, obtaining L, and again just after the six-letter joins, obtaining M. The maximum available overlap cannot increase. Each piece of L spells a trail whose consecutive eight-letter windows partition the input.
2. [Price the six-letter strings](LengthEight/SixValue.lean). Working backward from the final Greedy output gives two saved lengths per piece of M. Together they sum to twice the later savings. The [rebate inequality](LengthEight/Rebate.lean) splits the savings into incoming and outgoing credits. A piece b asks for max(23, floor((196 − 13|b|)/2)) less its incoming credit, truncated at zero. For a six-letter string z, take the largest ask after deducting 25 for each letter of z outside a suffix matching the start of b, with zero always available. The resulting F is between 0 and 46 and rises by at most 25 per one-letter shift.
3. For a piece w, put p = F(first six letters) and q = F(last six letters). Its two candidate costs are 25|w| + p − 150 − q and 12|w| − max(0,23 − p) − max(0,q − 23). [The smaller cost](LengthEight/Blended.lean) is subadditive under a six-letter join. On M the costs pay for 12G except for a possible charge R6 on self-overlaps. It is max(0,150 − 13|w|) for a six-letter border, otherwise max(0,125 − 13|w|) for a five-letter border, and zero otherwise. A border is a common prefix and suffix.
4. [Lift F](LengthEight/LiftBridge.lean) to a function H on seven-letter strings. Use F on the last six letters when the string ends a piece of L. Otherwise use 25 plus F on the first six. The range is 0 to 71 and the rise is at most 25 per shift. Charge each input 25 plus H at its start minus H at its end. Summing along each trail cancels the internal H terms. [The only possible excess cost on L](LengthEight/ShortBorders.lean) is R7 on closed trails whose first and last seven letters coincide. At lengths 8 through 13 its values are 25, 50, 45, 32, 19 and 6 respectively. It vanishes elsewhere.
5. Summing the same input prices in order J introduces transition terms 175 + H(end of x) − 25k − H(start of y). A shift argument makes each nonnegative. The range of H gives a lower bound of 104 − 25k, hence D(k). The ends contribute at least 175 − 71 = 104. This proves the stronger bound with Σ_L R7 + Σ_M R6 on the right in place of Σ_I P. A border forces periodicity in the original windows. [Spreading the costs back to those windows](LengthEight/PeriodicBound.lean), with a reserve for newly joined short pieces, proves the displayed bound.

[PathCuts](LengthEight/PathCuts.lean) gives an order-independent sufficient condition. Assign inputs to groups and give each group an entry charge and an exit charge. Every crossing must have D at least the exit charge of its source plus the entry charge of its target. If maximum entry plus maximum exit is at most 104, the path covers one pair of charges per represented group, even on revisits. These charges can pay the period costs.

## Two infinite tests

**The two-way match problem is resolved for the repeated pairs.** Use ABCDABCD and CDABCDAB with a fresh alphabet for each of n pairs. The previous [assignment test](PASSAGES.md) can count both six-letter overlaps of each pair. In one order at least n−1 transitions cross alphabets, with overlap zero. The total saving is at most 6n and grouping the pairs attains it. [PairOrder](LengthEight/PairOrder.lean) proves O = 10n. The two directed overlaps force at least 12 units of combined end savings per pair in the Greedy ledger. [PairGreedy](LengthEight/PairGreedy.lean) proves **every Greedy run is optimal**, G = O = 10n.

**The new sufficient test fails even with an optimal order.** In the sharp family with r blocks there are 12r inputs, O = 12r + 7 and worst G = 25r. The only way to attain O is to match seven letters at every step. [SharpOrder](LengthEight/SharpOrder.lean) proves that the input charge is at least 40r while all transition charges vanish. [PriceLimit](LengthEight/PriceLimit.lean) proves a stronger failure on this connected family. Every admissible H gives zero transition terms in every maximizing order. A legal decomposition into the two rings per block has Σ_L R7 = 32r, already greater than 104 at r = 4. Even the test using actual residual charges fails. The earlier family-specific proof bounds every run. This proves that the order test misses some safe inputs. It leaves the proposed ratio intact.

## What remains

If two groups have zero overlap in both directions across the split, [optimal lengths add](LengthEight/SplitOrder.lean) and [every Greedy length splits into two attainable Greedy lengths](LengthEight/ZeroSplit.lean). Cross-group joins can occur only at zero, when all further joins save nothing. A violation on the union therefore gives a violation on one side.

[remaining_iff](LengthEight/ConnectedOrder.lean) reduces the unrestricted decision to excluding a connected witness that fails both the previous tests and the new order test. The class in `union_exact` includes inputs passing an earlier test or the residual order test. It also includes inputs whose every connected distinct sublist passes one of those tests. Its supremum is exactly 25/12 because it contains the sharp family. No proof here excludes every connected witness. The sharp family explains why control of short closed trails and the savings forced on their neighbors is still needed even with complete knowledge of the optimal order.

## Reproduction

Run `./verify-eight.sh` and `./verify.sh` from the extracted archive using the pinned Lean version. The former checks 323 theorem dependency reports, including the 132 new ones, and scans for forbidden proof shortcuts. The latter checks 14 base results. The optional table audit is `python3 experiments8/audit_stars.py`. Independent replay uses `python3 replay-eight.py /path/to/Indago/Check.lean` with the external Indago checker. The [checker source](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean) is external to the archive. The log is in verification-order.txt. A successful kernel check verifies the stated propositions with all their hypotheses. In particular, the older table coverage conditions discussed in SHARED-CYCLES.md remain explicit wherever used. Earlier notes describe previous snapshots.
