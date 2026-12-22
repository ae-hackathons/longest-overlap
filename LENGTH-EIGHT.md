# How far can longest-overlap Greedy go at length eight?

**The exact unrestricted supremum remains unresolved here.** The exact conclusion is 25/12 on the class below and on the broader classes in [Shared cycles](SHARED-CYCLES.md), [Touching hosts](TOUCHING.md), [Shared fives and open trails](EXCHANGE.md) and [Repeated overlaps](PASSAGES.md) and [Optimal order](ORDER.md). The old construction now has a matching upper bound for every tie order. The work also gives a necessary condition on any input beating 25/12. No claim of priority is made.

## What changed

The inputs are distinct words of length eight. Each greedy move joins two different live words using a longest available suffix-to-prefix overlap, with either direction and arbitrary tie choices. A cover contains every input as a contiguous substring. Write G for the greedy length and O for the minimum cover length. We allow every finite alphabet by coding letters as natural numbers. Any particular finite input uses only finitely many codes.

In the original family, start with ABBCABB and append XABBXABBCABB once per block, with a different fresh X in each block. Use all length-eight windows. For each positive block count r, the **minimum** is 12r + 7 and the **maximum over greedy runs** is exactly 25r. Greedy attains both. At r = 15 these numbers are 187 and 375. No finite member attains 25/12. Increasing r approaches it and beats every smaller rational number.

The previous result gave a particular bad run and an upper bound on an internal merge. A different run might assemble entirely different pieces or join across blocks first. [Family8](LengthEight/Family8.lean) rules out a worse run even with those freedoms. [Supremum](LengthEight/Supremum.lean) states exactness by rational comparisons and includes a matching family for the lower direction.

## A test on the input alone

View an eight-letter word as a directed edge from its first seven letters to its last seven. A trail is a walk using no edge twice. An open trail starts and ends at different vertices. A border is a string matching both the beginning and end of the spelled word. Here only lengths up to seven count. An excess vertex has more outgoing than incoming input edges, and a deficit vertex has more incoming.

[necessary_local](LengthEight/Obstruction.lean) proves that **every input admitting a greedy ratio greater than 25/12** has at least one of the following.

* A closed trail with one through six edges.
* A trail from an excess vertex to a deficit vertex with one or two edges.
* Such an open trail with three edges and a border of length at least two, or four edges and a border of length at least five.

These are necessary conditions. Finding one does not establish a violation. For a balanced connected input, [necessary_cycle](LengthEight/Balance.lean) reduces the closed-trail threshold to five.

## A class with an exact answer

A residual decomposition partitions all input edges into trails whose spelled words have no suffix-to-prefix match of seven or more between different pieces. Every run reaches such a state after exhausting seven-letter joins. Conversely, any such decomposition is attainable. This follows from the window counting rule and [split_any and reassemble](LengthEight/Reduction.lean).

The predicate [Structured](LengthEight/Structure8.lean) excludes the short open trails in the test above. In every residual decomposition, the collection of closed trails must satisfy at least one of the following tests.

1. Each has at least six edges. Every six-edge trail shares a seven-letter vertex with another closed trail. A partner may be reused.
2. The collection can be partitioned into single trails of at least seven edges and pairs sharing a vertex with at least twelve edges in total.
3. The closed edges fit the block alphabet test [Palette](LengthEight/Supremum.lean). This checks balance, membership in the twelve listed edge types per tag, and a total rate bound. The rates depend only on tags occurring in this finite edge set, with three choices per tag.

This definition uses the input and trail partitions alone. It imposes no restrictions on how later merges are chosen. [structured_bound](LengthEight/Structure8.lean) proves 12G + 126 ≤ 25O, and **structured_exact** proves the supremum is exactly 25/12. The lower-bound family belongs by the third test. The first test also covers a single long directed cycle on distinct letters. A single open path with at least five steps on entirely distinct letters qualifies with an empty closed collection.

## Why the upper proof works

**Record later savings.** Each piece receives two numbers l and r recording overlap savings at its left and right ends. Their sum over the pieces is twice the total savings after the first phase. [Credit](LengthEight/Credit.lean) proves by reversing the merge history that the overlap from a to b is at most the maximum of r(a), l(b), and min(l(a), r(b)). The third term matters when a cycle prevents an otherwise available join.

**Pay for closed trails.** If two closed trails with p and q steps meet, the common vertex forces p + q plus their four savings numbers to be at least 14. This proves the pair bound even when they merge with other pieces. For a six-step closed trail with no savings, the middle letter is also its first and last letter. These letters are distinct across such trails. [Markers](LengthEight/Markers.lean) injects them into available positions on partner trails, which permits repeated partners.

On the original family the only short possibilities are four and eight steps. [Rings](LengthEight/Rings.lean) checks the possible starting windows. A four-step ring forces savings on a corresponding eight-step ring if both occur. [Allocation](LengthEight/Allocation.lean) transfers credit using the tag. Each block contributes exactly 624 units, and each piece receives at least 336 units after including 24 times its savings. Longer pieces are paid for by their windows. This works even when a run never creates the two rings of the original bad run.

**Pay for open trails.** Let n be the number of inputs, c the number of residual pieces, and a the number of open pieces. A vertex function F between 0 and 7 that rises by at most one along any edge gives that edge a nonnegative price 1 + F(start) − F(end). Along a cover these prices telescope. Distinctness ensures the total price of the required edges is at most O. A two-level function gives O ≥ n + a + 6.

[ExitCost](LengthEight/ExitCost.lean) builds functions from discounted overlaps with possible next pieces, including self-matches. [Dual](LengthEight/Dual.lean) uses two integer roundings of the discounts to charge the overlap terms to the recorded savings. For **all** inputs and runs, with B the sum of maximum capped border lengths of residual pieces, the theorem universal gives

    12G + 13n + 21a + 126 ≤ 25O + 56c + 4B.

On an open piece with p steps and border length j, the sufficient local comparison is 35 + 4j ≤ 13p. It holds for all p ≥ 5 since j ≤ 6. For p = 3 or 4 this yields precisely the border thresholds in the input test. [Hybrid](LengthEight/Hybrid.lean) uses the separate closed-trail estimates without spending the same savings twice.

**What remains.** [sharper_reduction](LengthEight/Structure8.lean) gives a necessary and sufficient counterexample formulation for the conjectured value. A counterexample must survive both the local exclusions and the numerical inequality above. Several short loops touching one longer loop can defeat a disjoint pairing. Open paths of one or two edges can also escape the local estimate. The [shared-cycle follow-up](SHARED-CYCLES.md) handles many such configurations and separates Lean results from the external enumeration. No construction here beats 25/12.

## An upper bound using published results

There is also a paper deduction for unrestricted inputs. The Lean theorem [eleven_fourths](LengthEight/Comparison.lean) checks the final implication from SourceBounds. **The extraction of those bounds from a run relies on two external proofs.** This is separate from the end-to-end Lean theorems above.

* In [Blum et al., Lemma 15 and the proof of Theorem 12, pp. 13–17](https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf#page=12), the culprit cycles are obtained by MGREEDY on the middle strings. The displayed inequality before the final relaxation gives G ≤ 2O + Σ(o − w), with o the closing overlap and w the cycle weight.
* Apply the counting step in [Chukhin et al., proof of Theorem 3.1](https://arxiv.org/pdf/2609.01365v2#page=12) to that subset. Its optimum is at most O. Counting a cycle at substring lengths w through o + 1 gives Σ max(0, o − w + 2) ≤ O. The extra two in this intermediate inequality are important.

For distinct inputs of length k ≥ 2, o ≤ k − 1 and w ≥ 1. Thus k(o − w) ≤ (k − 2) max(0, o − w + 2), including negative differences. Summing gives G ≤ (3 − 2/k)O. At eight, the resulting interval is **25/12 ≤ ρ₈ ≤ 11/4**. This argument does not establish tightness or literature priority.

## Reproduce locally

With Lean 4.35.0, run `./verify-eight.sh`. No Mathlib dependency is required. The script builds the proof and checks 323 axiom lists, including the explicitly conditional comparison. The only listed axioms are standard Lean axioms. The original `./verify.sh` checks the earlier results.

An optional second pass uses `python3 replay-eight.py /absolute/path/to/Check.lean` with [Indago's checker at 5411ece](https://github.com/ae-hackathons/indago/blob/5411ece1c63b38e4ed3aba070a323145e93eec06/backend/proofaudit/checks/lean/Check.lean). See [the replay log](verification-eight.txt) for the module and theorem counts. This checks the formal declarations. It supplies no external mathematical review.

The [exploratory scripts](experiments8/) use Python 3. Run `python3 experiments8/deeper.py 5`, `python3 experiments8/gaps.py` and `python3 experiments8/identify.py`. They grow cycles sharing seven-letter vertices, try cutting gaps, and identify a pair of letters to create extra overlaps. The five-cycle baseline reached 45,540 deduplicated template keys. The gap run sent 11,192 candidate states to the final feasibility check across sizes two through five. Neither those runs nor the additional label-identification search found an improvement. The templates, period caps, pruning and repeated-copy merge model limit this evidence. No Lean proof depends on them.
