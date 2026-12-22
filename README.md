# The Overlap Trap

**The same 180 strings can take 187 letters or 375 when Greedy breaks ties differently.** Each merge in both runs uses a longest available overlap. Lean proves that these are the shortest and longest possible greedy runs on this input.

[Replay both runs](https://ae-hackathons.github.io/longest-overlap/) · [Research paper](paper.pdf) · [Slides](talk.pdf) · [Length-eight results](LengthEight.lean) · [Verification](verification-eight.txt) · [Literature review](REVIEW.md)

[![The Overlap Trap. Two words, two possible directions.](banner.png)](https://ae-hackathons.github.io/longest-overlap/#order)

## Which overlaps can coexist?

[Try all 24 orders](https://ae-hackathons.github.io/longest-overlap/#order) of four eight-letter words. The two words on the cover match in both directions. A shortest text uses only one of those matches. With any number of pairs on disjoint alphabets, every Greedy run is optimal and uses ten letters per pair.

For distinct eight-letter inputs, let G be the length Greedy produces and O the shortest possible length. We proved that **12G + 104 ≤ 25O** if no input has a period from one through six. This allows long overlaps between different words. More generally, [the order inequality](ORDER.md) compares repetition inside words against the space lost between neighbors in a shortest text.

A counterexample to the 25/12 bound would have to survive in a single connected group of overlapping words. [The proof of the reduction](LengthEight/ConnectedOrder.lean) and [the limitation of our method](LengthEight/PriceLimit.lean) explain why the unrestricted question remains open. The [local kernel replay](verification-order.txt) checked 797 theorem declarations across 123 modules.

## Earlier length-eight results

[The proof notes](LENGTH-EIGHT.md) and [standalone Lean package](length-eight-proof.zip) give the exact worst greedy length for every block count with arbitrary tie-breaking, a matching supremum of 25/12 on a structured input class, and necessary conditions for any larger unrestricted ratio. The [shared-cycle proof](SHARED-CYCLES.md) adds packing and cover bounds for multiple loops and a separate computer-assisted result for mixed lengths. The [touching-host theorem](TOUCHING.md) proves a sharp six-unit bound for connected eight-step hosts with four- and six-step attachments, and a separate bound for three five-step patterns. The [shared five-step proof](EXCHANGE.md) handles connected groups with shared five-step attachments, examines every host length with a four- and a five-step attachment, and gives a necessary condition for a counterexample involving only trails of at most seven edges. The [repeated-overlap results](PASSAGES.md) prove a matching bound for repeated open-trail contacts, remove one branch of the earlier obstruction, and prove why the matching test alone cannot give a general upper bound. The unrestricted exact value remains open in this work. Run `./verify-eight.sh` to reproduce [the checks](verification-eight.txt).

[Try the three-loop example](https://ae-hackathons.github.io/longest-overlap/#shared). Greedy can use 38 letters for 18 inputs that fit in 25. This disproves a proposed shortcut that compares greedy length to the number of inputs. The ratio against the true minimum is 1.52.

## The open problem

The shortest common superstring problem asks for the shortest text containing every input as a contiguous substring. Greedy joins a pair with the largest suffix-to-prefix match, saving that many letters immediately. How expensive can that rule become when all inputs have the same length?

Let ρₖ be the supremum of the output length divided by the optimum over all finite, nonempty sets of distinct length-k strings, all finite alphabets and all legal tie choices. The original factor-two conjecture was already refuted. The exact fixed-length ratios considered here remain open.

## What we proved

| Length | Earlier family [1] | Our lower bound | Inputs in our finite witness | Minimum | Long greedy run |
|---|---:|---:|---:|---:|---:|
| 8 | 37/18 | **25/12** | 180 | 187 | 375 |
| 9 | 43/21 | **29/14** | 238 | 246 | 493 |

[1] The earlier fractions are asymptotic claims in the [indexed manuscript, entries GS16 and GS23](https://ideosphere.ai/papers/greedy-scs). Its original URL redirects. See the [comparison and source limitations](REVIEW.md). The fractions come from arbitrarily many blocks. The finite examples illustrate strict failures of the factor-two bound.

For any m ≥ 1, t ≥ 0 and r ≥ 1, set k = 4m + 4 + t, K = k − 1, N = 2k − 2m − 2. We construct rN inputs with optimal length rN + K and a legal greedy output of length r(2N + m). A different legal greedy run attains the minimum. The supremum is therefore at least 2 + m/N. Choosing m = floor(k/4) − 1 gives **ρₖ ≥ 37/18 for every k ≥ 8**. The alphabet grows by one symbol per block.

A matching **restricted upper bound** explains the construction. Consider two closed walks sharing a length-K substring. The walks take p ≥ k and q ≥ ceil(k/2) steps. If they are joined to each other using their best overlap in either direction, the resulting length g satisfies 2g ≤ 3(p+q) + 2K. Our blocks maximize the cost per step within these constraints when k is 0 or 1 modulo 4. See [Ceiling.lean](Overlap/Ceiling.lean) and Section 4 of the paper. The bound leaves other constructions and interleavings open.

## The proof at length eight

Each block introduces one fresh letter. For the first block, use X. The short text starts with `ABBCABB`, then adds `XABBXABBCABB` for this block. Its twelve new windows can also be read as the windows of `XABBCABBXABBCAB` and `BBXABBXABBX`. Closing those two loops separately leaves a best overlap of one. Their join takes 15 + 11 − 1 = 25 letters. It ends in X, which never appears in another block. The short text adds twelve letters per block. Since all windows are distinct, no shorter text can contain them.

## Reproduce

Install Lean 4.35.0 through elan and use a modern Node.js release for the demo tests. No Mathlib, external proof oracle or JavaScript packages are needed.

```sh
./verify.sh
./verify-eight.sh
python3 experiments8/audit_stars.py
node test.cjs
python3 -m http.server 8000
```

Open [localhost](http://localhost:8000/) for the demo. The [standalone package](lean-proof.zip) contains the proof, paper and replay tests. The two build scripts check the dependencies of 14 original and 323 length-eight results. Python 3.10 or later runs the separate mixed-length check. The general mixed-length proof in Lean still takes an explicit local coverage hypothesis. Read the [local Indago record](INDAGO.md). The demo separately checks every ordered pair affected by each merge and confirms that all inputs occur in the result.

## Formalization

- [Windows](Overlap/Windows.lean) proves the counting bound and the rule for cutting a walk.
- [Rule](Overlap/Rule.lean) defines legal greedy runs over lists up to permutation. Each join requires a bound on every pair in both directions.
- [Words](Overlap/Words.lean), [Circuits](Overlap/Circuits.lean) and [Unique](Overlap/Unique.lean) define the words, permute their windows and prove distinctness.
- [Bounds](Overlap/Bounds.lean) and [Play](Overlap/Play.lean) certify the remaining moves.
- [Ceiling](Overlap/Ceiling.lean) bounds the best possible cost of an internal join.
- [Overlap.lean](Overlap.lean) proves both greedy outcomes, exact optimality, general lower bounds and specific witnesses. The parameter d is m − 1. Lower bounds use rational comparisons by cross-multiplication.

Tiago de Gaspari, December 2026. AI assisted the search, formalization and exposition. Research priority and the correspondence between the formal definitions and intended problem merit independent review.
