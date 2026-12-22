# Why touching hosts cannot each spend the same six units

[The next proof](EXCHANGE.md) removes the private-letter requirement for a family of five-step attachments. It also gives results for other host lengths and a test on short open trails.

**The unrestricted length-eight ratio is still undecided here.** The new result is a sharp upper bound for a family of connected configurations, plus a separate rule that handles some five-step attachments. Both proofs include the finite case analysis in Lean.

## The question

Start with N distinct eight-letter strings. Repeatedly choose a largest suffix-to-prefix overlap between two different current strings and merge them. Write G for the final length and O for the minimum length of any string containing all the inputs. Ties may be broken in any order.

We know G/O can approach 25/12. The open direction is whether every run satisfies 12G ≤ 25O. Since every cover of length O has only O − 7 length-eight windows, O ≥ N + 7. Thus it would suffice to prove 12G − 25N ≤ 175. This sufficient condition can be harder than the original problem if the optimum has gaps.

Each input goes from its first seven letters to its last seven. After every seven-letter merge has been made, each remaining string represents a trail of distinct inputs. A trail with p inputs has length p + 7. A closed trail starts and ends with the same seven letters. Two trails touch if they share a seven-letter window. The [reduction](LengthEight/Reduction.lean) relates these residual lists to runs on the original inputs.

## The sharp bound

Take any number of closed eight-step hosts. Require that one can get from any host to any other by repeatedly moving between touching hosts. Give each host one closed four-step attachment and any number of closed six-step attachments. Each attachment must touch its own host. The groups partition the residual list, so no input edge may be reused. Other contacts, arbitrary starting positions on each cycle and arbitrary later merges between groups are allowed.

For every continuation, [cluster_six](LengthEight/Network.lean) and [cluster_bound](LengthEight/Cluster.lean) prove

    12G ≤ 25N + 6
    12G + 169 ≤ 25O.

The six units are for the whole connected group. Charging six per host would lose the guarantee at 30 hosts. For a partition into k such connected groups the allowance is 6k, so even 29 independent groups fit within the 175 units. [Network](LengthEight/Network.lean) also combines this with the older bounds and the lower bound on O from distinct labels at different overlap lengths.

### An example with two hosts

[Two_host_sharp](LengthEight/Double.lean) proves the following example. Read each row as a string over the five letters g, f, d, x, z. The inputs are all the length-eight windows of these five strings.

| Piece | Spelling | Steps |
|---|---|---:|
| First host | dgfgxgfgdgfgxgf | 8 |
| Its first attachment | fgdgfgdgfgd | 4 |
| Its second attachment | dgfgxgdgfgxgd | 6 |
| Second host | zgfgxgfgzgfgxgf | 8 |
| Its attachment | fgzgfgzgfgz | 4 |

The hosts share gfgxgfg. Greedy can build these pieces, join the first four-step attachment to the first host on d, join the second host to its attachment on f, and finish with zero overlaps. This gives G = 63. A shortest cover is dgfgxgfgzgfgzgfgxgfgdgfgdgfgxgdgfgxgf, of length 37. The 30 inputs force at least that length. Both inequalities are equalities. The proof of maximality for 63 concerns continuations from these five pieces. The ratio 63/37 does not exceed 25/12.

## The proof

1. **Record what each end saves.** Rewind a greedy run. Each initial piece inherits the length of the overlap eventually used at its left and right ends, with zero at unused ends. Let s be their sum. Every merge is counted twice. A p-step piece contributes 84 − 13p − 6s to 12G − 25N. [Credit](LengthEight/Credit.lean) bounds the two directional overlaps of any pair in terms of their four recorded lengths, even if the pair never merges directly.

2. **Keep track of the actual letters.** For a string v, count the pieces starting with v whose left charge is smaller than its length. Do the same for suffixes and right charges. If the right count is positive, the left count is at most one. Indeed, just before the first merge shorter than v, a match on two different live pieces would force greedy to take an overlap at least as long as v. Earlier, longer merges preserve the exposed ends. If every merge is long enough, there is just one final piece. [traceTokens](LengthEight/Ends.lean) proves this and a second fact. For each overlap string short enough to fit in every piece, its exact left and right charges occur equally often.

3. **Reduce a group to a short list of cases.** A host touching a four-step loop can be read cyclically as a m c d a m c x. The four-step loop repeats a m c d. The letters d and x must differ, since equality would repeat an eight-letter input. A six-step attachment repeats the first six letters of a seven-letter window whose first and last letters agree. [Normalize](LengthEight/Normalize.lean) and [Junction](LengthEight/Junction.lean) prove the reduction for every starting point. The templates allow letters to be identified. Such identifications preserve every match used as a lower bound.

4. **Pay for the six-step attachments.** Any six-step piece with s ≥ 1 pays its own cost. The host and four-step loop together cost 12 before savings and must save at least two units between them. With just one uncharged six-step piece, the only possible positive cost is six. The [finite check](LengthEight/Cuts.lean) and its [transfer to actual words](LengthEight/LocalCuts.lean) show that a positive cost forces both an exposed left m and an exposed right m. With two or three uncharged six-step pieces the host and four-step loop must save at least four or five units respectively. Four uncharged pieces are impossible. [Library](LengthEight/Library.lean), [FreeSix](LengthEight/FreeSix.lean) and [ManySix](LengthEight/ManySix.lean) check this using the fact that two uncharged pieces cannot overlap in either direction.

5. **Propagate the letter along the host graph.** The letter m can be recovered from any seven-letter host window. Compare positions four apart, using positions 0 through 6. If the mismatch starts at 0, 1 or 2, read position 2, 3 or 0 respectively. If there is no mismatch, read position 1. Thus touching hosts have the same m. Two groups with positive cost would leave at least two exposed left copies of m and at least one exposed right copy. Step 2 rules that out. [Cluster](LengthEight/Cluster.lean) carries this argument through arbitrary unions and permutations of the pieces.

## What changes with a five-step attachment?

The allowance of six fails even for one host. [Five.obstruction](LengthEight/Five.lean) gives a legal example with N = 17, G = 36 and O = 24. The three residual pieces are DAAAHAAADAAAHAA, AADAAADAAAD and AAAAHAAAAHAA. Merging the first two on AA leaves no overlap with the third. This gives 12G − 25N = 7. It refutes the extension of the six-unit bound. Its actual ratio is 1.5.

There is also a positive result for five-step attachments. Take cyclic bases from one row below. The letters may be renamed or identified. Require that the image of X occur in no other group of the partition. Starting positions are arbitrary.

| Host | Four-step base | Five-step base |
|---|---|---|
| AABA AABX | AABX | AAABX |
| AAAB AAAX | AAAX | AAAXA |
| ABBB ABBX | ABBX | BBXAB |

Ignore spaces in the host column. The cost before savings is 31. The two attachments alone require at least five units of savings. If the group saves exactly five, the host saves nothing. The [finite proof](LengthEight/Private.lean) shows that some charge of length at least three then involves X. It needs an equal opposite charge by step 2. No other group contains X, and two such charges inside the group would already total at least six. Thus the group pays its full cost. [Mixture](LengthEight/Mixture.lean) allows any number of these groups alongside the connected groups above, with arbitrary interleaving.

## Scope of the exact result

The theorem [mixed_exact](LengthEight/Mixture.lean) proves that the supremum is 25/12 on the input class MixedInputs. Membership requires that **every** residual decomposition admit one of its certificates. One favorable decomposition proves a bound only for the runs through it. The [lower-bound family](LENGTH-EIGHT.md) supplies the matching limit. Nothing here proves all inputs belong to MixedInputs. In particular, arbitrary contacts through attachments, five-step groups with shared symbols, hosts of other lengths and short open trails may fall outside the certificates. The earlier computer-assisted mixed-window argument is not a premise of the new connected-host proof.

## Reproduction

Use Lean 4.35.0 and run both commands from the extracted package.

```sh
./verify-eight.sh
./verify.sh
```

The [verification log](verification-eight.txt) includes the axiom reports and the separate local replay. All new finite inequalities are checked inside Lean. No Python search result is assumed by these proofs.
