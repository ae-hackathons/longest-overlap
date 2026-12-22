# Which repeated overlaps can make Greedy lose?

**The unrestricted length-eight ratio is still undecided here.** Lean proves that a large class of repeated overlaps is harmless. It also proves an infinite family on which two proposed ways to certify the general upper bound fail. The family itself satisfies the bound.

Take N distinct eight-letter words. Greedy repeatedly joins a pair with a longest available suffix-to-prefix overlap, in any direction, breaking ties arbitrarily. G is the output length. O is the length of any string containing every input word, so all upper bounds apply to the shortest one. The target is 12G ≤ 25O.

[combined_exact](LengthEight/Outcomes.lean) proves the supremum **25/12 on CombinedInputs**. The previous [lower-bound family](LENGTH-EIGHT.md) lies in that class. Its ratios 25r/(12r+7) approach 25/12. The new results enlarge the list of sufficient conditions for the upper bound. We have no proof that they cover every input.

## What a counterexample would need

Read each word as a directed edge from its first seven letters to its last seven. A trail takes distinct edges. A p-edge trail spells p+7 letters. It is closed if its first and last seven letters agree. A terminal trail starts at a vertex with more outgoing than incoming edges and ends at one with more incoming than outgoing edges. A border is a common prefix and suffix.

[input_risk](LengthEight/Incidence.lean) proves that at least one of these three possibilities is necessary.

1. Two edge-disjoint closed trails each have at most six edges.
2. A terminal trail has a six-letter border and at most four edges, or a five-letter border and at most two edges.
3. There is a two-match chain of terminal trails with a **six-letter second match** satisfying the inequalities below. There are also **at least two six-letter matches with different sources and different targets**. Each joins different terminal trails with at most five edges in total.

A target may serve as another match's source. The chain and the two matches may overlap. The statement does not require vertex-disjoint paths. In the earlier [obstruction](EXCHANGE.md), a five-letter match between different one-edge trails could be the positive second match. That case has been removed. A five-letter first match or a five-letter self-match can still matter.

The number of required matches depends on the closed trails. Stop after all seven-letter joins. The remaining list L consists of edge-disjoint trails covering the input. Let d be a certified upper bound on the [closed-trail cost](LengthEight/Budget.lean) in the units of 12G − 25O. With no risky border as in item 2, [independent_needed](LengthEight/Incidence.lean) gives a list of m six-letter matches as in item 3 with

    103 < d + 18m.

With no short disjoint pair, d = 71 works, giving m ≥ 2. With d = 0, for example when L has only open trails, m ≥ 6. These are necessary conditions for a violation. The next example shows why the converse fails.

## A rigorous failure of two proof tests

Use the two inputs ABCDABCD and CDABCDAB. Repeat with a fresh four-letter alphabet for each pair. Each direction in each pair has a six-letter overlap. There is no seven-letter merge. Both directions together contribute 36 units to the assignment below. At three pairs this is 108, more than the available 103. Adding more pairs makes the excess unbounded. Passing costs along a chain with offsets also fails because the offsets cancel around each two-way match.

[Stress.method_limit](LengthEight/Stress.lean) proves both failures for every number of pairs at least three. Yet every Greedy run on these inputs satisfies **12G + 104 ≤ 25O**. A score that counts both directions can exceed the threshold even though Greedy can exploit a six-letter match in each pair. This disproves a proposed universal bound on the score. It gives no violation of the ratio.

## How to count competing matches

For open trails x and y in L with k matching letters, k ≤ 6, define

    A(y) = floor(max(48, 248 − 13|y|) / 2)
    B(x) = 72 − floor(max(48, 247 − 13|x|) / 2)
    D(x,y,k) = A(y) + 25k − 175 − B(x) − R(x,y,k).

Here |x| counts letters. R is zero if x = y or k ≤ 4. The other values are as follows.

| Match | Both have one edge | Other distinct trails |
|---|---:|---:|
| Six letters | 28 | 24 |
| Five letters | 21 | 17 |

For the chain x → y → z in item 3, the matches have lengths k and 6, with 4 ≤ k ≤ 6, y ≠ z, |x| ≤ 14 and |y| + |z| ≤ 19. Both D(y,z,6) and D(x,y,k) + D(y,z,6) must be positive. [single_link](LengthEight/DoubleLink.lean) proves 12G + 85 ≤ 25O + d when no pair of successive open matches has positive second and combined costs. This includes the test for repeated self-matches.

**Why the deductions R are valid.** Each remaining word has two numbers l and r, the letters later saved at its two ends. They obey the [Greedy bound](LengthEight/Credit.lean) on every directed overlap from x to y, even when those words never merge with each other.

    k ≤ max(r(x), l(y), min(l(x), r(y))).

The last term allows a match to be blocked by the two opposite ends. [Rebate](LengthEight/Rebate.lean) divides each trail's savings between its incoming and outgoing matches. It keeps the earlier token transfers for closed trails. An end carrying n letters can safely contribute 6n units, reduced by two for n from three through five. The division depends on whether an eight-letter trail has a partner with at most one letter of total savings and a match of at least five. Two consecutive matches of lengths i and j through an eight-letter word force a match of at least i+j−8 between the outer words. Thus a weak partner on one side forces extra savings on the other. This is the key to the 21 and 28 in the table. Lean checks the division and proves coverage for every match.

**Why a maximum-weight assignment appears.** For each ordered pair put the largest positive D into a matrix, using zero when no positive open match exists. Closed rows and columns are zero. An assignment uses every row and column once. It may select a diagonal entry. Let M be the largest assignment sum. [matching_bound](LengthEight/Competition.lean) proves

    12G + 103 ≤ 25O + d + M.

A row price and a column price can pay for all matches between the corresponding ends. [endpoints](LengthEight/Competition.lean) combines those prices with the seven-letter vertex values of the previous proof. The sum of vertex differences cancels around a closed trail. It also cancels along a cover except at its endpoints, leaving 25·7 − 72 = 103 units.

[Rotation](LengthEight/Rotation.lean) and [AssignmentDual](LengthEight/AssignmentDual.lean) prove from scratch that prices covering all entries exist with total M. Start with a maximum assignment. Shifting columns around a cycle cannot improve it. Take maximum gains on paths without repeated slots. The cycle inequality bounds those gains and lets us delete a repeated segment when a path is extended. The resulting column prices and the remaining matched weights in the rows cover every entry. This accounts for competition for the same end. The bound allows several assignments of the same total weight.

## Two families with an upper bound

**Periods three and four.** Suppose each input has period three or period four, with the choice made separately for each word. A word has period p if letters p positions apart agree wherever both positions exist. The period need not be minimal. [regular_bound](LengthEight/Tolls.lean) gives 12G + 104 ≤ 25O with no bound on the number of trails or on the alphabet.

* [Rhythm](LengthEight/Rhythm.lean) and [Coincide](LengthEight/Coincide.lean) show that after seven-letter joins, each trail still has one of these periods. A six-letter contact between periods three and four forces a constant fragment. Within one period, the only possible six-letter join remaining is between two opposite single words of period four.
* [SixJoin](LengthEight/SixJoin.lean) and [AfterSix](LengthEight/AfterSix.lean) track that join. It spells ten letters and can create an extra eight-letter window. We count only actual inputs. After the six-letter joins no two surviving pieces share even an internal six-letter fragment.
* For a piece of length s containing n real inputs with later savings l and r, charge b = max(0, 12s − 25n − 6(l+r)). Each b is at most 71. [FivePass](LengthEight/FivePass.lean) proves b₁ + b₂ ≤ 100 when inputs of different pieces meet in five letters. This follows from the common pattern aabaa and a Lean check over positions. For matches of length k ≤ 4, b₁ + b₂ ≤ 50(7−k) holds immediately.
* [Passages](LengthEight/Passages.lean) follows the order in which a cover visits the inputs. It charges each piece once even when visits alternate. A transition of overlap k supplies 50(7−k) beyond the cost of a single shift. The seven boundary letters leave 350 − 2·71 = 208 after the two ends are accounted for. Dividing by two yields the stated 104.

**A short trail touching a five-step cycle.** Suppose the residual list can be partitioned into n pairs. Each has a period-four word of length 8 through 11 and a period-five word of length 12 sharing a seven-letter substring. The second trail is closed. The first can be open. [pairs_bound](LengthEight/Pairs.lean) proves

    12G + 16n ≤ 25O.

The common substring must have the form aaabaaa. [Joint](LengthEight/Joint.lean) checks the possible positions and shows that the cost per pair is at most 59. Every five-letter window decodes the same ordered pair of letters. Equal codes in different pairs would repeat an eight-letter input on the five-step cycles. Thus distinct pairs can overlap in at most four letters. The cover needs at least N+3n letters, giving 25·3 − 59 = 16 per pair. No restriction is placed on how Greedy interleaves pairs.

## Mixing the families with arbitrary words

[Divide](LengthEight/Divide.lean) and [CombinePass](LengthEight/CombinePass.lean) allow a two-coloring of six-letter fragments. All such fragments in a given residual trail must have the same color. Blue input words must have period three or four. The red part B is unrestricted in shape. Cross-color matches can have five letters. The proof groups the red part under a single label charging 29 at each end since 71 + 29 = 100. The blue proof still works with interleaved red merges. The available red budget is 104 + 29 = 133 when red is present.

[remainder_size](LengthEight/Restrictions.lean) proves that every such partition of a violating run must satisfy 84|B| > 133 + 13|Q|, where |B| counts red trails and |Q| their original input edges. In particular there must be at least two red trails, and if there are exactly two, both must be single edges.

There is also an input-only test. Assign nonnegative integer prices F and H to the left and right ends of each input. Every directed overlap k from x to a different input y must obey k ≤ 5 + H(x) + F(y). Let D be the sum of these prices over all inputs. [Charging](LengthEight/Charging.lean) and [Restrictions](LengthEight/Restrictions.lean) prove G + 8 ≤ 2O + 2D and O + D ≥ 3N + 5. In particular, if no pair overlaps in more than five letters, G + 8 ≤ 2O. Any counterexample needs 25D > 3N + 101 and 24D > O + 96 for every such pricing.

## Remaining gap and verification

[joint_obstruction](LengthEight/Outcomes.lean) puts the necessary conditions together on the same run. The missing step is to control the cost of arbitrary interacting closed trails and open matches when those conditions all hold. The assignment ignores which directed matches can coexist in one linear cover. The periodic example quantifies the resulting loss.

Run `./verify-eight.sh` and `./verify.sh` from the extracted [archive](length-eight-proof.zip). The [log](verification-eight.txt) records 323 named length-eight checks, 14 original checks and a separate local kernel replay of 797 theorem declarations across 123 modules. The replay reported zero rejections and zero kernel errors. The new proofs use no external search assumptions. The earlier conditional mixed-length theorem still has its original hypothesis.

## Separate counterexample search

Run `python3 -B experiments8/search_contacts.py`. It first checks that the two known cuts can merge with a budget of one saved letter and cannot do so with zero. It then starts from a circular block of length n and imposes equalities between pairs of cyclic substrings. It closes these identifications under further equalities, allowing any number of contacts. The runs use five-letter substrings for n from 8 through 16 and seven-letter substrings for n from 8 through 20. The first seven letters form a shared boundary. Other letter classes are fresh in each copy. Each trial omits one or two of the length-eight windows and requires the remaining inputs to be distinct and private to their copies.

The search tested 515,693 choices and returned no candidate. Counts include repeated choices across settings. It tests synchronized internal merges in copies of a block and requires a strict improvement against a cover costing n letters per copy. It misses other letter identifications, deletions, cross-copy schedules and shorter covers. No finite search result enters the Lean proofs.
