# Four induced obstructions to an Andrásfai map on every higher Vega support

Let $G$ be any induced subgraph of the original Vega graph at any index $i\ge3$. Both core and exterior vertices may be omitted independently. Then $G$ maps into an Andrásfai graph if and only if it has no induced copy of **four explicit graphs**, two with nine vertices and two with eleven. Whenever such a map exists, $A_{i+1}$ suffices. If the exterior lies outside the twelve full-core domains in the preceding theorem, the eight-vertex $A_3$ already suffices. [Physical graph and exterior classification](https://github.com/tharunekam/math-work/commit/8f4fa79582e2c815105ad1c3044ebdde913090df)

There is also an exact ordinary-colouring dichotomy. The graph has chromatic number at most three if and only if it contains neither the eleven-site Grötzsch graph nor the twelve-site graph below as an induced subgraph. If it contains either, its circular chromatic number is four. If it avoids both but contains one of the four obstructions in the first theorem, its circular chromatic number is three.

For each graph in the table a word lists the chosen core phases in increasing column order. Exterior sites use the ring and apex bit numbering in the physical graph. An earlier word position is adjacent to a later one exactly when the latter phase is its cyclic successor. The exterior incidences are unchanged from the full graph.

| Test | Original model | Sites | Edges |
|---|---|---:|---:|
| Maps to some $A_d$ | Original Vega13 mask 2037 | 9 | 14 |
| Maps to some $A_d$ | Original Vega13 mask 2041 | 9 | 13 |
| Maps to some $A_d$ | Core $ACBACBA$, exterior mask 85 | 11 | 17 |
| Maps to some $A_d$ | Core $ACBACB$, exterior mask 117 | 11 | 18 |
| Ordinary three-colouring | Grötzsch graph, the Mycielskian of $C_5$ | 11 | 20 |
| Ordinary three-colouring | Core $ACBAC$, exterior mask 127 | 12 | 22 |

These are irredundant induced obstructions. All proper induced subgraphs of each model pass its respective test. The two earlier nine-site models and the Grötzsch model have independent original adjacency and colouring checks. On the two additional eleven-site graphs the complete proper three-colouring lists with the first colour fixed have 56 and 24 elements respectively. In both lists the orientation from each colour to its cyclic successor has a directed cycle every time. The twelve-site graph has zero proper three-colourings and 7,332 proper four-colourings with the first colour fixed. Every one of these four-colourings also has a directed cycle. The corresponding fixed-colour count for the Grötzsch graph is 3,120, again with zero acyclic cases. For $k=3,4$ an acyclic cyclic orientation is equivalent to admitting a circular value strictly less than $k$. Each of the three new physical models individually has an explicit homomorphism into the original Vega13 graph, recorded in the replay. Their circular obstruction therefore coexists with a sharp arbitrary-weight sparse-half theorem on the models themselves. [Original obstructions and cyclic-orientation proof](https://github.com/tharunekam/math-work/commit/9fcdeb41c5af172f691d4fb0f7a00aa0c1b6e37e) · [Physical Vega13 theorem](https://github.com/tharunekam/math-work/blob/c4ab6fac075b0885dd570397eb5a604dc8658514/research/math-fleet/workers/w113/release/all-weightings/Vega13-equality.md)

## Reduction of unbounded words to finite physical graphs

A model with a specified exterior subset and ordered core word is contained as an induced subgraph whenever its exterior mask is contained and its word is a subsequence of the occupied core word. Cyclically rotating phase labels rotates the ring, exchanging the apices on an odd rotation. Reversing word order and simultaneously reversing the three cyclic phases and the exterior ring also preserves every edge and nonedge. The finite source takes these symmetries of each of the 92 original nine-site obstructions, and adds the two new eleven-site models and their symmetries. This produces 39 distinct word/exterior conditions. For ordinary colourability, the 22 original Grötzsch copies and one new twelve-site model give twelve distinct conditions after the same symmetries.

Fix an exterior that is not universally positive. Pick a shortest forbidden word $w_1\ldots w_k$ among its applicable models and consider any physical core word avoiding all the conditions. Match $w_1,w_2,\ldots$ greedily. The matching stops after $j<k$ letters. The resulting $j+1$ successive gaps each omit their next required letter and hence use at most two phases. Every such gap retracts onto at most two of its actual vertices, fixing all vertices outside the gap. With both phases present, if some interphase edge occurs, choose its two endpoints as representatives. If none occurs, choose one representative of each phase in their actual order. All vertices of one phase in the gap have identical adjacency to the exterior and to every position outside the gap, and there are no edges within a single phase. Mapping each entire phase in the gap to its representative preserves every edge. Empty and one-phase gaps have their indicated zero- and one-site retractions. Perform this independently in each gap. The reduced word is a subsequence of the original, so no forbidden model was introduced.

There are at most five gap choices for two prescribed allowed phases, namely the empty word, the two singleton words, and the two ordered pairs. The checker generates every choice between successive greedy letters, discards words containing a forbidden subsequence, then retains the maximal remaining representatives under subsequence containment. A map on one of these representatives restricts to each subsequence and pulls back through every preceding gap retraction.

| Test and applicable exteriors | Distinct bounded words | Maximal words checked | Positive witness |
|---|---:|---:|---|
| Andrásfai, 35 exteriors | 14,345 | 552 | Edgewise map to the eight-site $A_3$ |
| Ordinary, 3 exteriors | 732 | 48 | Ordinary proper three-colouring |

The counts of bounded words are summed over exterior masks. For the first row, consecutive occurrences of a single phase can also be collapsed when reading the stored positive colours, because they have equal open neighbourhoods. Every map checks against the original physical adjacency. Each universally positive exterior has its direct colouring from the all-index exterior theorem. Conversely every forbidden induced graph has its independent negative colouring check. This proves both equivalences, and the physical four-colouring of the whole higher graph supplies the upper bound of four.

## Counts on the entire labelled support lattice

There are $2^{3i+7}$ labelled physical supports, including the empty graph. Let $C_i$ count the supports admitting an Andrásfai map and $H_i$ count the ordinary-three-colourable supports. Then

$$
\begin{aligned}
8 C_i &=884\cdot8^i +(51i^2+73i+108)4^i
       -(i^4-3i^2-94i+32)2^i+64,\\
4 H_i &=506\cdot8^i +3(5i-2)4^i-6i(i-1)2^i+12 .
\end{aligned}
$$

Consequently exactly $H_i-C_i$ physical supports have circular value three, and $2^{3i+7}-H_i$ have circular value four. The fraction admitting an Andrásfai map tends to $221/256$ and the fraction admitting an ordinary three-colouring tends to $253/256$.

| Index | All supports | Some Andrásfai map | Circular value 3 | Circular value 4 |
|---|---:|---:|---:|---:|
| 3 | 65,536 | 63,068 | 2,255 | 213 |
| 4 | 524,288 | 491,800 | 29,515 | 2,973 |
| 5 | 4,194,304 | 3,844,168 | 317,691 | 32,445 |

For an exact counting proof, fix the exterior and keep, for each applicable forbidden word, the length of the prefix already matched greedily. A kept letter advances exactly those entries currently waiting for it. Reaching the entire forbidden word kills the state. A deleted letter preserves every entry. Thus the sum of both transitions counts physically distinct subsets, even when their remaining words coincide. Denote by $T$ the one-column transition on $ABC$. The final short column is $AB$. If $v$ counts all acceptable choices at that final column, the desired count for a fixed exterior is the entry of $T^{i-1}v$ at the all-zero prefix state. For the 256 exteriors there are respectively 754 and 346 reachable states summed over the two families of transfers.

The checker applies the following two polynomials directly to each integer terminal vector, verifying zero in every component.

$$
P_C(x)=(x-8)(x-4)^3(x-2)^5(x-1),\qquad
P_H(x)=(x-8)(x-4)^2(x-2)^3(x-1).
$$

Hence the two sequences obey those exact recurrences. The displayed formulas are linear combinations of a polynomial in $i$ times $8^i$, $4^i$, $2^i$ or $1$, with degrees below the respective root multiplicities. Each obeys the same recurrence. The exact initial values through the relevant recurrence order, as well as ten further terms, agree. This proves the formulas for all indices. As a check at the smaller original Vega13, the same transfer gives 8,072 Andrásfai-mapped and 8,183 ordinary-three-colourable supports at $i=2$.

## Sparse halves and small outside mass

A normalized original weighting supported on any of the $C_i$ domains has a half of unordered cost at most $1/50$. Equality holds exactly on a complete balanced physical five-cycle blow-up. A further graph mapping to the physical domain inherits the same sparse-half and equality statement. For the 35 nonuniversal exterior types, if some such domain carries all but $27/(5600000(3i+7)^2)$ of the weight, the same assertion holds with arbitrary remaining weight. Indeed the explicit maps above take values in $A_3$, any folded five-cycle fibre has at most $3i+7$ original sites, and the verified eight-site radius is $R_2/14$ with $R_2=27/(400000K^2)$. In the 221 universal exterior types the preceding inverse-polynomial all-index bound applies. [Physical closure and stability](https://github.com/tharunekam/math-work/commit/8f4fa79582e2c815105ad1c3044ebdde913090df) · [Eight-site physical margin and collar](https://github.com/tharunekam/math-work/commit/9fcdeb41c5af172f691d4fb0f7a00aa0c1b6e37e)

The portable programs are `verify_partial_exterior_words.py` and `verify_all_index_word_counts.py` in this directory. The former regenerates every bounded word and replays the 600 stored physical maps and colourings. The latter independently constructs the integer column recurrences and checks their annihilators at every reachable state.
