# Fifteen ordered labels and the sharp fourteen-label example

The exact assignment is `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H1`. Its parent reduction has Git blob `d059dd3b395b1106ce8620566f0614a5247c4f27`.

## The exact finite question

Assign a Boolean sign to each increasing triple. On every increasing quadruple, read the four signs in lexicographic triple order. The parent permits exactly the eight words with at most one sign change. A four-chain on (a<b<c<d) has the same sign on (abc) and (bcd). A five-chain has one sign on all three consecutive triples. Can fifteen labels avoid both signs of five-chain while also avoiding a positive and negative four-chain with the same first and last labels?

## Certificate under verification

There are 455 triple variables and 78 variables for endpoint pairs admitting a four-chain. For each quadruple, eight ternary clauses exclude alternating triples of packet positions and two clauses force the endpoint flag from the signs of the two consecutive triples. For each quintuple, two clauses exclude the two monochromatic five-chains. This gives 19,656 clauses. An independent first-UIP solver reported UNSAT. Its untrimmed run encountered 12,520 conflicts. A separate RUP replay of its trimmed trace used 12,225 learned clauses and 269,235 hints. The separately tracked Lean obligations are the translation from the registered hypotheses and a kernel replay of the certificate.

## A sharp lower witness

A leaf of size four has all signs negative. At a split into ordered left and right blocks, a mixed triple receives the positive sign when its middle index is in the left block and the negative sign when its middle index is in the right block. Internal signs come from the corresponding subtree. Write (T(u,d)) for a singleton when either argument is two. Otherwise split it as (T(u-1,d),T(u,d-1)). The tree consisting of the negative four-label leaf followed by (T(5,4)) has fourteen labels.

An independent enumeration tested all 364 triples, all 1,001 quadruples, and all 2,002 quintuples of this explicit tree. The negative four-chains occur on 25 endpoint pairs and the positive four-chains on 13. The two sets are disjoint. The packet-mask histogram, with the first sign in the least significant bit, is `[185,0,0,369,0,0,0,0,323,0,0,0,0,0,83,41]`. This independently checks the chain orientation and detects an off-by-one error in the label count.

## Upper bound for a split at one cut

Suppose a table avoiding the forbidden configurations splits at one cut with the mixed signs specified above. A positive triple in the left block and a negative triple in the right block would give two four-chains with common endpoints: extend the left triple by the last label of the right triple, and prepend the first label of the left triple to the right triple. Thus the left block has only negative triples or the right block has only positive triples. That block has at most four labels. If the left block has only negative triples, the right block has no negative four-chain, because prepending any left label would extend it to five. It also has no positive five-chain. Reversing the roles gives the corresponding bound when the right block has only positive triples.

Any ordered triple table with no positive five-chain and no negative four-chain has at most ten labels. For each ordered pair (i<j), record the two longest same-sign chains ending in that pair, subtracting two from each length. The ranks lie in a three-by-two grid. Associate to each vertex the downward closure of the ranks of all pairs ending there. For (i<j), the rank of ((i,j)) belongs to the down-set at (j) and cannot belong to the down-set at (i): extending any pair ((k,i)) by (j) raises at least one coordinate beyond that pair's corresponding coordinate. Thus the down-sets are distinct. A three-by-two grid has ten down-sets. This proves the upper bound of fourteen for every table admitting the stated cut. The SAT certificate is what covers tables without such a cut.

The split construction is classical. See the 2025 computational-geometry paper [The Erdős–Szekeres Conjecture Revisited](https://doi.org/10.4230/LIPIcs.SoCG.2025.13). The explicit witness and the translation above refer to the exact registered Boolean target. The full cash-prize problem and the independent OMA checker verdict are separate milestones.
