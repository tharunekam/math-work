# Multiplicity of maximizing phases under private-site permutations

Fix x and a maximizing assignment for I=[1,H] with H=Y(x). Release m rows R. Write U for the residual interior, Uplus for U together with the right exterior E=H+1, and k=|U|−m. Every released row has a site private even among all original prime rows, since a redundant row could cover E. Choose one such site per row. The k remaining points in U each have at least one original owner in R. Discard one chosen owner per extra point, with repetitions allowed. Among the at least m−k retained rows T, the sites missed by the complementary rows are precisely their designated private sites. Each extra residual point is covered by a discarded row, as is the designated point of each discarded row. Original hits outside U stay fixed.

For any such tight T, write t=|T| and enumerate its rows q_i and residual sites s_i. The full t sites have different residues modulo every q_i. To see this, suppose two sites agree modulo q_i. Assign q_i to that common class. Use t−2 other rows for the remaining t−2 sites and the last row for E. This contradicts extremality, including when t=2. The earlier endpoint argument shows the site residues also miss the residue classes of 0 and E in each coordinate.

Every bijection from the t rows to the t sites now supplies a distinct normalized maximizing phase with all complementary rows fixed. In the reverse direction, any full cover with that fixed complement must assign each of the t sites to a row; none of those rows can hit two sites. Hence the fibre contains exactly t! normalized phases. In particular, if G is the number of maximizing CRT phases for the full primorial, then

    G ≥ (max{m−k,0})! .

This gives a constraint on every maximizing cover with a specified global multiplicity. Writing L(G) for the greatest t with t!≤G, every released set of m rows must expose at least 2m−L(G) sites. Independently, it always exposes at least m sites.

## All tight subsets of a fixed phase

Let P₁ be the rows with exactly one genuinely private site each. A subset T of P₁ is tight precisely when it contains no full set of original owners of a multiply covered site. This describes a family of subsets closed under taking smaller subsets. Several tight families can overlap and their union can fail to be tight.

A permutation of a tight family changes exactly the rows moved by that permutation. Different normalized residues of its private sites prove the forward direction, and a fixed row plainly keeps its old class. For any tight T and V of this same original phase, the intersection of their two sets of attainable assignments is precisely the set attainable on T ∩ V. An attainable assignment which agrees with the original off T ∩ V comes from a permutation of T fixing every row outside the intersection. Its nontrivial cycles therefore lie inside the intersection.

Consequently the number of distinct assignments obtainable from this phase by permuting some single tight family is the sum of the derangement numbers !|S| over all tight S, including the identity at the empty set. Indeed the exact set of changed coordinates is S and its permutation on S is a derangement. Distinct supports give distinct assignments. Repeating exchanges can reach more phases as the private rows change.

TightPhases.lean proves residue separation using explicit transpositions, the validity of every permuted cover, and distinctness of normalized phases. It uses only the original noncoverability at H+1. The extraction of a tight family of size at least m−k and its cardinality consequences are written proofs above.

## Check against published maxima

Ziller and Morack tabulate every maximizing half-interval residue vector for the first 53 odd-prime cutoffs. Their paper also studies symmetries in prime processing order, including Proposition 2.1. The computation here changes normalized residue assignments and treats each distinct published row as a separate vertex. The script reads the authors' original data from [remainders.txt](https://arxiv.org/src/1611.03310v2/anc/remainders.txt). Its input SHA-256 is c615edcac626c152d17e7ab2756cce1cdaa5ed0e133f8329c64d1c3d9be00ade.

Across all 53 cutoffs, the program verifies all 1,311 labelled maximizers, all supplied interval sites and both surviving endpoints. It enumerates all tight two-row swaps, checks that each gives a distinct vector also in the published table and records 3,007 undirected edges and 186 connected components. At prime 79 the 144 vertices give 360 edges, eight components of size 6 and four components of size 24. In the components of size 6 there are three exchangeable single-private rows per vertex; in the components of size 24 there are four.

The rows of the original table cannot in general be divided canonically into one symmetric group per maximizing assignment. At prime 109 there are two components of size 42, at 139 and 151 there are components of size 3, and at 163 there are components of size 4. The per-cutoff output lists all component sizes and distinguishes the entire set of one-private rows from its largest tight subset. The elementary Lean theorems apply at every cutoff; the exchange-graph census uses the finite published vectors.

## Residual total domination

Project each site to its residues modulo the released primes. Two vertices in the product of the complete graphs on these residue alphabets are adjacent when they differ in every coordinate. Uplus is a total dominating set after projection. For every vector of selected classes on R, the enlarged interval must retain a site missed by those classes and by the fixed rows. The left augmentation has the same property after a translation. The projected U alone fails total domination, since the original vector of released classes covers the whole interior. Furthermore every vector not dominated by U is adjacent to both exterior sites. ResidueDomination.lean proves the right residual and the two exterior neighbors for every such phase.

The unitary Cayley graph and the relation between its total domination number and the Jacobsthal function are established in the literature. For m released primes q, Corollary 2.2 of Harish Vemuri's *Domination in direct products of complete graphs* gives the uniform lower bound (1−o(1))m times the product of q/(q−1) for ordinary domination as m grows. The projected augmented set totally dominates, so its cardinality |U|+1 obeys the same lower bound. In particular, taking all released primes through y and keeping all larger prime phases of a maximizer at x≥y fixed exposes at least (e^γ−o(1))y interior sites, using the prime number theorem and Mertens' product. This asymptotic consequence applies the published analytic inputs. The finite coordinate proof and the residue-table algorithms are recorded separately. [Vemuri, arXiv:1908.02445](https://arxiv.org/abs/1908.02445)

These results do not determine an asymptotic equivalent or explicit Θ model for Y(x).
