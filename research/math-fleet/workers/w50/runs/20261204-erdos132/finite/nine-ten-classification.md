# Erdős 132 at nine and ten planar points

Call a positive distance *rare* if at most \(n\) unordered pairs of an \(n\)-point set realize it. Every nine-point and every ten-point planar set has at least two rare distances. The proof below uses a published classification. The coordinate counts have a separate Lean source. The classification and its application to the canonical theorem still require formal proofs.

## The four nine-point patterns

Erdős and Fishburn, Theorem 1, pp. 116–117 and Fig. 1, prove that the maximum sizes of planar sets determining exactly one, two, three and four distances are 3, 5, 7 and 9. Up to similarity, there are precisely four nine-point four-distance configurations. In the regular nonagon the four unoriented cyclic steps each contribute nine pairs. The other three models have the following spectra. Distinct squared lengths correspond to distinct positive distances. [Published paper](https://doi.org/10.1016/0012-365X(95)00153-N) · [Full paper and figure](https://www.math.ucdavis.edu/~deloera/MISC/LA-BIBLIO/trunk/Erdos2.pdf#page=3)

| Model | Squared lengths, in increasing order | Unordered-pair counts | Rare lengths |
|---|---|---|---:|
| Regular nonagon, unit circumradius | \(4\sin^2(\pi j/9)\), \(1\le j\le 4\) | 9, 9, 9, 9 | 4 |
| Left lattice model | 1, 3, 4, 7 | 16, 9, 7, 4 | 3 |
| Middle lattice model | 1, 3, 4, 7 | 15, 9, 6, 6 | 3 |
| Three equilateral triangles | \(21-12\sqrt3,\ 6-3\sqrt3,\ 12-6\sqrt3,\ 3\) | 6, 18, 6, 6 | 3 |

For the lattice models use the axial basis at 60°, so \(Q(u,v)=u^2+uv+v^2\). In the left model the successive rows \(y=0,1,2\) have \(x\)-coordinates \(\{0,1,2\},\{-1,0,1\},\{-1,0,1\}\). In the middle model the rows \(y=0,1,2,3\) have \(x\)-coordinates \(\{0,1\},\{-2,-1,0\},\{-2,-1,0\},\{-1\}\). For the remaining model use three unit vectors at mutual angles 120° and place one point on each axis at each signed radius \(1,1-\sqrt3,\sqrt3-2\). Taking the first two vectors as the basis gives \(Q(u,v)=u^2-uv+v^2\). The four frequency multisets in the table differ. Thus the four explicit models exhaust the four published classes regardless of how one labels the figure.

## Deductions for arbitrary sets

**Nine points.** At most one rare distance would force at most four distinct distances, because four frequent distances already use at least 40 of the 36 pairs. The maximum sizes for one through three distances force exactly four. The table gives at least three rare distances in each such model, a contradiction. For a set with more than four distances this argument proves the required two directly by counting.

**Ten points.** There are 45 pairs and the four-distance maximum is nine points. If at most one distance were rare, there would consequently be exactly five distances with multiplicities \(11,11,11,11,1\). Let \(u,v\) be the endpoints of the unique singleton edge. Deleting either endpoint removes that length and preserves each other length, since only nine incident pairs are deleted. Each resulting nine-point set has four distances, all with multiplicity at most 11. The table forces both deletions to be regular nonagons. Their circumcircles coincide because they share eight points, including three noncollinear ones. All ten points thus lie on one circle. For a fixed positive chord length each point has at most two neighbours, so at most ten unordered pairs realize it. This contradicts multiplicity 11.

There is also a deletion proof using only the regular nonagon's four 2-regular distance graphs. At each of the eight shared points \(z\), subtract the other shared neighbours from the two degree counts for each colour. The two resulting equal indicators imply \(d(z,u)=d(z,v)\). All eight shared points would lie on the perpendicular bisector of \(uv\). Eight collinear points determine at least seven positive distances from the extreme point alone, contradicting the four-colour bound on either deletion.

## A finite route for Lean

The classification can be replaced by an upper bound on realizable edge-colourings. It suffices to prove that the four surviving nine-point patterns with at most four colours have the table's four spectra, that the \((9,9,9,9)\) pattern has degree two in every colour at every vertex, and that no four-colour ten-point pattern survives. These are assertions about colourings of complete graphs up to permutations of vertices and colours.

I reran the independent candidate generator from Alon Amit's certificate repository with at most four colours and restricted each parent level to at most four colours. Every rejected canonical key matched a certificate. I verified each retained rejection identity by exact integer polynomial arithmetic. The one-colour four-point base case has a separate verified identity. [Pinned generator, checker, lists and certificate formats](https://github.com/alonamit1729/planar-distance-sets/tree/2291ca086a40cbe91af37edcaaa608d5d0b4cab1/seven-distances/certificates)

| Number of vertices | Candidates | Retained | Algebraic rejection certificates |
|---:|---:|---:|---:|
| 5 | 502 | 269 | 233 |
| 6 | 4,946 | 111 | 4,835 |
| 7 | 37 | 36 | 1 |
| 8 | 14 | 14 | 0 |
| 9 | 4 | 4 | 0 |
| 10 | 0 | 0 | 0 |

Together with the base case there are 5,070 identities. Each writes a nonzero integer times a product of positive squared lengths and nonzero differences of distinct squared lengths as a sum of polynomial multiples of \(3\times3\) minors of a twice-Gram matrix. The row and column triples of a minor may differ. Such minors vanish for real planar points. The ≤4-colour tables are sufficiently small to encode as data. Lean must still prove soundness of the polynomial evaluator, mixed-minor vanishing, completeness of the finite colouring enumeration up to relabelling, and the transfer to unordered-pair multiplicities. One can avoid proving the canonical form minimal by checking explicit relabelling witnesses for pruned branches. A matching file hash or the Python run alone establishes none of those Lean statements.

## Three rare distances and sharp examples

A stronger conclusion follows from the published six-colour enumeration and its supporting tables. For nine points, the 4, 53 and 578 patterns with four, five and six colours have at least 3, 3 and 4 rare colours respectively. For ten points the 19 and 209 patterns with five and six colours have at least 3 and 4. I computed those minima from the pinned pattern tables. At seven or more colours, counting alone gives at least three rare colours in both sizes. The left lattice example attains three at nine points. For ten points remove \((0,1),(0,3)\) from the twelve-site triangular model in `TriangularModels.lean`. Its squared lengths \(1,3,4,7,9\) occur \(18,11,9,6,1\) times, attaining three. Proving the stronger lower bound this way relies on the larger lists' completeness. The four-colour certificate replay above covers only the two-rare proof. [Szöllősi–Östergård, Table 9](https://doi.org/10.37236/8565) · [Pinned nine-point table](https://github.com/alonamit1729/planar-distance-sets/blob/2291ca086a40cbe91af37edcaaa608d5d0b4cab1/seven-distances/certificates/L9.json) · [Pinned ten-point table](https://github.com/alonamit1729/planar-distance-sets/blob/2291ca086a40cbe91af37edcaaa608d5d0b4cab1/seven-distances/certificates/L10.json)

`NineTenModels.lean` computes all three nonregular nine-point spectra and the ten-point witness by kernel `decide`. The exotic model uses pairs of integers representing \(a+b\sqrt3\). Its Lean statement concerns the coefficient pairs. Their faithfulness over the reals follows from the irrationality of \(\sqrt3\) and the displayed coordinate formulas. The witness statements themselves are finite arithmetic. Applying them to an arbitrary Euclidean point set remains a separate theorem.
