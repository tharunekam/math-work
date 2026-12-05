# No rank-three point action in a (133,3,13) geometry

Every group acting transitively by automorphisms on the 133 physical points has permutation rank at least four. Here rank is the number of orbits of the stabilizer of a point on all 133 points, including the fixed point itself.

The preceding physical-line parity theorem assigns one of two invariant colours to each physical line. At each point both colours occur on odd numbers of the 66 incident lines. Colour a pair of distinct physical points by its common line. The two pair colours are symmetric. Thus rank two is impossible. At rank three, the two non-diagonal orbits on ordered pairs must be exactly the two colours, since both colours are nonempty and invariant.

## Degree and connectivity

Let a be the number of rays in the smaller colour at each point. Point transitivity makes a independent of the point. The smaller-colour graph has degree k=2a. Each of its monochromatic physical lines is counted at three points, and there are 133a/3 such lines. Therefore a is an odd multiple of three with a≤33. The possible degrees are 6,18,30,42,54,66.

Rank three makes each colour graph strongly regular. Indeed, the number of common graph neighbours of two distinct vertices is constant on adjacent ordered pairs and constant on nonadjacent ordered pairs. If a colour graph is disconnected, it is a union of equal-sized cliques. Two vertices in different components have zero common neighbours, so an induced two-edge path within a component is impossible. The clique sizes divide 133. A nontrivial proper clique component would consequently have size 7 or 19.

Such a clique is closed under the Steiner operation, since every pair and the other two pairs on its physical line have the same colour. In an STS(13) any noncollinear triple generates the whole plane. To see this, a proper closed subset of size u is sent injectively by multiplication with an outside point into the 12−u other outside points, so u≤6. A subsystem with noncollinear points has size at least seven, by the Steiner pair and point counts (a nontrivial subsystem order is 1 or 3 modulo 6). Fix a line in the clique. Every other clique point generates a 13-plane along with this line, and the ten points of that plane off the line still lie inside the clique. Distinct such planes meet only in that line. Hence the clique size must be 3 modulo 10. Neither 7 nor 19 is possible. This applies to the complement colour as well.

## The only spectral candidate

Write v=133, let λ be the common-neighbour count on edges, and let μ be the count on nonedges. Connectedness of the graph and its complement gives 0≤λ≤k−2 and 1≤μ<k. The standard two-step path count from one vertex gives

`k(k−1−λ) = (132−k)μ.`

With A the adjacency matrix and J the all-ones matrix, pairwise common-neighbour counts give

`A² = (k−μ)I + (λ−μ)A + μJ.`

On the 132-dimensional space orthogonal to the constant vector the two roots are (λ−μ ± √Δ)/2, where Δ=(λ−μ)²+4(k−μ). If Δ is nonsquare, rationality of the characteristic polynomial forces equal multiplicities, and the trace of A forces 2k+132(λ−μ)=0. If Δ is square, the positive-root multiplicity is

`(132√Δ − 2k − 132(λ−μ))/(2√Δ).`

It must be an integer strictly between 0 and 132. Both roots occur, since a connected noncomplete graph having only one restricted eigenvalue would have its off-diagonal adjacency entries all equal. The script checks the complete finite range by integer arithmetic.

| k | Admissible (λ,μ) |
| ---: | --- |
| 6 | none |
| 18 | none |
| 30 | none |
| 42 | none |
| 54 | none |
| 66 | (32,33), with Δ=133 and multiplicities 66,66 |

## Excluding the conference matrix over the field of seven elements

For the last parameters put S=J−I−2A. The preceding matrix identity gives S²=133I−J, and S has zero row sums. Extend S by a leading zero on the diagonal and by a first row and first column of ones off the diagonal. The resulting symmetric integral matrix C of order 134 satisfies CCᵀ=133I, so its determinant has 7-adic valuation 67.

Let r be the rank of C modulo 7. Row reduction modulo 7 and lifting the elementary operations gives 134−r rows divisible by 7 in a matrix obtained using operations with 7-adic unit determinant. Thus 134−r≤67 and r≥67. On the other hand, CCᵀ=0 modulo 7 says that the row space is totally isotropic for the ordinary dot product. Its dimension is at most 67. At dimension 67 pick a basis of the row space and complete it by vectors dual to this basis for the dot product. The new Gram matrix has block form [[0,I],[I,B]]. Its determinant is (−1)^67=−1, since exchanging the two groups of 67 columns makes it block triangular. But the determinant of a Gram matrix obtained by changing the basis from the standard one is a nonzero square. The nonzero squares modulo 7 are 1,2,4, which exclude −1=6. This contradicts r≥67.

Consequently neither rank two nor rank three can occur. The argument restricts transitive automorphism actions. It leaves asymmetric geometries and actions of larger rank open.

## Unordered pair and root-direction orbits

The same proof applies whenever a point-transitive group has just two orbits on **unordered** pairs. The common-neighbour counts are symmetric in their pair of arguments, so transitivity on each unordered colour suffices for the strongly regular equations. A physical line with a distinguished point corresponds equivariantly to the unordered pair of its other two points. Hence the number of unordered-pair orbits equals the number of orbits on point-line flags. By transitivity on points this is also the number of orbits of a fixed point stabilizer on its 66 incident lines. Every point-transitive group therefore has **at least three orbits of directions at every root**.

It follows as well that a rank-four point action would have three self-paired non-diagonal orbitals. If two were paired by reversing ordered pairs, there would be only two unordered-pair orbits, already excluded.

Run `node verify-parameters.cjs` to regenerate `parameters.json`. The earlier `../verify.cjs` gives the complete local input for the ray parity used here.
