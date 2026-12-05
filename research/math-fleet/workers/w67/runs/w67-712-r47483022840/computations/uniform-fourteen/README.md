# Uniform fourteen-colour template bound

A cyclic partition into classes of sizes 4, 5, 5 admits 1515 of the 2744 ordered triples. All 38,416 ordered quadruples pass the tetrahedron test. Write E for the ordinary triple count, A for the number of directed pairs, and B=2E+A. The witness has E=220, A=65, B=505.

The finite thirteen-colour bound B≤404 implies 11B+A≤5656 by summing over the fourteen single deletions. Every pair of outgoing arcs at one source forbids one ordinary triple. These forks have unique sources, so E+Σ binom(dᵢ,2)≤364. Minimizing the sum at fixed A gives B≤505 for E≤217. The prior ordinary census gives E≤220. We exclude B≥506 for **every** 219-edge skeleton and for each of the 286 supplied 220-edge representatives. For E=218 we exclude B≥507.

## Extending a thirteen-colour parent

Choose a vertex whose deletion retains the most ordinary triples. When E=219, at least 173 remain because ⌈11×219/14⌉=173. The thirteen-vertex ordinary maximum is 174. For deleted vertex x write O,I,H for its outgoing, incoming and blank neighbours, d=|O|, b=|H|, C=O∪H. The parent has p=A−13+b arcs. The new ordinary link can omit at most M=78−(E−e) old pairs, where e is the parent edge count. It must omit every pair of O and each ordered parent arc whose source belongs to I, viewed as an unordered pair. These sets of pairs are disjoint. The latter pairs are distinct because opposite arcs cannot coexist. Thus
`M ≥ binom(d,2)+p−Σ(i∈C) outdegree_parent(i)`, and M≥binom(d,2).

Each parent outdegree is bounded by the independence number of its ordinary link. Optimizing d and replacing the sum over C by the largest d+b row capacities produces the table in results.json. The exact independent thirteen-colour enumeration bounds p by 57 if e=173 and 56 if e=174. At E=219, deletion averaging bounds A≤69. The row-capacity inequalities exclude A=69 for all parents, and A=68 except at e=173,b=2. In this last case p=57, so only 1461 parent representatives can contribute. The stronger checker branches on incompatible opposite arcs, recomputes the exact maximum independent set of each restricted row, and tests both the overall p and the required sum over C at every branch. It excludes all 136843 candidate subsets in 410721 calls. This gives B≤505 at E=219.

## The 218-edge case

Convex fork counting gives A≤71. If A=71, each thirteen-deletion retains at least 58 arcs. The exact thirteen-colour bounds at 173 and 174 edges imply all ordinary degrees are at least 46. Put uᵢ=dᵢ−5. Then Σuᵢ=1 and Σuᵢ²≤3, so all dᵢ≥5 except possibly one vertex of degree 4. For any v, missing ordinary triples through v include its own outgoing forks and forks centred at the sources sending an arc into v. If b counts the blank neighbours of v, there are 13−dᵥ−b such sources. Their contribution is at least 4(13−dᵥ−b)−1, since at most one source can have degree 4. Thus the ordinary degree of v is at most 27+4dᵥ−binom(dᵥ,2)+4b≤37+4b. Every vertex needs b≥3. The total number of blank incidences is only 2(91−71)=40, a contradiction.

If E=218 and A=70, a parent with at least 173 ordinary triples must have exactly 173 and b=0. Its forced absent-pair bound is at least 40 against a budget of 33. Hence **any remaining case with E=218,A=70 has minimum ordinary degree at least 46**.

## Reproduction and ordinary inputs

Run `node check.mjs` in this directory. Its thirteen-colour inputs and independently attained maxima are in the adjacent uniform-thirteen directory. The 286 fourteen-colour inputs in ordinary220.txt were decoded from historical14.gz in the near-order15-16-maps archive (Git blob 858912d123c4101f865aab11a398cad185dce1b7). The inflated 286×46-byte input, with little-endian membership bits in lexicographic triple order, has SHA-256 1387fe3cfad24e72c0bf51e72ad2c97c7cde4953a915be15381af93b1476f910. The historical roster and the separate native proof that 221 edges are impossible have distinct coverage requirements. The direct 220-edge conclusion here applies to the supplied roster. A general bound of 506 for all fourteen-colour scores additionally requires completeness of that roster or a direct argument for all dense parents. All numerical results here were computed in V8. These are finite results toward Erdős 712, whose requested general theorem remains unproved.
