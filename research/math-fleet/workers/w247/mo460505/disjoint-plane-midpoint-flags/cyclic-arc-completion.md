# Partial cyclic class covers for the fourteen-hole case

Assume the [maximal 3-arc](empty-block-code.md) has a cyclic STS(13) on its distinguished 13-set, and its 117 triples and 39 exterior classes are invariant together under a simultaneous rotation of order thirteen. We enumerate the partial constructions under this assumption and allow every possible completion of the remaining 26 blocks. There are three labelled partial covers on two starters. Each one fails the final six-clique decomposition.

## Finite scope

Label the distinguished 13-set by $\mathbb Z/13$, with the translates of $\{0,1,4\}$ and $\{0,2,7\}$ as its local lines. The rotation has one fixed hole and thirteen moving holes: it cannot fix all fourteen since the colors of hole pairs rotate. Label the fixed hole $\infty$ and the moving holes by $\mathbb Z/13$. For the one-factor of color zero normalize the partner of $\infty$ to zero by translating hole labels. The remaining six disjoint pairs partition $\{1,\ldots,12\}$. Their six absolute differences modulo 13 must be $1,\ldots,6$ in some order. This condition is also sufficient for the thirteen translates to form a one-factorization of $K_{14}$.

The checker enumerates the 133 normalized starters by choosing a partner for the least unused residue and requiring a fresh absolute difference. Each starter gives a doubled STS(27). A parallel class consists of two disjoint pure triples and one hole pair of each color outside those six pure directions. The seven hole pairs must cover all fourteen holes. The program checks all such choices. Every class has orbit size thirteen, since a fixed class of nine triples would contain a fixed triple and there is none.

An invariant family of 39 classes consists of three complete class orbits. No two of its classes may meet twice, and each triple must occur three times. The nine orbits of triples each have length thirteen. Consequently it is enough to require that the three representative classes use exactly three triples from each triple orbit, after checking overlaps with all rotations. Every surviving orbit triple is then independently expanded into its 39 classes and 117 six-blocks. The program checks that exactly 1,755 distinct point pairs are covered and all 390 missing pairs are on the 39 exterior directions.

## Completing the residual graph

The checker enumerates every six-clique in the residual graph, then tries to cover each edge exactly once. It branches on an uncovered edge with the fewest compatible cliques and permits arbitrary choices of subsequent cliques. This final search imposes no cyclic symmetry. Across the three partial covers the residual graphs have 0, 13, and 130 six-cliques. In the first two cases an edge is in no six-clique. In the third, each edge starts in at least three cliques. Number the exterior class vertices from 0 through 38 in the order of the stored representatives and rotations. The edge $(0,24)$ has exactly three choices. Selecting them in the archived order rules out, respectively, all four ways of covering $(1,30)$, $(0,16)$, and $(2,14)$. The exact-cover recursion therefore ends after four nodes.

The maximum numbers of pairwise edge-disjoint six-cliques in the three graphs are respectively 0, 13 and **17** when ordered by their number of six-cliques. The checker computes this by forming the compatibility graph on candidate six-cliques, joining two candidates if they share at most one vertex. A greedy proper coloring bounds the size of a clique during exact branch and bound. The output includes each maximum packing as a list of six-subsets. Even the best partial system reaches only 134 of the required 143 direction blocks while its original 117 blocks are retained.

For the 130-clique graph, the fractional packing optimum is $39/2$. Consider the 39 residual edges obtained from $(0,6),(0,14),(0,18)$ by rotation. Each of the 130 six-cliques contains at least two of those edges, so their total unit capacities bound the fractional packing weight by $39/2$. Equality is achieved by a nonnegative combination of five six-clique orbits: four use weight $1/4$ on each translate and one uses weight $1/2$. The program gives the five representatives and verifies every edge capacity in quarter-units.

[The script](cyclic-arc-completion.cjs) generates all inputs from the formulas. Its [output](cyclic-arc-completion.json) specifies the two positive starters and all three sets of class representatives, so the partial designs can be reconstructed without rerunning the starter enumeration. A triple ID is thirteen times its orbit index plus its rotation coordinate; the orbit ordering and positive starter endpoints appear in the script and output. This result concerns the indicated cyclic initial data. The [complete four-design catalogue audit](https://github.com/tharunekam/math-work/blob/43367e388024595f33f932a4ccfcfdc481d356c9/research/math-fleet/workers/w247/mo460505/catalogue-extremal-projections/fourth-published-design/README.md) separately rules out any admissible thirteen-direction support on the four catalogue inputs. Its restriction is on the whole direction design. Here a completion could have broken every symmetry of the starting 117 blocks. The [predecessor catalogue audit](https://github.com/tharunekam/math-work/blob/d902b42dd18a2fd493498891af6423b884126a7e/research/lefttosolve/mo-460505/DIRECTIONS.md) separately excludes the three classified order-thirteen direction designs from supporting an entire STS(133) geometry.

## A fractional test on the patterned doubling

Remove the requirement that all thirteen translates of a parallel class be chosen together. A useful relaxation lets each of the 1,443 parallel classes of the patterned doubling have a nonnegative weight. Require total weight three on every triple and total weight at most one on every distinct pair of triples. The patterned starter has hole pairs $\{j,-j\}$ for $1\le j\le6$.

There is also a spectral condition necessary for completion. Let $W$ be the 117-by-39 incidence matrix of the triples against genuinely selected classes, and let $N$ be the incidence matrix of the 39 new points against the final 26 empty six-blocks. Then $W^\mathsf TW+NN^\mathsf T=12I+J$. Each class has nine triples and every triple has three classes. It follows that the nonconstant eigenvalues of $WW^\mathsf T$ are at most twelve. For a fractional assignment replace that Gram matrix by $H=\sum_C x_C v_Cv_C^\mathsf T$, where $v_C$ is the triple indicator of class $C$. Its constant eigenvalue must be 27. The upper bound on the other eigenvalues is preserved on averaging genuine selections.

The fractional constraints and this spectral test are simultaneously feasible. For a parallel class let $n_i$ be the numbers of its triples in the nine rotation orbits, indexed as in the program. Assign it the weight
\[
x_C=\frac{379n_0+381n_1-16(n_3+n_5+n_6)}{26328}.
\]
The positive numerators range from 678 to 760. The additive incidence weight of any distinct triple pair is at most $13314/26328$. With $K=117\cdot26328(H-27J/117)$, direct exact matrix multiplication gives
\[
\lVert K^2\rVert_\infty=1064178835846776
 < 1366375147398144=(12\cdot117\cdot26328)^2.
\]
The absolute row-sum bound therefore verifies every nonconstant spectral inequality. This fractional configuration supplies no integral class selection.
