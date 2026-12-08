# Eleven points determine two distances of multiplicity at most eleven

Let $A$ be eleven distinct points in the Euclidean plane. An occurring distance is rare when at most eleven unordered pairs of $A$ realize it. The argument below uses the finite signed Gram catalogues recorded on W50, a six-pin and seven-pin recurrence, and the regular-eleven-gon conclusion of `CanonicalElevenRegular.lean`. It imposes no upper bound on the multiplicity of a distance.

There are 55 pairs. With at least six distances and at most one rare distance, at least five hues would occur twelve times each, which exceeds 55. We can therefore name all distances by at most five colors. A sparse subset uses at most four. The following cases exhaust the possibilities.

## Seven sparse original sites

Normalize the seven pins up to renumbering their vertices and the occurring hues. The lower signed count gives 36 possible seven-site words for at most four hues. Seven collinear sites are impossible here, since their distances from one extreme include six distinct values. In particular three pins are noncollinear. Distances to them determine any further point uniquely, so the four further sites have distinct seven-spoke words and may be ordered by their base-five codes.

Recompute the raw incoming words with no multiplicity cut. Every four-, five- and six-pin restriction with a new site must belong to its certified lower positive bank whenever its hue count lies within that bank's scope. Reading these checks in fixed original pin order leaves 5,598 candidate incoming words. For two or more new sites, every one-site deletion must occur in the preceding stage. The signed list of 477 impossible six-site patterns supplies additional independent rejections after any pin/hue permutation; each stored obstruction records the actual six original vertex positions.

The frequency condition can be checked early without assuming that all five nominal labels have already occurred. For each presently positive count $c$, record the deficit $\max(0,12-c)$. At most one occurring hue may stay below twelve. The sum of deficits less their largest is a lower bound on the number of further pairs needed. If it exceeds the remaining number of the 55 pairs, the partial word cannot have an admissible completion. At the final level it is exactly the test that at most one positive frequency is below twelve.

| Total sites | Candidate words | Excluded by deficit | Excluded by signed six-site obstruction | Retained |
| --- | ---: | ---: | ---: | ---: |
| 8 | 5,598 | 0 | 5,362 | 236 |
| 9 | 4,895 | 0 | 3,710 | 1,185 |
| 10 | 13,227 | 11,960 | 447 | 820 |
| 11 | 91 | 91 | 0 | 0 |

A second run deferred the deficit check to the end. All 126,500 surviving eleven-site words had at least two positive frequencies of at most eleven, even though the physical filters retained some unrealizable words. The calculations are in `check-uncapped-eleven-sparse-seven.js` and `uncapped-eleven-sparse-seven-counts.json`.

## Six sparse original sites and no sparse seven

There are 111 normalized possible six-pin words. Every seven-site restriction uses all five hues. A given distance cannot occur fourteen times on any seven planar points. In its simple equal-distance graph, two distinct vertices have at most two common neighbors because two distinct same-radius circles meet in at most two points. Consequently the sum of the seven degree binomial coefficients $\binom{d_i}{2}$ is at most $2\binom{7}{2}=42$. Fourteen or more edges force this sum to be at least $7\binom{4}{2}=42$ by discrete convexity. Equality forces all degrees to be four. Two nonadjacent vertices would then have four neighbors each among only five available vertices and hence three common neighbors, a contradiction.

There is also a direct certificate requiring only the two-circle observation. Among all $111\cdot5^6$ possible assignments to six incoming spokes, just twelve produce five positive frequencies and one frequency above thirteen. For each of the twelve the supplied certificate identifies two distinct centers, the common hue, and three distinct common neighbors. All other nonsparse seven-site assignments have the local cap thirteen and consequently fall within the prior signed single-star proof. Its 770 admissible single stars cover every physically possible single star.

The prior signed pair census covers all locally capped eight-site words for which every seven-site deletion uses five hues. Combine every unordered pair of distinct possible single words with every possible mutual hue. Exactly nine candidate words have a frequency exceeding thirteen. Eight contain a sparse seven and were settled above. The ninth has six-pin root 4, sorted external star codes 2586 and 12882, mutual hue 0, and frequency vector $(14,5,4,3,2)$. Add precisely this possibility to the 351 existing pair entries. The graph of pair-compatible distinct stars then yields 161 three-star cliques, 90 four-star cliques and 36 five-star cliques. Their 180 full assignments of mutual hues each have at least two rare positive frequencies. These are necessary pair restrictions, so exact physical realizability of a surviving pair need not be assumed. The complete histogram of each accepted assignment and the heavy-seven witnesses are preserved in `uncapped-eleven-sparse-six-certificate.json`; the replay is `check-uncapped-eleven-sparse-six.js`.

## No sparse six

Every six-site subset has at least five distances, so the ambient set has exactly five. The W50 theorem `Erdos132.ElevenRegular.regular_of_no_sparse_six` identifies $A$ as a regular eleven-gon using its actual Euclidean distances. For each cyclic step $j=1,\ldots,5$, precisely the eleven unordered pairs $\{i,i+j\}$ have the corresponding chord length. The five lengths are distinct. Each has multiplicity eleven.

## Verification status

The new uncapped counts above have exact programmatic replays. At this revision the transitive stock-Lean verification of the uncapped recurrence and its physical original-plane transfer remains in progress. The lower signed catalogues, the stock axiom reports for separately accepted declarations, and earlier capped results retain their own verification records. This proof is the eleven-point instance of the finite conjunct, not a resolution of the full Erdős problem.
