# Eight fractional matching models for rounded six-landmark witnesses

For \(\delta(G)\ge\lfloor n/3\rfloor\), let \(n=3k+r,\ r\in\{1,2\}\). Assume \(G\) is maximal triangle-free with six landmarks such that every vertex sees at most two of them. Their induced graph \(L\) has one of the [eight enumerated shapes](Rounded-six-landmark-defects.md). Let \(H=\overline L\) on the six landmarks. A normal vertex, which sees exactly two landmarks, has type an edge \(ij\in H\). Every such type is populated: the two nonadjacent landmarks \(i,j\) have a common neighbor, and that neighbor sees precisely \(i,j\).

**Uniform structural reduction.** The original uniform graph weighting is within total variation \(6r/n\) of a reweighting supported on its original normal vertices for which each landmark is seen with mass exactly \(1/3\). The resulting distribution of pair types is a convex mixture of the explicit matching patterns in the table. A pattern consisting of three disjoint pairs assigns \(1/3\) to each. A pair of disjoint triangles assigns \(1/6\) to each of its six edges. Within each actual type the reweighting is uniform.

| Landmark graph | Pair types | Three-pair patterns | Two-triangle patterns |
|---|---:|---:|---:|
| \(C_6\) | 9 | 4 | 1 |
| \(P_6\) | 10 | 5 | 1 |
| \(C_5+K_1\) | 10 | 5 | 0 |
| \(C_4+K_2\) | 10 | 4 | 2 |
| \(P_5+K_1\) | 11 | 6 | 1 |
| \(P_4+K_2\) | 11 | 6 | 2 |
| \(2P_3\) | 11 | 7 | 1 |
| \(C_4+2K_1\) | 11 | 5 | 2 |

Write \(A\) for the unsigned six-row incidence matrix of \(H\), \(x\) for the integer pair-type counts, \(n_0\) for the number of empty types, \(q_i\) for singleton counts and \(e_i=\deg(i)-k\). Then \(Ax=k\mathbf1+d,\ d_i=e_i-q_i\), and \(\sum_i|d_i|\le 2(r-n_0)\). Choose \(y\ge0\) minimizing \(\|y-x\|_1\) subject to \(Ay=k\mathbf1\). The feasible set contains a perfect matching multiplied by \(k\), as witnessed for each shape in the table.

The signed incidence columns \(\operatorname{sign}(y_j-x_j) A_j\) for changed coordinates admit no nontrivial nonnegative dependence. Such a dependence would move \(y\) toward \(x\), preserving the incidence equations and nonnegativity and reducing the objective. Consequently a potential \(p\in\mathbb R^6\) has \(p\cdot \operatorname{sign}(y_j-x_j)A_j\ge1\) on every changed coordinate. One can choose \(\|p\|_\infty\le9/2\). To see this, use the graph of changed edges. In a bipartite component fix one coordinate at zero, eliminating the alternating additive freedom, and take a vertex of the resulting pointed polyhedron of potentials. The active constraints must span the rank, so on a bipartite component their tight edges contain a spanning tree. After reversing the signs on one color, neighboring values on this tree differ by one. Their range is at most five; a common translation then bounds their absolute values by \(5/2\). In a nonbipartite component no coordinate is fixed. Every tight-edge component contains an odd cycle by full rank. A tight odd cycle of length \(\ell\) gives \(|p_i|\le\ell/2\) on its vertices by summing its alternating equations \(p_i+p_j=\pm1\). A path to the cycle adds at most \(6-\ell\), yielding \(|p_i|\le6-\ell/2\le9/2\).

It follows that \(\|y-x\|_1\le p\cdot A(y-x)\le(9/2)\|d\|_1\le9(r-n_0)\). The total of \(y\) is \(3k\). Removing the original incomplete types costs at most \(2r\) in \(L^1\) counts, and rescaling \(y\) to have total \(n\) costs \(r\). Dividing by \(2n\) proves the variation estimate. Every original vertex has weighted degree at least \(1/3-19r/(3n)\) after reweighting. An original graph half constructed in the new capacities can be brought back to uniform capacities at energy cost at most \(3r/n\), by clipping and filling as in the [physical transport lemma](Rounded-six-landmark-selector-atlas.md).

To enumerate the extreme pair profiles, scale a feasible point so each landmark incidence is one. At a vertex the edge columns on its positive support are linearly independent. A degree-one landmark forces a single component edge of weight one because its neighbor's entire incidence is thereby used. All other components have minimum degree at least two and at most as many edges as vertices by independence, so they are cycles. An even cycle has an alternating dependence. Every odd cycle has edge weights \(1/2\). On six vertices this leaves precisely three disjoint edges or two disjoint triangles. The independent [standard-library enumeration](verify_rounded_matching_cores.py) checks all 15 perfect matchings and ten unordered partitions into triples in each concrete complement. Its [complete list](rounded-matching-cores.json) specifies every pattern in original label order.

## The \(C_5+K_1\) shape at \(n=3k+1\)

Let \(z\) be the isolated landmark and label the five cycle landmarks in cyclic order around the **complement** pentagon. The original \(z\) is the unique empty-type vertex. Every other vertex sees two landmarks and each landmark has degree exactly \(k\). The five positive spoke counts \(y_i=|\{v:N(v)\cap L=\{z,i\}\}|\) sum to \(k\). For the five core types let \(p_j\) be the count seeing precisely \(\{j,j+1\}\). The five incidence equations \(p_{i-1}+p_i=k-y_i\) have the unique solution
\[
                        p_j=y_{j-1}+y_{j-3}\qquad (j\bmod5).
\]
Thus each unit of \(y_i\) supplies precisely one copy of the matching \(\{zi,(i+1)(i+2),(i+3)(i+4)\}\). These counts describe the actual vertices after deleting \(z\), without perturbing any remaining class.

All spoke vertices form an independent set. A vertex of spoke type \(i\) is adjacent to \(z\); every further neighbor lies among the three core types not containing \(i\). Those three types have total size \(2k-(k-y_i)=k+y_i\). The vertex sees at least \(k-1\) of them and misses at most \(y_i+1\). Among the three eligible types only the two disjoint outer edges of the four-landmark path can be adjacent. For each particular spoke vertex the core vertices it misses provide a vertex cover of that bipartite link of size at most \(y_i+1\). The assertions concern actual vertex neighborhoods and are independent of any completion of the type graph.
