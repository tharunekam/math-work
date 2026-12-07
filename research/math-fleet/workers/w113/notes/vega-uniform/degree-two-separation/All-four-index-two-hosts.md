# A common strict sparse-half bound on all four index-two Vega degree polytopes

For each of the four index-two Vega hosts obtained from the 13-vertex graph by the indicated deletions, let \(w\) be a nonnegative normalized weighting such that every retained neighborhood has weight at least \(1/3\). The certificates give a true half \(0\le x\le w\), \(\sum x_i=1/2\), with the following upper bounds on unordered edge cost.

| Deleted vertices | Certified upper bound | Gap below \(1/50\) | Rational mixed coefficients checked |
|---|---:|---:|---:|
| None | \(4317601/216000000\) | \(2399/216000000\) | 3,654 |
| 3 | \(4318919/216000000\) | \(1081/216000000\) | 55,080 |
| 12 | \(4318919/216000000\) | \(1081/216000000\) | Source-preserving graph isomorphism with deletion 3 |
| 3 and 12 | \(1071047/54000000\) | \(8953/54000000\) | 1,584 |

The overall index-two bound is \(1/50-1081/216000000\). These are certified upper bounds on the minima throughout the indicated domains. The common index-two gap exceeds \(23/18000000\), so the separate certificate for indices \(i\ge3\) supplies the same uniform margin at every Vega index.

## Ordered barycentric coordinates

The verifier derives the vertices \(w_j\) of the original polytope directly from the graph and threshold. Write the given weighting as \(w=\sum_j \lambda_jw_j\), with nonnegative coefficients totaling one. On a chosen group of vertex indices with \(\lambda_{j_1}\ge\cdots\ge\lambda_{j_k}\), replace each original generator \(w_{j_\ell}\) by the average of the first \(\ell\) generators of that group. The same \(w\) is a convex combination of these new generators and the untouched generators. Its successive coefficients are \(\ell(\lambda_{j_\ell}-\lambda_{j_{\ell+1}})\), where the final subtraction uses zero. Expanding the prefix averages telescopes to the original coefficients. Ordering only a prefix of a group leaves the remaining group members unrestricted. The packets use disjoint groups.

Every host automorphism permutes the polytope vertices. An arbitrary ordering of the first group is equivalent to one of the recorded representatives. For each such representative the verifier checks that all completions of all further partial orders are covered. This covers equality of coefficients because either compatible ordering gives the same \(w\).

## Physical halves and mixed controls

In each resulting region the packet supplies a single probability distribution \(p_o\) on vertex orders. Greedy filling along order \(o\) gives an exact half \(s_{o,j}\) of each region generator \(u_j\). For \(w=\sum_j\beta_j u_j\), the subweight \(s_o=\sum_j\beta_j s_{o,j}\) is a true half. The verifier bounds
\[
 \tfrac12 \sum_o p_o s_{o,i}^{\mathsf T} A s_{o,j}
\]
for every pair of region generators. Averaging with nonnegative factors \(\beta_i\beta_j\) gives the same upper bound for the expected cost. One of the physical halves achieves a cost at most that large.

For the doubly deleted host the packet uses 12 order representatives, two regions per representative, and all 10 graph automorphisms. The singly deleted host uses 6 order representatives, 60 regions per representative, and all 4 automorphisms. The other singly deleted graph is isomorphic. The verifier checks every adjacency of an explicit bijection, so pulling back halves preserves capacities, total mass, the degree condition and the full quadratic cost.

The undeleted proof uses the separate cubic interpolation described in **Conditioned-halves.md**. The three independent coefficient counts total 60,318 across the four variants. The index-two proof depends only on the original adjacency, rational degree vertices, finite order distributions, and the convex-combination identities above.

Run the two commands below in this directory.

~~~sh
python3 -S verify_conditioned.py conditional-0.json
python3 -S verify_chambers.py chamber-single.json chamber-double.json
~~~

The programs use exact integer and rational arithmetic throughout certificate replay. The original sources, witnesses and returned digests are preserved with the packet.
