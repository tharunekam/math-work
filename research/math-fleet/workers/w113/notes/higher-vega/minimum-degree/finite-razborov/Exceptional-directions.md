# Eight exact degree bounds for Grötzsch neighborhood types

Suppose a finite triangle-free graph on \(n\) vertices contains eleven vertices spanning the specified Grötzsch edges. The profile of a vertex is the set of its neighbors among the marks, encoded using bits 0 through 10. The twenty marked edges allow 103 profiles. The same argument works for real vertex weights with total \(n\), interpreting degree as neighboring weight.

The following ten profiles are precisely those that need a new degree witness. All the other 93 lie inside a marked neighborhood \(R_j\). If \(m\subseteq R_j\), every neighbor of mark \(j\) has profile disjoint from \(m\). A lower bound for the degree of mark \(j\) therefore supplies a lower bound for the total mass of profiles disjoint from \(m\).

| Direction | 0 | 1 | 2 | 3 | 4 |
|---|---:|---:|---:|---:|---:|
| Three-element soft mask \(S_i\) | 385 | 770 | 548 | 104 | 208 |
| Four-element hard mask \(H_i\) | 417 | 834 | 676 | 360 | 720 |

The only legal strict superset of \(S_i\) is \(H_i\). Call a direction occupied when at least one vertex has either of its two profiles. For each direction \(i\) used in a certificate, choose any actual witness in this union. Every neighbor of that witness has profile disjoint from \(S_i\) by triangle-freeness. Let \(d\) lower-bound the degrees of the eleven marks and the chosen witnesses. The eight rows below cover every subset of used directions up to rotation and reflection. Other directions may also be occupied.

| Directions used | Incidence bound on \(d/n\) | Forced loss per witness, given as soft/hard in the displayed direction order |
|---|---:|---|
| None | \(10/29\) | — |
| 0 | \(11/32\) | 1/0 |
| 0, 1 | \(12/35\) | 1/0, 1/0 |
| 0, 2 | \(14/41\) | 1/1, 1/1 |
| 0, 1, 2 | \(15/44\) | 1/1, 1/0, 1/1 |
| 0, 1, 3 | \(35/103\) | 5/5, 5/5, 0/3 |
| 0, 1, 2, 3 | \(22/65\) | 1/3, 3/3, 3/3, 1/3 |
| 0, 1, 2, 3, 4 | \(5/15\) | 0/1 in each direction |

For example, four occupied directions are impossible at \(65d\ge22n\), including equality. Three consecutive directions are impossible at \(44d\ge15n\), and a spread triple is impossible at \(103d\ge35n\). An opposite pair is impossible at \(41d\ge14n\). With all five directions, \(15d+B\le5n\), where \(B\) is the total number or mass of all hard-profile vertices.

## Proof of the incidence bound

For each pattern let \(v_j\) be the eleven mark multipliers, and \(u_i\) the multipliers of the used directions. Write \(K=\sum v_j+\sum u_i\). If a vertex has legal profile \(r\), its contribution to the weighted sum of the actual mark and witness degrees is at most
\[
s(r)=\sum_{j\in r}v_j+\sum_{i:\,r\cap S_i=\varnothing}u_i.
\]
All the multipliers are nonnegative. The attached integer certificate gives \(M=\max_r s(r)\). Summing yields the more informative inequality
\[
Kd+\sum_r(M-s(r))\,n_r\le Mn,
\]
where \(n_r\) is the total mass of profile \(r\). For the four-direction case the mark coefficients are \(7,5,5,7,3,4,4,4,4,6,4\) and the witness coefficients are \(4,2,2,4\). Each of the four occupied directions has positive loss on both its profiles. A finite witness contributes at least one unit vertex to its direction. In the weighted version an equality exclusion uses positive mass in a losing direction. A degree hypothesis at a zero-weight point alone gives only the non-strict bound.

For the five-direction case the mark multipliers are one on each non-apex mark and zero at the apex. Each direction has multiplier one. All hard rows have score four, all soft rows have score five. The resulting inequality holds if a high-degree witness can be found in each direction. In particular at \(d>n/3\) at least one complete direction must be absent when all vertices satisfy that degree.

## What the matching lower certificates verify

Each upper bound is the exact optimum of the corresponding incidence relaxation. Assign nonnegative masses of total one to the 103 legal profiles and maximize a common lower bound on all eleven mark rows and the chosen soft-disjointness rows. Each stored integral supply attains the same ratio as its displayed dual, after normalization. These supply vectors certify optimality in that linear program. Some omit an actual representative or allow mutually inconsistent pairwise adjacencies. Realization as a graph is a separate restriction. The loss column can consequently exclude equality in a finite graph even when equality holds in the relaxation.

Run `node verify-directions.mjs` beside `direction-witnesses.json` and the original `verified-jin.json`. The verifier reconstructs the graph's neighborhood rows from its twenty undirected edges. It checks the complete profile inventory, both certificates for all eight optima, occupied-row losses, and all 32 subsets up to dihedral symmetry. The accompanying Lean source `FiveDirectionGuard.lean` specializes the original `FiveHardGuard.legal` enumeration to the four- and five-direction inequalities.

## Specifying soft and hard witnesses individually

We also certify the systems in which a chosen representative has the specified exact soft or hard profile. A hard witness supplies disjointness from all four of its marked neighbors. The certificate covers all \(3^5=243\) choices of unused/soft/hard across the five directions, in 39 dihedral orbits. When both types occur in a direction, the hard witness gives a stronger disjointness row for this relaxation. Occupied-profile losses can always be counted for both types.

For the spread triple, if either of the adjacent pair of used directions has a hard witness, the sharp incidence value improves from \(35/103\) to \(18/53\). If only the isolated direction is hard, the value stays \(35/103\). For every other occupied direction pattern the sharp fractional value in the table stays the same for every choice of soft and hard witnesses. Some losses at equality improve. The 39 supplied pairs of integral vectors verify all these statements using 4,017 further profile comparisons.
