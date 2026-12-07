# A strict one-third restriction on the neighborhoods of eleven Grötzsch marks

In any finite triangle-free graph with minimum degree \(\delta>n/3\), fix any eleven actual vertices carrying the specified Grötzsch edges. Among the ten exceptional neighborhood types of these marks, every occupied type belongs to one of three consecutive directions. The five directions have the cyclic order of the original pentagon. In particular a spread triple cannot occur. Already at \(\delta=n/3\) four occupied directions are impossible. These statements also hold for finite weighted graphs with total \(n\), using positive-weight representatives where an equality is excluded by a positive profile deficit.

The two masks in direction \(i\) are the soft three-neighbor profile \(S_i\) and its unique legal strict extension \(H_i\). Their decimal encodings are \(S=(385,770,548,104,208)\) and \(H=(417,834,676,360,720)\). We use a direction if at least one of its two profiles occurs. Rotation and reflection of the labels preserve the twenty original marked edges.

| Directions known to occur | Bound on \(\delta/n\) | Binary questions in the entire tree | Terminal integer certificates |
|---|---:|---:|---:|
| Opposite pair, 0 and 2 | \(19/56\) | 8 | 9 |
| Consecutive triple, 0, 1, 2 | \(20/59\) | 8 | 9 |
| Spread triple, 0, 1, 3 | \(1/3\) | 9 | 10 |
| Four, 0, 1, 2, 3 | \(1/3\), equality excluded | 9 | 10 |

At equality in the opposite-pair and consecutive-triple bounds, each displayed soft profile has zero mass. All those directions must then have hard witnesses. The two other thresholds are genuine upper estimates from these trees. The certificate makes no general attainment assertion.

## The binary question uses actual edges

For each used \(i\), fix one actual witness \(w_i\) whose marked profile is \(S_i\) or \(H_i\). Every neighbor of \(w_i\) has profile disjoint from \(S_i\). The decision at each internal node of a proof tree is whether \(w_i\) has any actual neighbor of one specified legal profile \(a\). Throughout a branch, let \(E_i\) be the set of profiles for which the answer has been no. Write
\[
U_i=\{r:r\cap S_i=\varnothing,\ r\notin E_i\}.
\]
An answer of no removes precisely the possibility of a neighbor of that profile. Consequently the degree of \(w_i\) is at most the full mass of \(U_i\).

An answer of yes supplies an actual vertex \(y\) of profile \(a\), adjacent to \(w_i\). Triangle-freeness makes the two open neighborhoods disjoint. The first is supported on \(U_i\); the second is supported on the profiles disjoint from \(a\). If both endpoints have degree at least \(d\), this gives the linear restriction
\[
2d\le \sum_{r\in U_i\,\cup\,\{r:r\cap a=\varnothing\}} n_r .
\]
All exclusions accumulated later on the same branch still apply to \(w_i\), so they also narrow each earlier union. The argument works when the chosen witnesses share some neighbors or are themselves adjacent. Each yes constraint is an independent true lower bound on its own union.

At a leaf include the eleven ordinary mark-incidence rows, one availability row per used direction and one union row per yes answer. Use double coefficients on each ordinary/availability row, and the characteristic function of the union on each yes row. All rows then give lower bound \(2d\). The supplied nonnegative integer multipliers sum to \(L>0\). For every legal profile \(r\) compute the resulting integer score \(s(r)\). If \(B=\max s(r)\), summing the actual vertex contributions proves
\[
2L d+\sum_r (B-s(r))n_r\le Bn.
\]
In particular \(d/n\le B/(2L)\). The verifier checks each original profile at each leaf. For the four-direction tree, every leaf has either \(B/(2L)<1/3\) or a compulsory positive-mass direction with positive losses on both its soft and hard profiles. This yields the closed four-direction exclusion. For a spread triple every leaf has upper bound \(1/3\). Every subset of five cyclic directions with neither four occupied nor a spread triple is contained in a consecutive triple.

The global minimum degree suffices. More locally, it is enough to know the lower bound at the eleven marks, chosen witnesses and the particular neighbors used as positive answers along the actual branch. High degree only at the eleven marks and one representative per occupied hard type does not supply the endpoint degree used in the union inequality. The separate `Closed-twenty.md` establishes its stated localized result by its own six certificates.

Run `node verify-neighbor-branches.mjs`. The checker opens the original `verified-jin.json`, reconstructs all 103 permitted profiles, and reads the trees, actual yes/no questions and individual row multipliers from `neighbor-branch-trees.json`. It verifies all \(103(9+9+10+10)=3914\) leaf-profile inequalities. `neighbor-branch-verdict.json` records the exact upper fraction and compulsory losses from both possible witness profiles at every leaf.
