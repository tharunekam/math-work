# Parity restrictions on a possible 683-edge eight-cube

A square-free 683-edge subgraph of \(Q_8\) must be inclusion-maximal, by the published upper bound of 683. On each parity side let \(p_d\) count vertices of degree \(d\). Of the 306,936 unordered pairs of profiles allowed by the two budgets in equation (5.1) of Zhou, Ma, Yang, Ren, Yang and Li, the tests below leave **90,649**. Only **638** of the original 783 individual profiles occur in those pairs. In particular each side has at most one leaf and at most four degree-seven vertices. The symmetric pair with 85 degree-five vertices and 43 degree-six vertices on each side passes all the tests. Full feasibility of the flag program and existence of a 683-edge graph remain open here. [Paper, §5 and appendix B](https://arxiv.org/html/2611.27284v2). [Pinned reference files](https://github.com/zhelizhou/hypercube-c4/tree/3d61e7ede69ebe898c89f1f8893a9afb861beae0/q8).

| Conditions applied cumulatively | Unordered pairs remaining |
| --- | ---: |
| The two published parity budgets at 683 | 306,936 |
| The published separation price evaluated at the actual pair | 188,747 |
| Opposite-parity leaf injection | 154,315 |
| Endpoint-degree transport of the rooted-edge price | 107,428 |
| Degree-by-degree neighbor capacities on each parity separately | 90,649 |

## Extending the published price to a new profile

The published row combination, four-face price bound, rounding error and root-edge orbit domain are valid for any inclusion-maximal eight-cube. The published maximum on the parity coefficients uses its list for 684 through 688 edges. To use its underlying row combination at 683, evaluate the coefficient \(\alpha(p)\) on the actual parity vector.

Every profile-dependent term is affine-linear in the counts \(p_d\). These terms consist of normalization, hypergeometric local-degree frequencies, retained and missing endpoint-degree frequencies, and the profile sides of the conditional-vertex correction, leaf inequality and neighbor capacities. Since \(\sum p_d=128\) and \(p_0=0\), they combine to a linear form on \(p_1,\ldots,p_8\). The replay recovers its eight coefficients over the common denominator \(D=551690954352885760000000000\) from eight linearly independent published examples and checks all 645 reference prices exactly. Let \(P(p)=D\alpha(p)\) denote its integer numerator. [Row formulas](https://github.com/zhelizhou/hypercube-c4/blob/3d61e7ede69ebe898c89f1f8893a9afb861beae0/q8/proof/certificate-rows.md). [Exact reconstruction](https://github.com/zhelizhou/hypercube-c4/blob/3d61e7ede69ebe898c89f1f8893a9afb861beae0/q8/tools/finite8_root_checks/reconstruct_exact_dual.py).

Let \(M_4,\epsilon_4,B_{\max},\Delta\) be the exact quantities from Table 7. Writing \(q\) for the other side, the original separation argument gives
\[
 \frac{P(p)+P(q)}{2D}\ \ge\
 \Delta-M_4-\epsilon_4-B_{\max}
 =\frac{111829944162344563}{601295421440000000000}.
\]
The test uses exact integer comparisons. Each leaf has a distinct degree-eight neighbor on the other side, so additionally \(p_1\le q_8\) and \(q_1\le p_8\). [Leaf argument in appendix B.2](https://arxiv.org/html/2611.27284v2).

## Pricing the 1,024 actual ambient edges

For retention bit \(r\) and endpoint degrees \(d,e\), let \(W_r(d,e)\) be the maximum integer numerator of the published price among its root-edge orbits with these attributes. An unsupported pair cannot occur. The replay obtains all 57 supported unordered classes directly from the 1,751 orbit prices, including endpoint reversal. On the even side there are exactly \(m_r(d)p_d\) incident edges with degree-\(d\) endpoint and retention bit \(r\), where \(m_1(d)=d\) and \(m_0(d)=8-d\). The analogous counts hold on the odd side.

For the retained edges at each degree-\(d\) vertex, the sum of the degrees of its retained neighbors is at most \(c_d=8d-\binom d2\). Indeed, each pair of present root edges forces a distinct missing incidence among their neighbors. This applies separately to either parity. In each stored certificate the integer potentials \(a,b,\ell,t\) and the common positive scale \(U\) obey
\[
 U(a_d+b_e+\ell_d e+t_e d)\ge W_r(d,e)
\]
on every supported ordered pair of endpoint degrees. The arrays \(\ell,t\) are nonnegative and zero for missing edges. Consequently the sum of root-price numerators on all bit-\(r\) edges is at most
\[
 U\sum_{d=1}^8 \left[
 p_d(m_r(d)a_d+c_d\ell_d)+q_d(m_r(d)b_d+c_dt_d)\right].
\]
Exchanging the two parity vectors gives another upper bound. Retain the least bound from all verified arrays for each \(r\). If \(Z\) is the sum of the two resulting bounds, every candidate satisfies
\[
 1024(P(p)+P(q))+2Z\ \ge\ 2048D(\Delta-M_4-\epsilon_4).
\]
Thus the numerical search that proposed the arrays is unnecessary for verifying any exclusion. In every retained pair the per-parity maxima for degrees one through eight are respectively \(1,3,6,17,92,60,4,3\).

## Local six- and seven-face restrictions

The known 132-edge six-cube census gives just three one-sided degree histograms in order of degrees zero through six, namely \((0,0,0,i,28-2i,4+i,0)\) for \(i=0,1,2\). We tested the convex relaxation in which a six-face has between zero and 132 edges, satisfies the star and full-vertex capacities and all five cases in Table 5 of the paper, and at 132 has one of these three census histograms. For every one of the 783 candidate parity profiles, the expected *entire* local degree histogram admits an exact rational decomposition into such profiles. The certificate uses 19 local histograms across all cases. In detail, the desired sum in degree \(j\) is
\[
 \sum_{d=0}^8p_d\binom dj\binom{8-d}{6-j}.
\]
Every supplied decomposition has nonnegative rational weights totaling 112 and exactly these seven coordinate sums. This result concerns a single parity and local numeric counts. Simultaneous realization on both parities, integrality of the face multiplicities and realization inside a single graph are additional conditions. The low-edge local histograms used in this relaxation are only required to obey the listed bounds.

The 22-vacancy bound for a 304-edge seven-face is conditional. The global edge count does not force such a face by averaging alone. For example, axis counts \(85,85,85,85,85,86,86,86\) sum to 683. The corresponding opposite facet totals are 598 or 597, allowing both facets to have at most 299 edges. This gives an integer edge-count example for those particular equations.

From the research directory run `python q8_parity683.py /path/to/hypercube-c4` against the pinned reference checkout. The standard-library checker verifies the exact source coefficients, all integer potential inequalities, all rational six-face decompositions and the profile counts. Running without the optional checkout uses the compact saved price tables. The file `q8_parity683.txt` records the source-checked run.
