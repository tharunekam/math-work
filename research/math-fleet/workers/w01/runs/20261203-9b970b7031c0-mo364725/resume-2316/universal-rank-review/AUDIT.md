# Independent audit of the universal simplicial rank bound

**Verdict.** The frozen proof establishes the claimed triangular submatrix for every family of distinct \(k\)-sets, every family of distinct \((k-1)\)-sets, and any deletion of incidences, for \(k\ge2\). If \(r\) is the maximum matching size of the retained support, this submatrix has at least \(\lceil kr/(2k-1)\rceil\) pivots. Every field realization with precisely that support satisfies the corresponding rank bound. Every integral realization with unit entries on that support has such a minor with determinant \(1\) or \(-1\).

The audited source is *SHARP-SIMPLICIAL-RANK.md*, SHA-256 `650552713e6a06a1c70782b920e2fc4baa9ca606ad3f570d4cc06e0c6c64f946`. This is an ordinary mathematical verification. Two alternative derivations below independently check the balancing and dependence arguments.

## 1. Obtaining approximately balanced facet weights

If \(r=0\), the empty minor settles the statement. Otherwise fix a maximum matching and keep just its endpoints. There are \(r\) facets and \(r\) ridges and a perfect matching. All probabilities, neighbors, and winners below refer to this square. Any chosen submatrix has the same entries in the original support.

For \(z\in\mathbb R^r\), let \(w_j=e^{z_j}\), let \(p_{ij}=w_j/\sum_{h\sim i}w_h\) on each edge, and put \(u_j=\sum_{i\sim j}p_{ij}\). The potential of the source is
\[
\Phi(z)=\sum_i \log\sum_{j\sim i}e^{z_j}-\sum_jz_j.
\]
The matching matches row \(i\) to a distinct facet \(j(i)\), hence each logarithm is at least \(z_{j(i)}\) and \(\Phi\ge0\). Its gradient equals \(u-\mathbf1\). The contribution of row \(i\) to \(v^\top\nabla^2\Phi\,v\) is \(\sum_jp_{ij}v_j^2-(\sum_jp_{ij}v_j)^2\), with zero probability off the support. It lies between zero and \(\|v\|_2^2\). Taylor's inequality therefore gives the source's descent estimate with step \(1/r\). Summing the estimates bounds the sum of squared gradient norms by \(2r\Phi(0)\), so arbitrarily small gradients occur.

An alternative proof needs only first derivatives. For \(\delta>0\), the continuous function \(\Phi(z)+\frac{\delta}{2}\|z\|_2^2\) is coercive and attains its minimum at \(z_\delta\). At that point \(\nabla\Phi(z_\delta)=-\delta z_\delta\). Comparison with zero gives \(\delta\|z_\delta\|_2^2/2\le\Phi(0)\), whence
\[
\max_j |u_j-1|\le\sqrt{2\delta\Phi(0)}.
\]
This handles matched supports that have edges outside every perfect matching. Such supports may require unbounded weight ratios as the desired tolerance tends to zero. Each chosen positive tolerance uses finite positive weights.

## 2. The probability estimate with shared outside vertices

Give each *vertex* an independent exponential clock of rate one. For fixed balanced weights the facet score is \(\prod_{x\in F}T_x/w_F\). Distinct facets differ in at least one vertex. Conditional on the other clocks, equality of the scores singles out one value of a continuous clock. Finitely many comparisons produce no ties almost surely.

Fix \(F\). Every retained incident row can be uniquely written \(R_i=F\setminus\{v_i\}\). The \(v_i\) are distinct vertices of \(F\); there are at most \(k\) of them. Every other adjacent facet in that row is \(R_i\cup\{x\}\) for a vertex outside \(F\). Distinct competitors in one row have distinct \(x\). Cancel the positive common factors in their scores. The score of \(F\) is smallest in that row exactly when
\[
T_{v_i}<L_i=\min_{G\sim R_i,\ G\ne F}(w_F/w_G)T_{G\setminus R_i},
\]
where the singleton subscript denotes its vertex. A row with a sole neighbor is won surely. In all other cases each \(L_i\) is exponential with rate \(\lambda_i=(1-p_i)/p_i\), where \(p_i=p_{iF}\). This follows by multiplying the independent survival probabilities *within that row*.

Different rows can share outside clocks. Conditional on all outside clocks, the thresholds are fixed, and the compared inside clocks remain mutually independent with rate one. Thus the conditional probability of losing every incident row is \(\exp(-\sum_i L_i)\). For an independent derivation of the source's Hölder bound, set \(a_i=1/\lambda_i\), \(A=\sum_i a_i\), and \(U_i=\exp(-\lambda_iL_i)\). Each \(U_i\) is marginally uniform on \((0,1)\), with arbitrary dependence. The pointwise weighted arithmetic–geometric mean inequality gives
\[
\prod_i U_i^{a_i}\le\sum_i\frac{a_i}{A}U_i^A.
\]
Taking expectations yields \(\mathbb P(F\text{ loses every row})\le1/(1+A)\). This is also the exact factor in the source's Hölder argument, since \(A/a_i=A\lambda_i\). The perfect matching supplies at least one incident row to every facet.

Pad the list \(p_i\) with zeros to length \(k\). Convexity of \(x/(1-x)\) on \([0,1)\) gives \(A\ge u_F/(1-u_F/k)\), where \(u_F=\sum_i p_i\). Substitution gives win probability at least \(g(u_F)=ku_F/(k+(k-1)u_F)\). This bound holds in the degree-one case as well, because \(u_F\le k\) implies \(g(u_F)\le1\). The function is increasing.

## 3. Triangular extraction, rounding and sharpness

Every row has exactly one winning facet almost surely. Pick one won row for each winning facet. No two picked rows coincide. Order the chosen columns by increasing score, and order the chosen rows by the same pairing. Any nonzero strictly left of a diagonal pivot would be an earlier, lower-scoring neighbor of that pivot row. This contradicts its choice. The submatrix is upper triangular and its diagonal has full support. Its determinant is the product of its diagonal entries.

Let \(t\) be the maximum size of any triangular minor in this fixed, finite matched square. Each choice of weights gives \(t\ge\mathbb E[\#\text{ winning facets}]\ge r\,g(1-\varepsilon)\). The same integer \(t\) bounds every choice. Letting \(\varepsilon\downarrow0\) gives \(t\ge\lceil kr/(2k-1)\rceil\), including when \(kr/(2k-1)\) is an integer.

On \(2k-1\) vertices take every facet and ridge of the prescribed sizes and all incidences. The graph is \(k\)-regular with equal parts. For each set of facets \(S\), counting its incident edges gives \(k|S|\le k|N(S)|\), hence Hall's theorem gives a perfect matching. Fix a vertex \(a\). The oriented columns containing \(a\) have a diagonal unit submatrix on the rows obtained by deleting \(a\). Every other facet \(F\) satisfies the boundary-of-boundary relation for \(F\cup\{a\}\), which writes its boundary as a linear combination of those apex columns with unit coefficients. Thus over every field the rank is exactly \(\binom{2k-2}{k-1}\), while the matching size is \(\binom{2k-1}{k}\). Their ratio is \(k/(2k-1)\). The rank upper bound on the attainable triangular size proves sharpness of that combinatorial statement too.

## 4. Consequence for the proposed joins

For a finite complex of positive dimension \(d=k-1\) with \(f>0\) top facets and \(H_d(K;\mathbb Q)=0\), the top boundary has independent rational columns. A full-column nonsingular rational minor has a nonzero determinant term, giving a support matching of size \(f\). In every characteristic, \(\beta_d/f=1-\operatorname{rank}(\partial_d)/f\le(k-1)/(2k-1)<1/2\). Two factors subject to these hypotheses have normalized top Betti sum strictly less than one. The sufficient obstruction in *SIMPLICIAL-TRANSFER.md* requires a sum strictly greater than one and is therefore impossible in all dimensions. The existence of integral full-size unit minors and the same-vertex integral extension problem remain open.

## 5. Independent finite check

`check_supports.py` computes matching size by augmenting paths. A separate subset dynamic program computes the actual maximum triangular order. When appending a column to an ordering, it contributes one pivot exactly when it has a row untouched by the earlier columns. Conversely, the columns of any triangular submatrix can be put first in an order witnessing all its pivots. The dynamic program thus optimizes over all triangular choices, including ones that need not arise from exponential scores.

The program checked every one of the 4,096 edge deletion patterns on four vertices for \(k=2\) and every one for \(k=3\). These two incidence graphs are transposes under complementation. On the sharp full supports it computed matching and triangular sizes \((3,2)\) for \(k=2\) and \((10,6)\) for \(k=3\). The complete counts are in `support-check.json`. The universal conclusion follows from the proof above.
