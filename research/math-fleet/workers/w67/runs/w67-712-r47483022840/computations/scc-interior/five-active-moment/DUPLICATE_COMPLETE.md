# All five-active duplicated-neighbourhood covers are excluded at coefficient eight

For the orientation \(a\to b\to c\to d\to a,\ a\to e\to c\), all 113 complete active face families are excluded under the support-minimal stationary hypotheses. The six subset certificates in Git tree \(\texttt{5b6e5f63bc872d13102d80e528a707fba5241510}\) handle 103 families. The 88 additional signed boxes here cover all 120 active-weight orders of each of the remaining ten masks. They use 3,361 selected rows and 221,826 independently reconstructed integer coefficients. The minimum strict integer box gap is 80,575,800.

Together with the receiving-both certificate in tree \(\texttt{814e12ac90a9d406702b973d33cee452c85fe5c3}\) and the earlier two-by-two active exclusion, these results imply that every stationary support-minimal counterexample has at least six strictly active vertices.

## Ordered active prices

Use the support-minimal stationary hypotheses, ten coordinates, orientation, inclusion-minimal missing-face cover and seven active face bits of DUPLICATE_SUBSETS.md. Here the complete active family is fixed. Its complement in the seven eligible active faces specifies which active triples are ordinary.

Write \(x,y\) for the full masses of the \(a,c\) and \(b,d,e\) sides. Both exceed one. Let
\[
q=1-\alpha-\gamma,\qquad s=2-\beta-\delta-\varepsilon-C.
\]
Active domination means every vertex receives from a strictly active vertex. Thus \(x\le1+s,\ y\le1+q\). Both \(q,s\) are positive, and \((x-1)(y-1)\ge1-Z>1/2\).

## Inactive classes and overlap

Partition the inactive vertices on each side by the nonempty set \(T\) of active in-neighbours. Write \(w_T\) for the mass of a class. For the first side the active sources are \(b,d,e\), with respective outgoing inactive masses
\[
u=(1-\beta-C,\ 1-\delta-A,\ 1-\varepsilon-C).
\]
For the second they are \(a,c\), with outgoing inactive masses \(u'=(1-\alpha-B-E,\ 1-\gamma-D)\). For each source \(j\), its marginal equals \(\sum_{T\ni j}w_T\).
The two overlap surpluses are
\[
\sigma_A=\sum_T(|T|-1)w_T=1+s-x,\qquad
\sigma_B=\sum_T(|T|-1)w_T=1+q-y.
\]
Each identity follows by subtracting the union mass from the sum of source marginals. Consequently
\[
\sigma_A\le s-\frac1{2q},\qquad
\sigma_B\le q-\frac1{2s}.
\]
For \(z,t>0\) the nonnegative square \((z-t)^2\) gives \(1/(2z)\ge 1/t-z/(2t^2)\). Substitution provides affine upper bounds for each overlap surplus at any positive rational \(t\).

## The charge paid by exact mixed-square covers

Choose a subset \(S\) of the five active vertices. The exterior stationary budget is
\[
H_S=\sum_{i\in S}(6I_i-3r_i^2-8m_i),
\]
where \(m_i\) is the marginal of the complete active missing family. Stationarity gives \(H_S=8\sum_{i\in S}(M_i-m_i)\). A missing face with active vertices \(i,j\) and inactive vertex \(v\) contributes
\[
8p_v(\mathbf1_{i\in S}p_j+\mathbf1_{j\in S}p_i).
\]
Faces through distinct inactive witnesses are distinct.

For an inactive class \(T\), direct every witness edge according to its active in-neighbour set. Enumerate every alternating square through the witness and three active vertices. Whenever its active triple is ordinary, the missing-face cover must select at least one of the three active pairs in the remaining witness-containing faces. A set of pairs hitting every such square is a feasible assignment. Extra pair selections have nonnegative cost.

Fix an ordered prefix of the five active weights \(p_{i_1}\le\cdots\le p_{i_h}\), with all remaining weights at least \(p_{i_h}\). Put \(p_{i_0}=0\) and \(\Delta_r=p_{i_r}-p_{i_{r-1}}\). For rank \(r\), let \(L_r\) consist of the active vertices outside the first \(r-1\) positions. For an assignment \(F\), put
\[
c_r(F)=\sum_{\{i,j\}\in F}
(\mathbf1_{i\in S}\mathbf1_{j\in L_r}+
 \mathbf1_{j\in S}\mathbf1_{i\in L_r}).
\]
Define \(k_T(r)\) as the minimum of this integer over all feasible assignments for class \(T\). Every chosen assignment has charge per unit witness mass at least \(8\sum_r\Delta_r k_T(r)\). This follows by expanding the weight on each pair endpoint as the sum of its eligible increments and a nonnegative remainder. Taking the minimum separately at each rank gives a valid lower bound for every simultaneous assignment.

For one side and rank, let \(k_j=k_{\{j\}}(r)\) and
\[
d=\max\left(0,\ \max_{|T|\ge2}
 \frac{\sum_{j\in T}k_j-k_T(r)}{|T|-1}\right).
\]
Then
\[
\sum_Tw_T k_T(r)\ge\sum_j u_j k_j-d\sigma.
\]
This is the sum over classes of the inequality defining \(d\). Since \(d\ge0\), replacing \(\sigma\) on the right by any of its affine upper bounds preserves the inequality, including when the resulting lower bound is negative. The two sides can be added because each charged face contains exactly one inactive vertex. Multiplication by \(\Delta_r\ge0\), summation in \(r\), and comparison with \(H_S\) give quadratic necessary inequalities in the original ten coordinates. The verifier enumerates all subsets of the eligible pairs and checks each square by following an actual directed four-cycle.

## Additional twin rows

Let \(U\) be the inactive first-side mass with \(b\to v\to e\), and let \(V\) be the mass with \(e\to v\to b\). Write \(\Delta=1-2Z\). The same-part merger bounds give \(\Delta\le3B^2V,\ \Delta\le3E^2U\). Thus \(\Delta\le3BE\), since \(U,V\le1\). Furthermore
\[
\Delta\le3\frac{B^2E^2}{B^2+E^2}(U+V)
\le \frac38(B+E)^2(U+V).
\]
The second bound follows from \(B^2+E^2\ge 2BE\) and \((B+E)^2\ge4BE\). We have \(U+V\le2,\ B+E\le1\), and \(U+V\le2-\beta-\varepsilon-2C\). Dropping one of these nonnegative factors gives the two quadratic joint twin restrictions.

All other geometric, predecessor, tangent and deletion rows are proved in DUPLICATE_SUBSETS.md and RECEIVING_BOTH_COMPLETE.md. Each order cone permits multiplication of its linear nonnegative inequalities by any coordinate or its complement. The ten coordinates and all 55 quadratic monomials belong to the unit interval.

## Replaying the signed boxes

The exact proof combines nonnegative semantically reconstructed polynomial inequalities using the positive integers in the JSON certificate. Each signed linear combination of monomials has a lower bound equal to the sum of its negative coefficients. Every saved combination has a strictly positive gap above its right hand side. The replay enumerates all \(5!=120\) orders for each complete active family. Ties allow any compatible order. The twin swap exchanges \(b,e\) in both the face family and vertex order.

Run \(\texttt{node verify_duplicate_ordered.mjs}\) beside the certificate data. The result gives all covered and remaining masks, order counts, integer gaps and selected row counts. The mathematical result is conditional on the stationary support-minimal reduction, and the exact JavaScript verification is independent of a Lean kernel check.
