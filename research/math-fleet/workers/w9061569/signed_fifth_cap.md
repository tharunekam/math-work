# Signed-distance fifth moment: local support cap and same-sign quadratic exclusion

## Result and scope

At either nearest-square order N=d²+floor(d/2)+eta (eta=0 or 1), let G be an actual simple C4-free graph of minimum degree d tending to infinity. Suppose the nonprincipal spectrum, with multiplicities, is covered except for r=o(sqrt(d)) eigenvalues by two disjoint monic irreducible integral quadratic root pairs (common multiplicity within each pair). Then no such sequence exists. This closes the remaining same-sign branch in same_sign_quadratic_scale.md (790c2f006751362865b223a752a01b01c05d14a8); the two mixed-sign case was handled at 9ba65104f02e2108da430dd560394d02d0a643ee. In particular, an irregular six-distinct-eigenvalue witness with a quadratic principal factor and two irreducible quadratic nonprincipal factors is impossible at both bands for sufficiently large d. This does not cover the other remaining factor patterns or unrestricted witnesses.

More generally, for any such near-band graph sequence with tr(A³)=o(Nd), write M(z)=z²+z-(d-1). Then
  |sum_nonprincipal z M(z)²| <= (1/(2 sqrt(2))+o(1)) d^(7/2).
This is a graph-level signed spectral moment restriction, independent of the number of eigenvalues or polynomial factorization.

## 1. Exact local support count

As in submacro_quadratic_pairs.md, all degrees are d+u_v, with u_v in {0,1}, for sufficiently large d; this follows directly from deg(v)*(d-1)<=N-1. Put h_v=sum_{w~v}u_w and q_v=sum_{w~v}(A²)_{vw}, the incident triangle-edge count (a triangle edge belongs to just one triangle). The zero-common-neighbor leave has degree
 ell_v=N-1-(d+u_v)*(d-1)-h_v.
Set s=N-1-d² and F=J+(d-1)I-A²-A = J-M(A). Off the diagonal F has entry +1 at a missing nonedge with no common neighbor, -1 at an original triangle edge, and zero otherwise. Its diagonal is -u_v. The number of original edges with no common neighbor is deg(v)-q_v, so the positive support size in row v is
 p_v=ell_v-deg(v)+q_v=s-d*u_v-h_v+q_v.
Thus the complete support S_v={i:F_iv !=0} has size
 t_v=p_v+q_v+u_v=s-d*u_v-h_v+2*q_v+u_v <=s+2*q_v+u_v.
This exact identity includes the irregular diagonal and does not assume regularity or triangle-freeness.

## 2. Bound the signed fifth moment by actual induced edges

Let b_v be the number of ordered edges of G[S_v]. Since |F_iv|<=1,
 |tr(AF²)| <= sum_v |F_col(v)^T A F_col(v)| <= sum_v b_v.
By uniqueness of common neighbors inside G[S_v], if a_i are the induced degrees, sum_i a_i(a_i-1)<=t_v(t_v-1). Cauchy gives
 b_v² <= t_v*(t_v²-t_v+b_v) <= t_v*(t_v²+b_v).
For t_v=0, b_v=0. Otherwise solving the first quadratic gives
 b_v <= t_v*(1+sqrt(4t_v-3))/2 <= t_v^(3/2)+t_v/2.

Assume tr(A³)=sum_v q_v=o(Nd). Since s=d/2+O(1), u_v<=1, q_v<=d+1, all t_v=O(d). On [0,3d] the function t^(3/2) has derivative bounded by (3/2)sqrt(3d), so
 sum_v t_v^(3/2) <= N(s+1)^(3/2)+3 sqrt(3d)*sum_v q_v
 = (1/(2sqrt(2))+o(1))Nd^(3/2).
Also sum_v t_v=O(Nd). Since N/d²->1, this proves
 |tr(AF²)| <= (1/(2sqrt(2))+o(1))d^(7/2).    (1)

There is a simpler rational constant proof used by the auxiliary Lean inequalities. For d>=50, q_v<=d/25 gives t_v<=3d/5. Then b_v²<=t_v*(t_v²+b_v) implies b_v<=t_v*(4sqrt(d)/5+1)<=12d^(3/2)/25+3d/5 (since t_v<=(4sqrt(d)/5)^2). The exceptional q_v>d/25 rows are o(N) by the triangle sum and have t_v<=3d, b_v<=6d^(3/2)+3d. This gives limsup |tr(AF²)|/d^(7/2)<=12/25<1/2, already sufficient.

## 3. Nonregular principal centering

The graph is connected for large d: every component has at least 1+d(d-1) vertices, and N<2(1+d(d-1)). Its principal eigenvalue lambda is simple, d<=lambda<=d+1, and every other eigenvalue z is O(sqrt(d)) by A²=J+diag(deg-1)-L, the O(d) leave row bound, and the minmax principle for A² on the zero-sum subspace.

Let e=1/sqrt(N)*1, and w_i=|<e,v_i>|² in an orthonormal eigenbasis, with i=0 principal. Then sum_i w_i=1, and
 sum_i w_i(z_i-d)² = ||(A-dI)e||²=mean(u_v) <=1.
For i!=0, |z_i-d|>=d/2 when d is large, so 1-w_0<=4/d². There is no regularity assumption here.

Using J=N e e^T and cyclic invariance of the trace gives the exact expression
 tr(AF²)=sum_i z_i M(z_i)² -2N sum_i w_i z_i M(z_i)+N² sum_i w_i z_i.
The principal summand is
 lambda*(M(lambda)-N)²+(1-w_0)*lambda*(2N M(lambda)-N²).
Here M(lambda)-N=O(d) and M(lambda)=O(d²), so both terms are O(d³). The nonprincipal centering terms are bounded in absolute value by
 (1-w_0) max_{i!=0} |z_i|*(2N|M(z_i)|+N²)=O(d^(5/2)).
Consequently
 tr(AF²)=sum_{i!=0} z_i M(z_i)²+O(d³).      (2)
Combining (1) and (2) proves the asserted general signed spectral moment cap. This centering is essential for irregular graphs: replacing J by the Perron projector without an error bound would not establish the inequality.

## 4. Contradict the surviving same-sign quadratic scale

Use the previously proved necessary conditions in same_sign_quadratic_scale.md for any hypothetical sequence with a same-sign quadratic. The bulk pair is the mixed-sign pair of roots of X²+X-(d+B), of trace -1 and multiplicity m~N/2. The second pair p,q is positive, p,q~sqrt(d), of multiplicity k~d^(3/2)/4. The mean degree surplus alpha=O(d^(-1/4)), the triangle walk count tr(A³)=O(d^(11/4))=o(Nd), and B=O(d^(1/4)). The latter proof also gives the pair residual energy
 k*((p²-d)²+(q²-d)²)=(1/2+o(1))d³.
For completeness this energy follows by subtracting the principal term from the exact tr(A²-dI)², giving total nonprincipal energy (3/2-2alpha)d³+O(d²), subtracting the bulk pair energy m*(2d+1+4B+2B²)=(1+o(1))d³, and bounding the r exceptional energies by O(rd²)=o(d³).

At either bulk root z, M(z)=B+1. Thus the bulk contribution to the signed spectral fifth moment is exactly -m*(B+1)²=O(d^(5/2)), negligible on scale d^(7/2). For the positive pair, M(z)=(z²-d)+(z+1). The total squared shift k*((p+1)²+(q+1)²)=O(d^(5/2))=o(d³); the cross term is o(d³) by Cauchy. Therefore
 k*(M(p)²+M(q)²)=(1/2+o(1))d³,
 and, since p,q=(1+o(1))*sqrt(d),
 k*(p M(p)²+q M(q)²)=(1/2+o(1))d^(7/2).
The omitted r=o(sqrt(d)) roots are O(sqrt(d)) and M(z)=O(d), hence contribute O(r*d^(5/2))=o(d³). In total,
 sum_nonprincipal z M(z)²=(1/2+o(1))d^(7/2).
This contradicts the cap 1/(2sqrt(2))<1/2 (or the rational cap 12/25<1/2).

Thus the scale regime isolated in the previous checkpoint cannot occur. Together with the already established mixed-sign exclusion this rules out the full two-irreducible-quadratic family. No unrestricted Ramsey nonexistence, explicit universal threshold, or end-to-end Lean graph proof is claimed.

## 5. Verification and attribution

Independent exact integer audit in the local runtime: 227 C4-free graph control executions, 65 with consecutive degrees and positive minimum, 949 support rows, 65 trace expansions, 138 good-support cap checks, 487 uniform support cap checks, 48 strict improvements over the closed-leave support sum, 1395 scalar controls, 2 symbolic identities, and one genuine same-sign quadratic factor control. Two output executions byte-identical. SHA256 audit source 5fbc017fcb5ebd9ccaf9d59adc7707261f1ea179b30a902acf2f94cc82758c7e and JSON eda300adef16e8bc0b7128799de17dd5662ff9abb8400a1eb441cb5ddd0fe7ef. The graph controls overlap earlier collections and do not realize the full large near-band hypotheses. No claim of comprehensive novelty. Existing G16 and W103 results are not replayed as discoveries. Six scalar companion declarations in regular/SignedFifthCap.lean are submitted to the pinned checker; record success only on actual receipt.

## 6. Exact separation of the signs; strengthened cap for all triangle densities

The zero strict-row-gap count in the preceding audit has a structural explanation. Define P_v={i:F_iv=1} and T_v={i:F_iv=-1}. The former consists of nonneighbors of v having no common neighbor with v; the latter consists of the q_v triangle-neighbors and, if u_v=1, v itself. There is no original edge between P_v and T_v: an edge to v violates nonadjacency and an edge to a neighbor of v creates a common neighbor. Since the neighborhood of v induces a matching, its q_v triangle-neighbors have exactly q_v ordered edges inside their induced graph. Including v adds exactly 2u_v q_v ordered edges.

Consequently the exact signed decomposition is
  tr(AF²)=sum_v [b(P_v)+(1+2u_v)q_v] >=0,        (3)
where b(P_v) counts ordered original edges inside P_v. This is stronger than the absolute-value support estimate in Section 2 and applies to arbitrary triangle density. In particular the audit's equality on every signed support row is necessary, not an accident of small controls. We have p_v=|P_v|=s-d*u_v-h_v+q_v and
  sum_v p_v = N s -(2d+1)N alpha + tr(A³).
This follows from sum_v h_v=(d+1)sum_v u_v.

Write rho=tr(A³)/(Nd), alpha=mean(u), both bounded. Because p_v<=s+q_v, q_v<=d+1, convexity of t^(3/2) bounds p_v^(3/2) by the chord on s to s+d+1, evaluated at s+q_v. Alternatively p_v^(3/2)<=(s+d+1)^(1/2)*p_v. The matching term in (3) and the linear terms in the induced edge cap are O(d³). Combining these two upper bounds and the nonregular centering identity (2) proves the following general inequalities at both nearest bands:
  -o(1) <= d^(-7/2) sum_nonprincipal z M(z)²
    <= min{ (1/2)^(3/2)+[(3/2)^(3/2)-(1/2)^(3/2)]rho,
            sqrt(3/2)*(1/2-2alpha+rho) } + o(1).
The errors tend to zero uniformly for these actual graphs. No spectral-family assumption occurs in (3) or this bound. The first upper bound recovers the triangle-poor cap; the second also retains the positive-support depletion from high vertices. These are necessary constraints, not universal nonexistence.

A separate exact audit executed twice with byte-identical output on the same 65 consecutive-degree graph controls checked all 949 rows, including 300 nonempty negative supports, 279 nonzero negative diagonals, 73 rows with both signs, 576 nonempty positive-support edge sets, and 55 strictly positive global traces. The source and output hashes are respectively 2cf54c94e4bc22bda8eee705a7445adddac80d7f6538f18f302079a91f1847b8 and 0fb037c641f52e3b40493881dc5c832f162b9ca4e8d4a53c29116d3794484331. These are repeated marked controls, not additional independent graphs. The exact graph decomposition is mathematical, not yet kernel-formalized.
