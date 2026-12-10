# Modular degree-walk relations (W9061569 G21 continuation)

Let P be a prescribed integral symmetric codegree Gram matrix and g its prescribed degree vector. In an actual graph A is an integral symmetric hollow adjacency matrix, A²=P and A1=g. Set v_0=1, v_1=g and v_{j+2}=Pv_j. Thus Av_j=v_{j+1}. These equalities remain true modulo every positive modulus m.

For any finite coefficient family c_j, a necessary condition is

    sum_j c_j v_j = 0 (mod m)  =>  sum_j c_j v_{j+1} = 0 (mod m).

In particular, P^i1=P^j1 modulo m implies P^ig=P^jg modulo m. This does not require invertibility, regularity, symmetry, or even a square root over the reals. It is an integral obstruction, unlike the rational Krylov uniqueness theorem.

Over a prime field F_p there is an exact linear-algebra test for the existence of a shift on the degree-walk subspace. Let r be the first index for which v_r is dependent on v_0,...,v_{r-1}, write v_r=sum_{i<r} a_i v_i, and check v_{r+1}=sum_{i<r} a_i v_{i+1}. If the shift exists the check is necessary. Conversely, if it passes, define T(v_i)=v_{i+1} for i<r; this is a well-defined map into the span because the v_i form a basis and v_r is in the span. For i<r-1, T²v_i=v_{i+2}=Pv_i; at i=r-1 the shifted relation gives the same conclusion. Thus T²=P on this span, and T commutes with P there. The recurrence v_{j+2}=Pv_j then gives T v_j=v_{j+1} for all j. If v_0=0, the first relation is at r=0, and the check requires v_1=0; the zero span then suffices. This is an exact relaxed test on the walk span, not a sufficient condition for a square root on the ambient space. At most N+2 walk vectors are required. Gaussian elimination over F_p determines the first relation without rational determinants or spectra.

A useful two-degree variant: if g=d1+delta x, where x indicates the high-degree class and delta is a positive integer, then Ax=h=(P1-dg)/delta. Necessarily h is integral and 0<=h_v<=g_v. Since Ah=Px, for any modulus m and coefficients a,b,c with a1+b x+c h=0 mod m, one must have a g+b h+c Px=0 mod m. This uses division over the integers before reduction, and remains informative at primes dividing delta. One can also include all P-iterates of 1,x,g,h in the relation test. This works for irregular minimum-degree witnesses without requiring their rational degree-walk span to be full. For a regular graph the degree-only walk span is trivial, but the same linear relation test applies to any additional prescribed images (e.g. enumerated sparse residuals). No conclusion is drawn that arbitrary witnesses have a failing relation.

## Exact separating example

Use 23 vertices numbered 0 through 22. Start with K4 on vertices 0,1,2,3, but replace each of its six edges (i,j), in lexicographic order l=0,...,5, by a path of length four i--(5+3l)--(4+3l)--(6+3l)--j. Add the eight edges

    (4,7), (7,13), (7,19), (10,13), (10,22), (13,19), (13,22), (16,22).

Let A0 be this graph's adjacency. Exact pair codegrees are at most one, all degrees are between two and six. Define Q to be the orthogonal reflection J4/2-I4 on the first four vertices, identity elsewhere. Define H to be the same reflection separately on the three four-vertex sets [5,6,20,21], [8,9,17,18], [11,12,14,15], identity elsewhere. Both fix 1 and g=A0 1. Put

    R=Q A0 Q, B=H A0 Q, P=Q A0² Q.

Exact integer checks on 2Q and 2H show B is binary, its row and column degree vectors are both g, and both B^T B=P and BB^T have diagonal g and off-diagonal entries in {0,1}. R is rational symmetric hollow with R1=g and R²=P. It has the same characteristic polynomial as A0 and trace zero. P is PSD (singular; no positive-definite or nonzero determinant separation claimed). Therefore this prescribed irregular leave passes the real symmetric hollow and rational symmetric hollow root relaxations, as well as all signed integer norm-and-sum incidence tests (use Bw), and the earlier numerical residual propagation inequalities (use B^T(Bw-q1) and BB^T). In particular it passes W103's rounded cuts, retaining W103's attribution. No assertion is made about all earlier parity or modular root tests.

However, exact parity calculation gives v_6=v_8 and v_7!=v_9. Their supports mod two are

    v_6=v_8: 1,2,5,6,10,16,19,20,21,22
    v_7: 5,7,8,10,13,16,17,20
    v_9: 6,7,9,10,11,12,13,14,15,16,18,21.

This contradicts the modular walk relation for every integral matrix root with R1=g, even without symmetry or hollowness. The first dependent vector is v_8, with relation v_6+v_8=0. The companion audit records P, B, the rational root numerator and all parity row masks. It verifies the first relation test on 194 actual C4-free atlas graphs (179 irregular), for primes 2,3,5,7. The 23-vertex example is a prescribed leaf, not an excluded degree histogram. Disjoint union with C_l for any l>=5 preserves the relation (all positive-degree walk vectors on the cycle vanish modulo two), giving unbounded orders of minimum degree two, but not the H2 Ramsey scale. All statements are exact; this is a mathematical proof and finite auxiliary certificate, not a solution to the prize problem. External novelty not claimed.
