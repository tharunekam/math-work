# A three-mark part has mass greater than three

Consider a finite positive support-minimal stationary limit of the normalized coefficient-eight square-cover inequality. Suppose one part has exactly three marks on the smooth generic minimizing sequence. Its total mass is greater than three.

Here A denotes the larger part, B the smaller part, and Z_i,D_i,T_i,W_i,J_i have their meanings in ROW_MASS_SQUARE.md. By SUPPORT_DIAGONAL_MASS.md the three-mark part A already has mass >11/4 and its opposite has mass at most 21/10. To exclude A≤3 we always have B≥5/4, since (A−1)(B−1)>1/2. The B side has at most seven vertices by the distinct nonempty predecessor signatures on three A marks. EXCESS_STABILITY.md gives T_B>0 since B≤4 and Z>0. At least one B vertex therefore has outgoing mass strictly above one in the limit, so it is unmarked on the eventually fixed generic sequence. There are at most six B marks and hence at most 63 A vertices.

## Upper bound on squares

Write Q for the total weight of alternating directed squares. Use m_AAB=8M_AAB=4Z_B−2Z_A−3D_B and m_ABB=8M_ABB=4Z_A−2Z_B−3D_A. The incoming path completion estimate gives

    8Q ≤ (B−1)m_AAB + (A−1)m_ABB + 6 Z_A Z_B − 3 C,

where C=Σ_v p_v r_v³. The outgoing estimate gives 8Q≤m_AAB+m_ABB+6(J_A+J_B). Both bounds include every covered square. Their interpolation with outgoing weight λ uses coefficients c_A=λ+(1−λ)(B−1) and c_B=λ+(1−λ)(A−1) on m_AAB and m_ABB. By separate Cauchy on each part C≥Z_A d_A²+Z_B d_B², with d_i=D_i/Z_i. This is the incoming bound of INCOMING_PATH_MOMENT.md.

## Two row lower bounds and the mixed excess charge

Define L_A=1−Z+[(A−1)Z_A+T_A+Z_B−D_B]/A. The distinct-pair square count gives

    4m_A (L_A+W_B/A)² + 2(T_A−Z_A)² ≤ 8Q+2A[D_A+(B−1)T_A−W_A].

Here m_A may be any lower bound on 1/(1−Σ_A p_i²/A²) between one and that true value. Use its counterpart with the parts exchanged. Choose m_A and m_B constant on each verification box from THREE_MARK_DIAGONAL.md, with N=63 and 7 on the smaller side. Give the two rows weights w and 1−w. The linear costs of the W_A,W_B terms are then at least

    P_A=2wA+8(1−w)m_B L_B/B,  P_B=8w m_A L_A/A+2(1−w)B.

For the residual-positive predecessor portions of W, pay 6λJ using v_A=9λ²(A−1)/P_B and v_B=9λ²(B−1)/P_A. The resulting allowances are v_i Z_i(d_i−d_i²) by the incoming variance bound of POOLED_ROW_MASS.md. For the residual-zero predecessor portions put a=A−1, b=B−1, η=min(P_A/a,P_B/b). EXCESS_PAIR_HINGE.md supplies the additional loss η[T_A T_B+W_A W_B/(ab)].

Besides η T_A T_B the remaining cost is at least κ(T_A T_B)². For 0<w<1 put u=w m_A and v=(1−w)m_B. One admissible value is κ₀=4/[(Ab)²/u+(Ba)²/v] by the weighted Cauchy bound using only 4uW_B²/A²+4vW_A²/B². A second value is κ₁=min(4v/(Ba)²,4u/(Ab)²,η/[2(ab)²]). Indeed these three coefficient comparisons give a lower bound κ₁(aW_A+bW_B)² after including the mixed W_A W_B term. Both estimates use aW_A+bW_B≥T_A T_B and may be maximized. At w=0,1 take κ=0.

## Box verification

The subdivisions have coordinates (A,B,Z,r,t) with r=Z_A/Z in [1/3,2/3] and t=T_A/(T_A+T_B) in [0,1], defining t=0 if total excess is zero. The starting bounds are Z∈[0,1/2] and T_A+T_B=(A−1)(B−1)−1+Z. Side nonnegativity gives d_A≤min(1,2−2/(3r)) and d_B≤min(1,2−2/[3(1−r)]). Ordinary Cauchy provides d_i≥Z_i/(part mass).

Expand the two row squares at L_A0=L_A+D_B/A and its counterpart. For the interpolated upper bound, the d-independent linear term in Z is Z[c_A(4−6r)+c_B(6r−2)]. Its maximum in r is at the upper endpoint as c_B≥c_A. Also include 6(1−λ)Z²r(1−r). In each separated d_i quadratic for the upper bound, subtract 3c_B d_A and 3c_A d_B in the linear coefficients, and 3(1−λ)d_i² in the quadratic coefficients. The verifier bounds all remaining monotonically signed coefficients with rational endpoints and maximizes the resulting concave univariate quadratics at their clipped vertices.

The file three_mark_incoming_search_trees.json contains four complete binary trees, split at A=23/8 and B=19/10, jointly exhausting [11/4,3]×[5/4,21/10]. The other three coordinates have their full ranges on every slab. The arithmetic proof uses exact signed BigInt rationals. Floating computation proposes one of fifteen pairs (w,λ) at each leaf. A leaf must be empty by a rational test or have a strictly negative rational upper bound; failure of a proposed price activates an exact search over all fifteen. The floating discovery does not certify any inequality. Run `node verify_three_mark_incoming.mjs` beside the four trees and compare stdout to three_mark_incoming_receipt.json. This is a finite arithmetic certificate within the stationary reduction. No proof of the registered extremal conjecture follows from this mass bound alone.
