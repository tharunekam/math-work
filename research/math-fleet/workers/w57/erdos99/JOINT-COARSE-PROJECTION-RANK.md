# Joint coarse projection rank for mixed exterior tracks

2026-12-12 UTC; w57 generation 3; run w57-erdos99-20261205. Written conditional mathematics, not Lean-verified. Inputs: OBLIQUE-STRESS-RESIDUAL.md, MIXED-STABLE-COARSE-MOMENTS.md and SHARED-INCIDENCE-MATROID-HALL.md. All cuts and diameter pairs are on the original-coordinate full-cardinality P-core, with disjoint crossing unit-edge sets and the same positive oblique weights d_ej. No claim that the extracted core is a globally minimizing packing of its smaller cardinality.

## 1. One combined equation instead of a separate equation per nonpivot family

Partition r>0 selected cuts into families F_f; suppose |v_j-v_f| <= epsilon_f for unit tangent reference v_f. Nesting or stability is not needed for the first assertion. Let J_e be the cuts crossed by original diameter e, w_e its oriented vector of norm D, s_ej its signed incidence, p_ej=s_ej (w_e/D) dot v_j and q_ej=s_ej (Jw_e/D) dot v_j (use the transverse frame convention of the prior residual note). Let

    M_ef(a) = sum_{j in J_e intersect F_f} s_ej a_j,
    Z_e(a) = sum_f v_f M_ef(a),
    p0_e(a) = (w_e/D) dot Z_e(a),
    q0_e(a) = (Jw_e/D) dot Z_e(a).

Choose any scalar c_e, separately per chord, and put H_e=q0_e-c_e p0_e. Let H be the matrix of these rows, including zero rows. Suppose, for every e,

    (1+c_e^2) sum_{j in J_e} epsilon_{f(j)}^2/d_ej < 1.   (1)

Then the weighted acceleration theorem gives

    r <= k + rank H - 1,                                (2)

where k counts distinct crossing original diameter pairs. In (2) one can replace rank H by the actual codimension of ker H and omit longitudinal rows vanishing on ker H (provided that subspace is nonzero). Any chord for which (1) is inconvenient may instead use H_e=q_e, the actual transverse row, with zero residual on ker H.

Proof: for a in ker H with p_e dot a=0, the identity
    q_e dot a = (q_e-c_e p_e-H_e) dot a
expresses the transverse velocity as a weighted sum with coefficients s_ej (Jw_e/D-c_e w_e/D) dot (v_j-v_f(j)). Their squared magnitude is at most (1+c_e^2)epsilon_f(j)^2. Weighted Cauchy gives
    (q_e dot a)^2 <= [(1+c_e^2) sum epsilon_f(j)^2/d_ej]
                        [sum d_ej a_j^2].
Thus R_e(ker H)<1 by the prior adaptive residual theorem. For exact transverse rows the residual is zero. That theorem and its original-core strict acceleration proof apply directly. No additional coarse moment equations or assumption that every chord crosses the same families are needed.

Equivalently, choose any unit direction t_e with (w_e/D) dot t_e != 0 and let c_e=((Jw_e/D) dot t_e)/((w_e/D) dot t_e). The equation H_e=0 means precisely that the coarse relative velocity Z_e is parallel to t_e. Since 1+c_e^2=1/((w_e/D) dot t_e)^2, the row-wise test is
    sum epsilon_f(j)^2/d_ej < ((w_e/D) dot t_e)^2.
The pivot direction is not required to be one of the reference tangents. The choice t_e=w_e/D gives c_e=0 and the most permissive scalar bound. A chord crossing one family can use t_e=v_f if the inequality holds; its coarse row is then identically zero. Axial chords can instead use t_e=w_e/D, or the exact transverse row. In particular for common epsilon=C/D and d_ej>=1/2, every chord satisfies (1) with c_e=0 when 2C^2 r<D^2.

## 2. Comparison with the preceding mixed-stable family theorem

Under its exact hypotheses choose the same nonaxial pivot family f(e), so c_e=q_f(e)/p_f(e). The pivot contribution to H_e vanishes. Its remaining terms are one linear combination of the nonpivot coarse rows, rather than the individual rows. For axial chords retain exact q_e. The old displayed analytic residual criterion implies (1), by the same family-local reciprocal-weight bound and |p_f(e)|>=B/D. Consequently rank H <= |A|+sum h_f for EVERY old pivot assignment; minimization over assignments preserves this comparison. For m>=3 the saving may be strict even if all assigned family rows are individually independent.

For example, one abstract mixed nonaxial chord meets three different reference families, each of one cut. Choose its w_e parallel to the first tangent, and the other two tangents with nonzero transverse components and nonzero longitudinal components. With epsilon=0 the analytic condition holds. The previous pivot cost is two independent scalar equations, for any choice of pivot. The new cost is just the single nonzero combined transverse equation. This is an algebraic incidence example, not a geometrically realizable minimizing core (indeed the rank bound rules out r=3, k=1 under the geometric assumptions).

## 3. Common-direction scalar terminal graph bound

For a chosen common pivot t, define a scalar potential on original terminal sites x by
    U_t(x)=sum_j chi_j(x) (Jt dot v_f(j)) a_j,
where chi_j is the cut membership function. Whenever t_e=t, H_e is a nonzero scalar multiple of U_t(y)-U_t(x). Thus if E_t is the set of chords assigned that same direction, these rows have rank at most |V(E_t)|-c(E_t), and also at most the rank of their actual scalar potential map modulo component constants. The latter may be strictly smaller, for example if many cuts have tangent t or their terminal incidence patterns coincide. In particular all chords in E_t together cost at most the size of a spanning forest of their original terminal graph. If several t's are used, summing these bounds is valid; the actual joint rank can be smaller. There is no need for a separate band graph in each family, and this works without nesting. Tests (1) must still hold separately for each row.

## 4. Two-family exact optimality of the previous matroid bound for combined coarse rows

Consider exactly two nonparallel reference tangents and the nonaxial mixed chord set M of the earlier two-family theorem. For each e in M both band moment rows M_e1,M_e2 are nonzero and supported in disjoint cut-coordinate blocks. Consider arbitrary nonzero combined rows H_e=b_e1 M_e1+b_e2 M_e2, with (b_e1,b_e2) not both zero. This includes every possible admissible pivot direction because two nonparallel tangents cannot both be parallel to that direction. For any common forest I of the two band graphs, the moment rows M_e1, e in I, are linearly independent, and so are M_e2, e in I (use prefix potentials and ordinary forest incidence rank). If sum_{e in I} alpha_e H_e=0, projection to block 1 implies alpha_e b_e1=0 for each e; projection to block 2 similarly gives alpha_e b_e2=0. Thus all alpha_e vanish, proving rank of the mixed combined rows >= |I|.

Maximizing I gives the old common-forest number h*. Conversely its matroid-intersection min-max pivot assignment gives a matrix of rank h*, because each row is a nonzero multiple of exactly its assigned moment in one block. If the old analytic nonaxial pivot tests hold, these choices are admissible. Hence the minimal rank of the mixed combined rows alone is exactly h* in the two-family setting. This does not say the rank of the combined axial and mixed rows is their sum. For three or more families the preceding lower bound need not be sharp, and the one-row compression in Section 2 can save rank. This gives a precise limitation on attempts to improve the two-family common forest argument merely by choosing nonfamily pivot angles.

## Scope

The main gain is a single joint projected coarse row per chord with freely chosen pivot direction, with exact two-family limitation and a terminal graph rank bound not requiring nesting. The theorem remains conditional on the prior P-core, pure-cut, positive-oblique-weight and strict deformation interfaces. No extraction of a sufficiently large mixed cut family from the positive-density nonunit matching is established. Off-core sites are not addressed. No unrestricted Erdős 99 proof, independent mathematical review, or Lean replay is claimed.
