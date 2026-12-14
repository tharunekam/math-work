# Dense far incidence adds to all fractional-label transport caps (G26)

This strengthens rooted_occupancy.md by preserving the dense-far debit simultaneously with the earlier directed mixed-wedge transport debit. This is not a repeated isolated clustering cap. Actual regular/irregular C4-free graphs; W103 attribution unchanged.

Use notation of rooted_occupancy.md and regular/far-slot-pair-transport.md. Fmat=L-Bmat, D=Bmat*Cmat. Tsum=sum_v(T_v+2h_v), f_v=|F_v|, z_v=2e_A(F_v), x_uv=(A Fmat)_uv, R_v(k) the prior shifted-slot RHS. For any integer shift k, define the exact far-coordinate gap
  E_v(k)=sum_{u in F_v}(x_uv-k-1)(x_uv-k-2).
It is nonnegative, and for f_v>0 it is at least z_v^2/f_v-(2k+3)z_v+(k+1)(k+2)f_v by Cauchy, and at least zero. Empty F has gap zero.

## Disjoint support theorem

Every directed mixed wedge D_uv=1 has a unique original common neighbor. In particular its endpoints are not a far pair F_uv=1. The mixed wedge cannot have adjacent endpoints either. For binary local shifts k_v=K-r_v-1_U(v), p_v=k_v+r_v takes only K and K-1. On a far pair D_uv=D_vu=0 and |p_u-p_v|<=1, so the prior arbitrary-shift pair debit floor((p_u-p_v+D_uv-D_vu)^2/2) is zero. Its contribution can be replaced by the complete actual sum of the two far-coordinate gaps, without double counting. On other retained pairs keep the original pair debit. Thus, writing S=V-U, W_SU=sum_{u in S,v in U}D_uv, we have the exact inequality
  Tsum + sum_v E_v(k_v) + 2W_SU <= sum_v R_v(k_v).            (1)

Set baseline k0_v=K-r_v, R0=sum_v R_v(k0_v), c_v=(d-1)f_v+s_v-k0_v*m_v. As before R_v(k0_v-1)-R_v(k0_v)=2c_v. For any fractional label q in [0,1]^N choose independent Bernoulli membership in U of probabilities q_v. Take expectations in (1); the far gap is a function only of the shift at v. This proves
  Tsum + sum_v [(1-q_v)E_v(k0_v)+q_v E_v(k0_v-1)]
    <= R0 + 2c^T q - 2(1-q)^T D q.                          (2)
The exact nonnegative additional debit is present for every label, and is additive to any lower bound on the directed transport term (variance, intervals, triangle moments, partners, or simultaneous template/partition consistency).

Likewise, the previous paired averaged shift proof uses Z_uv^2 with Z=x-F_uv-k0_v. Its mixed-wedge lower bound W=sum_v b_v(g_v-b_v) occupies only common-neighbor pairs. Thus
  Tsum + W + sum_v sum_{u in F_v}(x_uv-1-k0_v)^2
    <= (1/2)sum_v[R_v(k0_v)+R_v(k0_v-1)].                   (3)
This is an exact separate additive bound; no double charge of mixed wedges. The independent single-column bound also retains the full E_v(k) for any choice of k.

## Uniform leading debit and inheritance of optimized caps

Since all shifts in (1)-(3) are bounded for fixed offset and z_v=O_j(d^(3/2)), each of these extra gap sums is bounded below by
  Q=sum_v z_v^2/f_v - O_j(sum_v z_v + sum_v f_v),
where the empty quotient is zero. More precisely the E_v(k) bound can use z_v^2/f_v-(2K+3)z_v for every k<=K because (k+1)(k+2)>=0 for integer k. This is uniform in q. Let
  D_d=(1/(N*d^2))*sum_v z_v^2/f_v.
Take a convergent subsequence for D_d and other bounded normalized moments. Write Hbar=beta-2alpha-tau=lim mean(f/d), zeta=lim sum z_v/(N*d^(3/2)). Then Dlim>=zeta^2/Hbar when Hbar>0 by weighted Cauchy; Hbar=0 implies zeta=0. Do not divide by zero.

In the earlier fixed-offset formulas put K=floor(beta-alpha), a={beta-alpha}, H0=K-alpha, t=clipped b/d, lambda=E q, m=E(tq), omega=lim (1-q)^T D q/(N*d^2). Equation (2) yields
  kappa+Dlim <= H0+E(a-t)^2+2(a*lambda-m)-2omega.
The previous independent and paired limiting bounds likewise hold with kappa replaced by kappa+Dlim, by the respective disjoint gap identities. All prior original-graph incidence/mixing constraints independent of kappa remain unchanged. Therefore every earlier continuous transport cap derived from these inequalities by optimizing labels or combining them with such independent constraints also holds for kappa+Dlim. This includes the balanced central-debit proof, which uses exactly the independent and paired inequalities and the fractional-label variance bound (see regular/balanced-far-transport.md). For nearest bands alpha=0,tau=1/2:
  kappa + zeta^2 < 2239/2500.
In particular the old scalar cap .8956 is now a JOINT cap on leave clustering and dense far incidence. This holds for regular or irregular sequences with vanishing mean surplus. For example kappa=22/25, zeta=1/5 separately pass the earlier standalone central cap and standalone signed-far cap, but their sum kappa+zeta^2=23/25 exceeds 2239/2500. This is a scalar separation, not an actual graph realization or a claim it passes every historical test.

Combining the independent and averaged paired formulas with the previous interpolation (M=max(a,1-a)) gives the joint fixed-offset cap
  kappa+Dlim <= beta-2alpha-tau - ((1-M)/(1+M))*(a^2+(1-2a)*tau).
Together with the independent fractional-envelope bound in rooted_occupancy.md this is valid across all fixed offsets. At regular nearest bands: kappa+tau+Dlim<=17/12. At tau=1 the independent cap gives kappa+2zeta^2<=1/4. No positive lower bound on zeta is proved; this does not establish universal forbidden orders.

## Executed audit

Local exact Python erdos552_dense_transport_audit.py SHA256 be3836b3432f9317a0f979d6d8344663a52e68b7c066fa4254c21523550271e2; JSON SHA256 91d3fbcdb1575928bd6ace6ea608343ba2c96abef885d4546a5b51f4f120fe8c. Two byte-identical executions: 166 genuine C4-free controls (53 regular; overlap prior audit), 2408 mixed wedges checked disjoint from F, 830 paired ledgers (651 strict extra), 3320 binary ledgers (2573 strict extra, 746 both mixed and dense debits positive), 3320 fractional ledgers (1063 both positive), 11010 root-density inequalities, 830 weighted Cauchy checks. Regular nearest-band cubic graph6 IAiAjQCKG gives K=-1, old fixed-label cap 234, mixed debit 4 already included, additional far debit 20, new 214, target42. This is an exact fixed-label improvement, not the best globally optimized cap. The same graph gives a strict locally optimized cell refinement in the first audit. Local attachments only; full remote bytes not asserted. No large target-order realization.

The graph extraction and limit transfer are mathematical. Associated auxiliary Lean statements cover the disjoint-support sum, binary zero debit, uniform dense gap, fractional averaging and exact scalar separation. Await actual compiler receipts before claiming kernel acceptance.
