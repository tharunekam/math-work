# Approximate twin transport and exterior dispersion of a leave clique

New graph-level obstruction following twin_cell_transport.md. W103's rounded-cut attribution and W18's centered bound are unchanged. Not a root proof. The previous exact twin-class theorem is not used as a premise.

Let G be a finite simple C4-free graph of minimum degree d, adjacency A, degree diagonal D, and leave L (distinct pairs having no common neighbor). Put r_u=deg_G(u)-d. Thus A^2=D-I+J-L. All counts are exact integers.

## 1. One-sided approximate-twin transfer

Take distinct minimum-degree vertices v,w, put x=e_v-e_w and y=A x=1_P-1_Q for the private original neighborhoods P=N_G(v) minus N_G(w), Q=N_G(w) minus N_G(v). Let lambda=-1 if vw is a leave edge and 0 otherwise. Write Lx=lambda*x+z with z=1_Zplus-1_Zminus, where Zplus=(N_L(v) minus N_L(w)) minus {v,w}, and Zminus is the reversed difference. Since v,w have equal original degree, sum(y)=0. Applying A to A^2 x=(d-1-lambda)x-z, and comparing A^2 y with its degree identity, gives

    Ly=(D-dI+lambda I)y+A z.

P and Q each induce no leave edge because each is an original neighborhood subset. Every z in Zplus has no common original neighbor with v, hence no original adjacency to P. Symmetrically Zminus has no original adjacency to Q. Therefore for u in P,

    r_u + |N_L(u) intersect Q| = -lambda + |N_G(u) intersect Zminus|.    (1)

The symmetric statement interchanges P,Q and Zminus,Zplus. In particular no cancellation from opposite-sign defects is possible. Every vertex in Zminus has exactly one common neighbor with v, so sum over u in P of the last count is at most |Zminus|; equality holds if vw is a leave edge, because then N_G(v) and N_G(w) are disjoint. Thus high-degree excess and cross-leave degree excess must consume actual one-sided discrepancy incidences. The zero-defect specialization recovers the earlier exact twin transfer.

## 2. Exterior-pair dispersion for any homogeneous leave clique

Let T be a leave clique of t>=2 minimum-degree vertices, P_i=N_G(i), U=union P_i, H=V minus U. The P_i are disjoint size d; |U|=td; h=|H|=N-td. T may intersect U. Put S=sum_{u in U}r_u and S_H=sum_{u in H}r_u. Define ell=N-d(d-1)-t and a=max(t-d,0). For x outside T let k_x=|N_L(x) intersect T| and b_x=|N_G(x) intersect H|. A vertex x outside T has at most one original neighbor in each P_i, and it has one exactly when x is not leave-adjacent to i. Hence

    k_x=t-d-r_x+b_x,        k_x<=a+b_x.                 (2)

No vertex in T has an original neighbor in H, by the definition of U. Summing gives the exact identities

    sum_x b_x=hd+S_H,        sum_x k_x=t*ell-S.          (3)

The second identity also follows by summing |N_L(i) minus T|=ell-sum_{u in P_i}r_u over i in T, using disjoint two-walk endpoints. C4-freeness injects all unordered pairs of H-neighbors of x into pairs of H, so sum_x b_x(b_x-1)<=h(h-1). The function k(k-1) is nondecreasing on nonnegative integers. Therefore the ordered exterior leave overlap

    Q=sum_{x outside T} k_x(k_x-1)
     =2 sum_{i<j in T} |(N_L(i) intersect N_L(j)) minus T|

satisfies

    Q <= C=a(a-1)(N-t)+2a(hd+S_H)+h(h-1).              (4)

When t<d, write c=d-t. For k_x>0, b_x>=k_x+c, so the stronger shifted bound is

    Q+2c sum_x k_x+c(c-1)|{x:k_x>0}| <= h(h-1).       (5)

These statements require no regularity outside T, and do not require T to be a whole leave component or part of a packing.

Let D_T=sum_{i<j} |(N_L(i) minus T) symmetric_difference (N_L(j) minus T)|. These are also distances of their closed leave neighborhoods. Counting columns gives

    D_T=(t-1)(t*ell-S)-Q.                               (6)

If all such distances are at most K, then

    t(t-1)(2ell-K)-2(t-1)S <= 2C.                      (7)

In particular at t=d, N=d^2+h, we obtain

    (d-1)(2dh-2S-Kd) <= 2h(h-1).                       (8)

For regular G, S=0 and every external leave neighborhood of T has size h. If 0<=h<d, the ordered pair budget Q<=h(h-1)<d(d-1) guarantees at least one pair has disjoint external leave neighborhoods. Hence the Hamming diameter is EXACTLY 2h. Moreover at least binom(d,2)-binom(h,2) unordered pairs have disjoint external neighborhoods. For d even and h=d/2, this is more than 3/4 of all pairs. In the irregular case (8) instead forces S >= dh-Kd/2-h(h-1)/(d-1). At h=floor(d/2)+eta, bounded K requires S=d^2/2-O_K(d) (a lower bound), and for large d all original degrees are d or d+1 by the ordinary two-walk degree bound. Thus at least that many degree-(d+1) vertices in U are mandatory.

## 3. Square-root loss for regular approximate-twin classes at the actual fixed-offset bands

Take N=(d+j)^2+floor((d+j)/2)+eta, j>=0 fixed, eta=0 or 1. Put beta=2j+1/2. Then N=d^2+beta*d+O_j(1). In a regular graph, any leave clique T of diameter K=o(d) must satisfy

    liminf (d-t)/sqrt(d) >= sqrt(beta).                 (9)

More precisely this holds along every sequence of such regular graphs and cliques with d tending to infinity. Proof: disjoint original neighborhoods give t<=floor(N/d)=d+O_j(1). If t>=d along a subsequence, a=O_j(1), h=O_j(d), C=O_j(d^2), while ell=beta*d+O_j(1); (7) contradicts K=o(d) and S=0. Otherwise put s=d-t>=1. It suffices to consider subsequences with s/sqrt(d) bounded, since unbounded ratios cannot violate the liminf. On a convergent bounded subsequence s/sqrt(d)->alpha, ell=beta*d+s+O_j(1), h=(beta+s)d+O_j(1). Divide (7), with a=0 and S=0, by 2d^3 and take limits: beta<=alpha^2. This proves (9). In particular exact true-twin classes in regular graphs lose order sqrt(d) relative to d, even if the leave is connected. No maximal-clique containment is assumed.

For irregular graphs the same proof yields liminf (d-t)/sqrt(d)>=sqrt(delta) whenever ell-S/t-K/2 >= (delta-o(1))*d for fixed delta>0. This is a conditional alternative, not an unconditional restriction on all irregular witnesses.

## 4. Additional even-degree marking budget

For even d, let Z={x outside T: 0<k_x<t}. Each i in T intersect U belongs to the neighborhood cell of its unique original neighbor in T; G[T] is a matching. Consider its own P_i. It contains exactly one T vertex p(i), which is isolated in G[P_i]. G[P_i] is a matching plus isolates, so even d forces at least one other isolated vertex x in P_i. This x is not in T, has k_x>=1 because it misses P_i, and has k_x<t because i in U is its original neighbor (so x has an original neighbor in a cell). Hence x in Z intersect U. Distinct matched cells give distinct such x, and

    |T intersect U| <= |Z intersect U|,
    N >= t(d+1)-|Z intersect U|.                        (10)

This holds for arbitrary diameter, and the exact twin case specializes to the earlier parity restriction. It is independently useful when the nonconstant leave rows concentrate outside U.

## 5. Audit and scope

Exact local audit (Python/networkx): 129 genuine C4-free graphs (108 irregular), 12 explicit field controls, 1232 approximate-pair checks, 22926 private-row transfers, 21934 positive defects, 390 positive surpluses, 21437 cross-leave-degree-over-one checks, 934 nonexact true pairs and 76 nonexact false pairs; 607 clique dispersion ledgers, 450 positive overlaps, 282 positive cell surplus, 178 positive exterior surplus, 137 even parity checks (93 positive matched), 185 tight pair budgets, 8 exact regular diameter controls and 9344 scalar midband profiles. Two completed runs byte-identical. The degree-two five-cycle gives positive h=1, diameter 2; a genuine cubic order-10 graph is included. Large explicit controls use characteristic-two field labels and have h=0, t>d; they exercise the shifted bound, not the near-square regular h>0 regime. No actual large near-square approximate-twin extremizer is asserted. Source SHA256 ac4b2fa7fe2b41d59da06a42bf4c200a9333d531880cacdceb6028706a5ce828; result SHA256 103f42c456909efde179373cea667b06fc3652269b6878d72db93a172ee4a5de. Local audit attachments in run. Seven finite-sum/arithmetic Lean auxiliaries requested; complete graph extraction and asymptotic result are mathematical. The new theorem does not force arbitrary witnesses to contain a large approximate twin clique, and the root remains open.

## 6. Generalization to defective cliques: collision-versus-size tradeoff

This section removes the leave-clique assumption. Let T be ANY t-set of minimum-original-degree vertices. Keep P_i=N_G(i), U=union P_i, H=V minus U, h=|H|, ell=N-d(d-1)-t, a=max(t-d,0). Define

    c_u=|N_G(u) intersect T|,
    E=number of unordered nonleave pairs in T,
    gamma=td-|U|=sum_{u in U}(c_u-1),
    S_w=sum_{u in U} c_u r_u.

The actual C4-free two-neighbor count gives E=sum_u binom(c_u,2), hence 0<=gamma<=E and h=N-td+gamma. Gamma, not E, is the exact loss of the disjoint-cell assumption.

For x outside T define m_x=sum_{u in N_G(x) intersect U}(c_u-1)>=0. Every common-neighbor incidence between x and T is unique. Counting it in two ways gives the exact replacement for (2):

    k_x=t-d-r_x+b_x-m_x <= a+b_x.                      (11)

Since no vertex in T has an original neighbor in H, sum_{x outside T} b_x=hd+S_H as before. If e_i counts the nonleave pairs in T incident to i, the external leave size of i is ell-sum_{u in P_i}r_u+e_i. Thus

    sum_{x outside T} k_x=t*ell-S_w+2E.                (12)

The ordered exterior-pair capacity (4) and the shifted capacity (5) still hold exactly, with the ACTUAL h=N-td+gamma and with no clique assumption. Let K be an upper bound on pairwise symmetric differences of CLOSED leave neighborhoods of T. External distances are at most K. Combining (4),(12) with the same column identity (6) proves

    t(t-1)(2ell-K)-2(t-1)S_w+4(t-1)E <= 2C.            (13)

In particular, nonleave pairs enter the lower bound with a positive sign, while actual overlap gamma enters the upper budget through h. These two different measures must not be conflated.

At the actual fixed-offset band, put beta=2j+1/2 as before. For any sequence of regular C4-free graphs at these orders and minimum-degree sets T with K=o(d),

    liminf [ (d-t)_+/sqrt(d) + gamma/d^(3/2) ] >= sqrt(beta).   (14)

Proof: only subsequences with the bracket bounded need consideration. Since td<=N+gamma, this implies t=d+O(sqrt(d)), a=O(sqrt(d)), h=O(d^(3/2)). S_w=S_H=0 by regularity. We have

    C <= a^2 N + 2a h d + h^2
      = (ad+h)^2 + a^2(N-d^2),
    ad+h=N-d^2+(d-t)_+ d+gamma.

The error a^2(N-d^2)=O_j(d^2)=o(d^3). Also ell=beta*d+O(sqrt(d)), t(t-1)/d^2 -> 1, and E>=0. Divide (13) by 2d^3; the squared bracket plus an o(1) error is at least beta-o(1). This proves (14). If the bracket is unbounded the conclusion is automatic. For irregular G, S_H<=O_j(1)h because the elementary maximum-degree bound is D<=floor((N-1)/(d-1))=d+O_j(1); the extra term 2a S_H is O_j(d^2). The same argument yields sqrt(delta) in place of sqrt(beta) whenever ell-S_w/t-K/2 >= (delta-o(1))*d for fixed delta>0.

Consequences: (i) the square-root class loss (9) persists even if T is not a leave clique, provided gamma=o(d^(3/2)); (ii) it suffices to assume E=o(d^(3/2)); (iii) if t>=d and the diameter is o(d), the actual overlapping original-neighborhood loss must be at least (sqrt(beta)-o(1))*d^(3/2). Thus a size-d approximate twin set cannot be repaired by just O(d) missing leave edges. This is an asymptotic necessary tradeoff for actual graphs, not a universal Ramsey order exclusion.

Extended exact audit: the previous counts are unchanged; additionally 2521 arbitrary minimum-degree set ledgers (2071 positive collision/nonclique cases, 845 strict gamma<E, 882 positive weighted surplus). Field controls include 24 single-vertex substitutions per graph whenever there are enough exterior labels. Two completed runs of the extended audit reproduced bytes. Revised source SHA256 1d7c4b3fd760770086befe234738967f4e541b6ed2abeba02231106998cc769e, result SHA256 8c14017b5df5eb2f047ac741a74760b3f6261e5231563ddb75ea522f9dde4dc7; local Git blobs ecff3869d4a0b88553192598b4788b49d8354657 and 9b332a4773f6a52893c5d0af0d2993b0ed846663. Section 5's digests describe the earlier clique-only version. The exact finite-sum auxiliary module is unchanged: (13) is the diameter-capacity lemma with effective surplus S_w-2E. The graph-level incidence extraction and asymptotic argument are mathematical, not end-to-end kernel verification.
