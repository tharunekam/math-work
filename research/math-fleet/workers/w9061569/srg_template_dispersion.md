# Unconditional integral SRG-template dispersion at simultaneous Ramsey orders

G23 continuation of the SRG residual checkpoint 3705555d3e469757e6b6efcf66bceb0b8c384c5e. Mathematical theorem, not the canonical Ramsey root. The new result removes the previous small-surplus hypothesis, for all nonnegative integral templates (including mu=0).

Fix j>=0, put a=4j+3, take m=2 mod 6, N=m^2+m/2+1, d=m-j. Let G be any simple C4-free graph with actual minimum degree d, original adjacency A, leave adjacency L, original degrees g_i and leave degrees ell_i, maximum original degree D, and k=N-1-d(d-1). Thus 0<=ell_i<=k, D(d-1)<=N-1, and for d>=8a^5 we have d^2<=N, k<=ad, D<=d+2a<=2d, 4k<=N. For any nonnegative integers lambda,mu write
  E=sum_{i!=h}|(L^2)_ih-lambda L_ih-mu(1-L_ih)|.
We prove:
1. If mu>=1 and d>=8a^5, E >= N d/[4a(1+768a^4)].
2. For mu=0, along every sequence of such witnesses and templates at these orders, liminf E/(Nm)>=1/2. In fact every subsequence with E=O(Nm) has asymptotically half its original vertices of degree m and half of degree m+1; all other degrees have o(N) vertices, lambda/m tends to 1 after clipping, and the normalized leave degrees of the two classes concentrate at 1 and 0 respectively.
Consequently, for every fixed J and all sufficiently large m=2 mod 6, every C4-free graph on N with minimum degree at least m-J satisfies the uniform bound E >= N(m-J)/[4(4J+3)(1+768(4J+3)^4)] for EVERY nonnegative integral template. The actual minimum degree is at most m by the two-walk bound, so j is among 0,...,J. This is a quantitative structural restriction, not universal forbidden orders: no upper bound forcing an arbitrary leave to approximate an SRG template is proved.

## Positive mu: new commutator controls degree dispersion

Clip lambda,mu to [0,k] without increasing E (all common-neighbor counts of L are between 0 and k). Positive mu remains positive. Let R be the symmetric residual matrix with zero diagonal. In matrix notation
  R=L^2-(lambda-mu)L-mu J+diag(mu-ell).
Since L commutes with its powers, the EXACT identity is
  (LR-RL)_ih=(ell_i-ell_h)(L_ih-mu).
The entrywise L1 norm of LR-RL is at most 2kE by the row and column sums of L. On distinct nonedges |L_ih-mu|>=1. Put P=sum_{i,h}|ell_i-ell_h|. The missing ordered-edge portion is bounded by
  sum_{i,h} L_ih |ell_i-ell_h| <= 2k sum_i |ell_i-mean ell| <= 2kP/N.
Hence (1-2k/N)P<=2kE, and P<=4kE when 4k<=N.

Put x=g-mean(g)1, y=ell-mean(ell)1, V=||x||^2, W=||y||^2. Pairwise squared differences give W=(1/(2N)) sum_{i,h}(ell_i-ell_h)^2 <= kP/(2N) <= 2k^2 E/N; we use the weaker W<=4k^2 E/N for a convenient scalar certificate.

The earlier centered degree transport (W18 and the G23 degree-variance theorem) follows from ell=(N-1)1-A(g-1) and A^2=diag(g)-I+J-L:
  y+(mean(g)-1)x=-P_0 A x,
  ||P_0 A x||^2<=||A x||^2<= (D-1+k)||x||^2,
where P_0 projects to 1-perp. Therefore W^(1/2)>=(d-1-sqrt(D-1+k))V^(1/2). Our threshold implies d-1-sqrt(D-1+k)>=d/2: D-1+k<=(a+2)d, d>=16(a+2), d>=4, and d/2-1>=d/4. Combining the budgets yields
  d^2 V<=4W,  N V<=16 a^2 E.

Let q be any most frequent original degree, h the number of vertices not of degree q. Since degrees are integers, sum_{i,h}(g_i-g_h)^2 is at least the number of ordered unequal-degree pairs, at least N h. The left side is 2NV, so h<=2V. In particular
  N h<=32a^2 E.
This is a degree-distribution result even if the total surplus above the minimum is large.

Set k_q=N-1-q(q-1), T_q=sum_i |ell_i-k_q|, allowing k_q negative. The exact leave-degree row identity is
  ell_i-k_q=-(q-1)(g_i-q)-sum_{v in N_G(i)}(g_v-q).
Thus T_q<=(q-1+D)(D-d)h<=8ad h, and
  N T_q<=256 a^3 d E.
These estimates use the same E, with no assumptions on how many vertices attain d.

If q>=m+1, then k_q<=-m/2 and T_q>=Nm/2>=Nd/2. Thus E>=N^2/(512a^3), which is stronger than the stated bound since N>=d and 4a(1+768a^4)>=512a^3.

Otherwise q in [d,m]. Put j'=m-q, a'=4j'+3<=a. Now q>=8(a')^5 and k_q in [0,k]. The previously proved arithmetic residual gap (srg_residual_obstruction.md; using the same m=2 mod 6 progression) states for every integer mu>=1,lambda>=0,
  |delta_q|>=k_q/(2(a')^2)>=d/(4a),
  delta_q=k_q(k_q-lambda-1)-mu q(q-1).
It applies even though q is a modal degree, not a minimum: the arithmetic only uses q, m and the order.

Write t_i=k_q-ell_i, which may be signed. Summing the off-diagonal row of R gives exactly
  delta_q-(k_q-1-lambda+mu)t_i-sum_{v in N_L(i)} t_v.
With clipping, |k_q-1-lambda+mu|<=2k, and summing triangle inequalities yields
  E+3kT_q>=N|delta_q|>=Nd/(4a).
But 3kT_q<=768 a^4 d^2 E/N<=768 a^4 E. This proves the claimed explicit positive-mu estimate. The arithmetic gap is inherited, not rediscovered; the new commutator and modal correction are the essential steps.

## Zero mu: wedge identity plus odd-degree parity

A separate argument is necessary because the positive-mu commutator loses all nonedge information at mu=0. Write c_ih=(L^2)_ih. For each ordered adjacent pair in L, c_ih<=ell_i-1, so
  |ell_i-1-lambda| <= ell_i-1-c_ih + |c_ih-lambda|.
On summing over these pairs, the first term sums to the number of ordered open wedges in L, namely
  U=sum_i ell_i(ell_i-1)-tr(L^3)=sum_{i!=h,L_ih=0} c_ih.
The last equality counts each ordered nonadjacent endpoint pair once per common neighbor. For mu=0, U and the sum of edge errors are disjoint parts of E. Hence the new exact weighted cost bound is
  sum_i ell_i |ell_i-1-lambda| <= E,    U<=E.
This is valid for every finite simple leave graph, with no original regularity assumption.

For the actual C4-free graph, A^2=diag(g)-I+J-L implies at most one eigenvalue of L exceeds D-1 by the quadratic form on 1-perp and min-max; all eigenvalues are <=k in absolute value. Thus
  tr L^3<=k^3+(D-1) tr L^2=k^3+(D-1)sum_i ell_i.
Together with U<=E, this gives
  sum_i ell_i^2 <= D sum_i ell_i+k^3+E.

We prove the asymptotic claim by considering an arbitrary subsequence with E/(Nm) bounded (if no such subsequence exists the liminf is infinite). Clip lambda to [0,k]. Since all degrees are m+r_i with r_i in a fixed finite integral interval, pass to a further subsequence where the frequencies p_r of each r_i converge, with mean offset bar r, and where lambda/m converges to a real tau>=0. The original degree variance is O(N); the same centered norm bound gives ||A x||^2=O(mN) for x=g-mean(g)1. The exact row formula
  ell_i/m=3/2-bar r_d-r_i - ((bar r_d-1)r_i)/m - (A x)_i/m,
where bar r_d=mean(g)-m, shows that the mean squared difference between ell_i/m and 3/2-bar r_d-r_i is O(1/m). For each degree class with p_r>0 the normalized leave degree therefore concentrates at l_r=3/2-bar r-r>=0. Because ell_i/m is uniformly bounded and all classes are in a fixed finite set, the exact wedge and cost bounds divided by Nm^2 imply
  sum_r p_r l_r^2 <= sum_r p_r l_r,
  sum_r p_r l_r |l_r-tau| = 0.
Here D/m tends to 1, k^3/(Nm^2) tends to zero, and E/(Nm^2) tends to zero. Thus every positive l_r equals tau, and if one exists, tau<=1.

There must be a positive l_r: otherwise all positive-frequency r are equal (distinct r give distinct l_r), and 3/2-2r=0 for an integer r, impossible. A single positive-frequency original-degree class is likewise impossible since its l=3/2-2r cannot be in [0,1] for integral r. There are thus exactly two positive-frequency degree classes, with normalized leave levels tau and 0. Their distinct r values differ by a positive integer, so tau=1, the offsets are r,r+1, and with p the high-class frequency, 1=3/2-2r-p forces p=1/2-2r. Since 0<p<1, r=0 and p=1/2.

Now m is even. All vertices of original degree m+1 are odd-degree vertices, so their leave degree is at least one: the induced original neighborhood is a matching, and an unmatched neighbor has no common original neighbor with the vertex. For every fixed epsilon in (0,1/2), all but o(N) of this high class have 1<=ell_i<=epsilon*m; also clipped lambda>=(1-epsilon)m eventually. Each contributes at least (1-2epsilon)m to ell_i|ell_i-1-lambda|. Since their number is (1/2-o(1))N, we get liminf E/(Nm)>=(1-2epsilon)/2. Let epsilon tend to zero. This works on every bounded-ratio subsequence, proving the liminf lower bound. The asymptotic distribution conclusion on such subsequences follows from uniqueness of the limiting class profile.

This zero-mu argument uses only even m, not the mod-three restriction. Odd m would not give the final degree-parity contradiction and is not claimed. The predecessor's zero-isolate and degree-variance results are explicitly used; no prior isolated-vertex bound is replayed as new.

## Scope and verification

Local exact Python audit checks genuine C4-free graphs, positive and zero templates, exact matrix commutators, centered degree transport, parity, weighted wedge costs and the inherited arithmetic gap at modal degrees. No large Ramsey-order extremizer is asserted. The two Lean modules formalize scalar steps of the proofs; the full graph extraction, min-max bound, modal concentration and subsequence argument are mathematical proofs, not end-to-end Lean. Strict pinned checker receipts must be inspected before recording acceptance. No root proof, prize filing, or resolution of the separate order-4000 parameter survivor is claimed.
