# Joint hinge-deficit certificate and actual spectral bimodality

Continuation of tilted_stability.md. Retain its graph hypotheses, normalization, near-optimal energy condition E_1<=26/125, and nonnegative slacks S,V,B with S+V+(25/9)B<=D=9/12500. The universal lower bound E_1>=2591/12500 and the two-degree concentration and excess-energy localization remain valid. No root proof.

## Joint pointwise certificate

The earlier matrix stability estimate bounded the small-weight projection sector separately. It can instead charge the majorant and variational deficits together, with substantially lower constant.

Set c=25/18, v=7/25, Q(s)=11s^2/8-3s^4/8, w(s)=cs-c+1 and delta(s)=Q(s)-max(0,w(s)). For 0<=s<=1:
  delta(s)+abs(w(s)) >= m=Q(v)=41209/390625.
This is sharp at s=v. For s>=v the left-hand side is Q(s); its difference from Q(v) factors as
  (s^2-v^2)(11/8-3(s^2+v^2)/8)>=0.
For s<=v, the difference is
  Q(s)-Q(v)+c(v-s)
   =(v-s)[c-(s+v)(11/8-3(s^2+v^2)/8)]>=0,
since s+v<=14/25 and c>(14/25)(11/8). Both checks use exact rational arithmetic.

For any 0<=e<=1, delta>=0 and delta+w_abs>=m, it follows that
  m*e <= delta + w_abs*e.
This elementary inequality is crucial: one does not first split into a band of small spectral weights.

## Matrix consequence

As before diagonalize K=P+UPU, let W=1_{K<18/25}, and define e_i in [0,1] from the diagonal of the PSD contraction T in this eigenbasis: e_i=1-T_ii where W_ii=1, e_i=T_ii otherwise. Then
  NV_N=sum_i |1-c*k_i| e_i,
  ||T-W||_F^2<=sum_i e_i,
  tr(T-T^2)<=sum_i e_i.
T is not assumed to commute with K. Each lower-branch eigenvalue k_i=1-s_i of a nonintersection principal-angle block has weight abs(w(s_i)); charge its e_i to delta(s_i)+abs(w(s_i))*e_i. Each such singular value is charged at most once. Every upper branch, common-kernel or intersection eigenvalue has weight >=7/18>m, so charge it only to the variational deficit. This also handles s_i=0 or 1 and ranks above half the dimension. Summing gives the finite operator inequality
  m*sum_i e_i <= N(S_N+V_N).
It is stronger than the previous separate small-weight count. Taking limits in the actual graph's slack ledger yields
  limsup ||T-W||_F^2/N <= D/m=1125/164836,
  limsup tr(T-T^2)/N <= D/m=1125/164836.
This improves 27/1250 (=0.0216) to about 0.006825, more than a factor of three.

## Bimodality in the near-optimal graph regime

The eigenvalues of T are min(1,f_mu) for nonprincipal adjacency eigenvalues mu, with f_mu=(d-mu^2)^2/d; its principal eigenvalue is zero. For every fixed 0<epsilon<1/2 the asymptotic fraction of nonprincipal roots with epsilon<=f_mu<=1-epsilon is at most
  1125/[164836*epsilon*(1-epsilon)].
In particular the fraction in [1/4,3/4] is at most 1500/41209 (about 3.64%, improving 72/625=11.52%).

This is not merely an upper bound on the middle mass. Let t=lim tr(T)/N, h=lim fraction with f_mu>=3/4, l=lim fraction with f_mu<=1/4, taking subsequences as needed. Pointwise, for a clipped eigenvalue z<=3/4, z<=4z(1-z); for z>=1/4, 1-z<=4z(1-z). Thus t<=h+4D/m and 1-t<=l+4D/m. From 19/50<=x<=421/1000, E_1 in [2591/12500,26/125], and t=3/2-2x-E_1,
  9/20 <= t <= 6659/12500.
Consequently
  h >= 348381/824180 = 0.422700...,
  l >= 226639269/515112500 = 0.439980....
Almost all the clipped spectrum is therefore in two separated bands, with substantial mass in each. Together with the earlier localization of exceptional energy to lower-degree vertices this provides new quantitative necessary conditions for any near-optimal actual graph sequence. No large graph realization is claimed and the unrestricted forbidden-order theorem remains open.

Five supporting finite scalar lemmas are in TiltedJointGap.lean. The actual graph-to-matrix and limiting proof is mathematical rather than end-to-end Lean formalized.
