# Raw energy and the mixed-factor budget beyond the narrow stability regime

Continuation of two_integer_norm.md, tilted_stability.md and tilted_joint_gap.md. Preserve W103's earlier rounded-cut bound and all preceding credit. These are conditional necessary spectral properties for actual graphs, not the unrestricted Ramsey conclusion.

## Statement

Use the same fixed j>=0, eta in {0,1}, orders N=(d+j)^2+floor((d+j)/2)+eta, minimum degree at least d and C4-free actual graph hypotheses. The nonprincipal roots are counted with multiplicity. Let f=(d-mu^2)^2/d, E1=sum(f-1)_+/N, tau=sum f/N, and b_N be the fraction of all N roots that are nonprincipal and belong to monic irreducible integral factors with roots of both signs.

The following implications hold, uniformly in the degree sequence and factor degrees:
  limsup E1 <= 11/50       => liminf b_N >= 7/100;
  limsup E1 <= 223/1000    => liminf b_N >= 3/100;
  limsup E1 <= 28/125      => liminf b_N >= 3/200;
  limsup E1 <= 9/40        => liminf b_N >= 1/250.
Consequently if b_N=o(1), then liminf E1 >= 9/40. More precisely, no subsequence with b_N tending to zero has limiting E1 <=9/40. This is a wider conditional regime than the prior 21/100 result, and permits arbitrary nonintegral one-sign factors.

## Necessary scalar constraints

Pass to a subsequence with all bounded quantities convergent, writing E for lim E1, tau for lim tau_N, t for lim tr(T)/N=tau-E and e for lim tr(T-T^2)/N, T=min(F,I). Retain x=lim(mean degree surplus-j). The previous graph identity gives tau=3/2-2x. If E<1/4 the earlier slack ledger gives 0<=x<=1/2 and p<x+1/4; hence tau>=1/2. From the exact tilted ledger, H(p)>=H(x) and all unused terms nonnegative,
  (9/5)(x-2/5-1/1350)^2+S+V <= E-2591/12500.
The finite joint hinge estimate M tr(T-T^2)/N <= S_N+V_N holds without the narrow energy assumption, with M=41209/390625. Thus, setting L=2591/12500, tau0=943/1350,
  (9/20)(tau-tau0)^2+M e <= E-L.
This is the entire coupled square-slack budget; replacing it by an independent worst-case e estimate would lose the new exclusions. For E<=9/40, tau<1 follows since L+(9/20)(1-tau0)^2=1005133/4050000>9/40. Also L<=E, e>=0.

Let r in [0,1/2] be the limiting distance of sqrt(d) to the nearest integer, choosing a nearest integer h_d deterministically in a tie. Put u=4r^2 and v=4(1-r)^2. Divide the nonprincipal spectrum into four disjoint classes:
  n_N: integral roots of magnitude exactly h_d;
  i_N: all other integral roots;
  s_N: roots in one-sign nonlinear irreducible factors;
  b_N: roots in mixed-sign irreducible factors.
There are no other nonprincipal roots: all roots of an irreducible factor are real (symmetric adjacency), and a factor containing 0 is linear. Their normalized counts converge after a further subsequence, n+i+s+b=1. In particular n>=0, n<=1, b>=0 and 1-n-b>=0.

Every root counted by n_N has f->u, uniformly because its magnitude is exactly h_d. All other integral roots have distance from sqrt(d) at least 1-r_d, where r_d=dist(sqrt(d),Z). Monotonicity of (d-k^2)^2 for integer k>=0 on either side of sqrt(d) gives a uniform f>=v-o(1) on i_N. The two-integer norm lemma before clipping gives sum_{s_N} f/N >= (4-4r(1-r))*s-o(1) in the limit. Here the total scale error is o(N), including the omission of one principal root. Since 4-4r(1-r)>=4(1-r)^2=v, all the one-sign nonlinear factors jointly contribute raw energy at least v*s. The mixed roots have nonnegative energy. Therefore
  tau >= u*n+v*(1-n-b).
From the clipped values of the nearest integer roots alone (u<=1),
  u*n <= t, (1-u)*n <= 1-t, u*(1-u)*n <= e.
The other roots are not assumed to have any prescribed clipped values. These constraints use actual graph spectral budgets and no bounded algebraic degree assumption.

## Exact rectangle exclusions

Suppose E<=Emax, b<=k. The possible (r,tau) lie in [0,1/2] x [1/2,1]. Use closed subrectangles [r0,r1] x [lo,hi]. Define
  u0=4*r0^2, u1=4*r1^2, v0=4*(1-r1)^2,
  defect0=min(u0*(1-u0),u1*(1-u1)),
  dist=max(0,lo-tau0,tau0-hi),
  budget=Emax-L-(9/20)*dist^2.
Then 0<=u0<=u<=u1<=1<=v0<=v; the concavity (or monotonicity on each side of 1/2) of u(1-u) gives defect0<=u(1-u). Also dist^2<=(tau-tau0)^2. Negative budget excludes the rectangle. Otherwise M e<=budget, and the three clipping inequalities imply
  n<=cap1=(1-lo+Emax)/(1-u1) if u1<1;
  n<=cap2=budget/M/defect0 if defect0>0;
  n<=cap3=(hi-L)/u0 if u0>0.
If the denominator is zero use the independent n<=1 instead. With cap=min(1,cap1,cap2,cap3) we have n<=cap. Because 1-n-b>=0 and v0>=u0, the raw energy budget implies
  hi>=tau>=u0*n+v0*(1-n-b)>=v0*(1-k)-(v0-u0)*cap.
A strictly positive difference between the last expression and hi excludes the rectangle.

The exact rational recursive checker tests these two exclusion conditions. If neither holds, split both coordinates at their rational midpoints; the four closed child rectangles cover their parent. Successful recursion with finite fuel proves exclusion by induction on the splitting tree, including boundaries. This is an interval proof, not a numerical sample/grid estimate. The audit script uses rational Fraction arithmetic, records every leaf count and the smallest positive raw-exclusion margin, and is reproducible. The four cases use fuel 7,8,8,11 and respectively 172,265,265,583 excluded leaf rectangles. All margins strictly positive. The full scalar exclusion follows from the sound interval inequalities above. Taking a subsequence violating the claimed lower mass bound contradicts the corresponding exclusion. No existence assertion for limiting profiles is made.

The Lean module RawMixedBudget.lean states five supporting real scalar lemmas and four closed rational recursive coverage certificates. The graph-to-scalar argument and soundness of the recursive cover as a real-domain exclusion are given mathematically here, rather than asserted as a fully Lean formalized graph theorem. The root remains open.
