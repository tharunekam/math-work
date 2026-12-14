# Full clipped-deficit debit for one-sign factors; square and half-integer endpoints (G26)

Continuation of two_integer_norm.md, raw_mixed_budget.md and tilted_stability.md. The previous actual-graph transfer is used as a mathematical input; these are new conditional spectral consequences, not the universal forbidden-order theorem. Preserve W103 rounded-cut credit and all previous attribution.

## Statements

Fix j>=0 and eta in {0,1}. Consider growing simple C4-free graphs of minimum degree >=d at N=(d+j)^2+floor((d+j)/2)+eta. Use the established nonprincipal quantities f_mu=(d-mu^2)^2/d, E=sum(f_mu-1)_+/N, tau=sum f_mu/N, e=sum[min(1,f_mu)(1-min(1,f_mu))]/N. Count mixed-sign irreducible characteristic-factor roots with multiplicity, excluding just the principal eigenvalue, and normalize the count by N to obtain b.

1. For square-root residue dist(sqrt(d),Z)->0, limsup E<=26/125 implies liminf b>=381/1000; limsup E<=9/40 implies liminf b>=1/5.
2. For residue dist(sqrt(d),Z)->1/2, limsup E<=26/125 implies liminf b>=427/1000; limsup E<=9/40 implies liminf b>=283/1000.
These include exact-square and exact-pronic degree sequences, respectively. At the wider threshold .225 the previous residue-uniform bound was .004; the endpoint bounds are much stronger, but no implication is claimed for intermediate residues beyond the existing results.

## Full one-sign deficit debit

Let h=sqrt(d), m=floor(h), r=h-m and c=r(1-r). In a one-sign nonlinear irreducible factor, reflect roots to positive magnitudes a. Evaluations at m,m+1 of the reflected monic integral polynomial are nonzero integers. As in two_integer_norm.md, weighted log concavity yields sum log q>=0 for q=(a-h)^2+c, including characteristic multiplicities. For y=f/4+c the earlier scale estimate is log q<=log y+2|a-h|/h. If the principal root belongs to a counted factor, omitting it loses at most max(0,log q_pr)=O_j(log d). No other conjugate is discarded.

The new pointwise inequality charges ALL clipped deficit, not just roots below a fixed cutoff:
  log y <= y-1-(1/2)(1-f)_+,  y=f/4+c>0, c<=1/4.
Indeed log 3>=1: (8/7)^8<=3 and log(8/7)>=1/8 from log(7/8)<=-1/8. For f<=1, log(3y)<=3y-1 gives log y<=3y-2<=y-1-(1-f)/2. For f>=1 use log y<=y-1. This bound is exact and no numerical logarithm is used.

Let S be all nonprincipal roots in one-sign nonlinear factors, M=|S|, E_S=sum_S(f-1)_+, D_S=sum_S(1-f)_+. Summing the inequality and using sum_S f=M+E_S-D_S gives
  (3-4c) M+3 D_S <= E_S+8 sum_S |a-h|/h+4 max(0,log q_pr).
The principal term is zero if its factor is not counted. By |a-h|^2<=f and sum f=O_j(N), the scale term is O_j(N/sqrt(d)); normalized errors tend to zero. In particular, normalized limiting E_S>= (3-4c)s+3 delta_S for s=M/N and delta_S=D_S/N, simultaneously with delta_S<=s.

## Endpoint 0

Pass to any subsequence along which the quantities converge. Divide the spectrum into nearest integer magnitude n, other integer magnitudes i, one-sign nonlinear factors s, and mixed factors b, with n+i+s+b=1. At residue 0 nearest integer roots have f->0. Other integer magnitudes have f>=4-o(1), uniformly; they consume at least 3i excess energy. One-sign nonlinear factors consume at least 3s by the new norm budget at c->0. These costs are disjoint, so 3(i+s)<=E. Clipped trace t=tau-E<=i+s+b. Hence b>=tau-4E/3.

## Endpoint 1/2

Every integral magnitude has f>=1-o(1), uniformly (use the two closest integer magnitudes and monotonicity on each side of sqrt(d)); integral roots therefore contribute o(1) normalized deficit. Mixed roots contribute at most b. At c->1/4 the full-deficit debit gives 2s+3 delta_S<=E and delta_S<=s, hence 5 delta_S<=E. The total clipped deficit is 1-t=1-tau+E<=delta_S+b, giving
  b>=1-tau+4E/5.
This is stronger than the simple raw energy bound b>=1-tau.

## Exact coupled budget and constants

The established tilted/joint ledger in the low-energy regime E<1/4 gives tau>=1/2 and
  (9/20)(tau-943/1350)^2+(41209/390625)e <= E-2591/12500, e>=0.
Set L=2591/12500 and tau0=943/1350. If E<=L+(9/20)w^2, w>=0, then tau0-w<=tau<=tau0+w.

For the half-integer endpoint, retain the positive E term instead of substituting its independent minimum. If tau<=U<=1, the expression tau-(4/5)[L+(9/20)(tau-tau0)^2] is at most U-(4/5)[L+(9/20)(U-tau0)^2], since their difference factors as (U-tau)[1-(9/25)(U+tau-2tau0)]>=0. Thus b>=1-U+(4/5)L+(9/25)(U-tau0)^2.

At E<=26/125 take w=1/25 exactly and U=997/1350. Square-end bound is 889/1350-(4/3)(26/125)>381/1000. Half-end bound is 14441/33750>427/1000.
At E<=9/40 use tau>=1/2 for the square end, obtaining 1/5. For the half end, U=897/1000 is a rational upper bound from the coupled budget; the lower bound is 573087481/2025000000>283/1000. These arguments apply on every convergent subsequence, so give the stated liminf implications.

## Verification and limits

DeficitDebit.lean gives nine supporting statements, including the analytic logarithm inequality and the exact endpoint scalar bounds; see the actual strict-checker result before asserting kernel acceptance. Exact interval audit: 95 actual C4-free graph controls, 90 irregular, six one-sign nonlinear factor occurrences, 16 graph factor/reference-degree checks (10 positive deficit), 60 synthetic one-sign factors and 180 synthetic checks (150 positive deficit), 392 integer norm evaluations, 392 unscaled checks, 196 finite-scale checks, 5225 rational pointwise checks, 2002 tangent checks, six endpoint checks. Two local executions were byte-identical. The interval tests bound the LHS from above and RHS from below, not merely approximate eigensolver residuals. Full factors are used in the finite audit, including the principal when present, to avoid a numerical log correction. Synthetic polynomials are not graph spectra. The complete characteristic-factor/graph transfer remains mathematical, and no prize submission is justified.

Local audit source SHA256 ae51b8cbf165a9cbc6554348e1689a4c26d83815655110d99c3f62603c7ada29; output SHA256 e14be04202f9c6294b99c28d8d21c1e16b575b432faac0a0e7a5b8537e6498e4.
