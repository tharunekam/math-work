# Sliding-log energy, sharp cumulative bound, and multihorizon rigidity

Open registered H2.R1.H2 research only. Builds on W96, the 31 verified session-3727 theorems, 6b31 regularity and history, and 4c82 annular energy. No new registered proof or Lean verdict.

## Change of variables and exact finite-window consequences

Let s(x)=S(floor x)/floor x, z(t)=s(exp t), c(t)=t^(-1) integral_{log 2}^t z(v) dv, R(t)=sqrt(t c(t)). We consider sufficiently large positive t; c is bounded above and away from zero under the assumed two-sided means. The absolutely continuous functions satisfy

    t c'(t)=z(t)-c(t),
    R'(t)=z(t)/(2 R(t)),
    z(t)^2/(t c(t))=4 R'(t)^2.                    (29)

By 4c82, with H=floor(exp t), and harmless rounding errors from the upper critical counting profile,

    limsup_{t->infinity} integral_t^{2t} R'(v)^2 dv <=1.   (30)

Indeed the prior history identity gives F(exp v)*sqrt(v/exp v)=z(v)/sqrt(c(v))+O(v^(-1/2)). Integrating its square against dv/v over [t,2t] changes the annular physical energy by o(1). Rounding H to an integer changes the two integral boundaries by o(1), also by the upper regular profile.

Here are two consequences that do not require convergence of s or depend quantitatively on its eventual upper bound U.

### Sharp universal cumulative-mean cap

Fix eta>0; by (30) all sufficiently large dyadic log-time intervals have energy <=1+eta. For any T and m such that T/2^m is above that threshold, Cauchy on I_j=[T/2^(j+1),T/2^j] gives

    R(T)-R(T/2^m) <= sqrt(1+eta) sqrt(T) sum_{j=0}^{m-1} 2^(-(j+1)/2).

Take m so T/2^m lies in a fixed compact interval above the threshold. R there is bounded; divide by sqrt(T), then T->infinity and eta down to zero. The geometric series sums to 1/(sqrt(2)-1). Thus

    limsup c(T) <= (1+sqrt(2))^2 = 3+2sqrt(2).        (31)

In physical variables, limsup_X (log X)^(-1) integral_2^X s(x) dx/x <= 3+2sqrt(2). The earlier relation W(X)^2=integral s dx/x+O(sqrt(log X)) also gives limsup W(X)/sqrt(log X)<=1+sqrt(2). These constraints are independent of U.

### Log-log variance budget and bound for the liminf

The exact identity

    z^2/c = c + 2(z-c) + (z-c)^2/c

integrated in dv/v gives

    integral_a^T z(v)^2/c(v) dv/v
      = integral_a^T [c(v)+(z(v)-c(v))^2/c(v)] dv/v + 2(c(T)-c(a)).  (32)

Partition [a,T] into doubling intervals and one last partial interval. The integrand on the left is nonnegative; the last interval is bounded by its full doubling interval. By (30) the full-window budget is eventually 4+o(1). Since c is bounded, division by log(T/a) yields

    limsup_{T->infinity} (1/log(T/a)) integral_a^T
      [c(v)+(z(v)-c(v))^2/c(v)] dv/v <= 4/log 2.     (33)

Also integral_a^T (z-c) dv/v=c(T)-c(a), so c and z have the same asymptotic log-time averages. Consequently liminf z(t)<=4/log 2 even for nonconvergent means (the former bound L^2/U <=4/log 2 was weaker). For any eventual lower bound L, limsup log-time average of (z-c)^2/c <=4/log 2-L, because c(v)>=L-o(1). Thus near the maximum lower bound forces small fluctuations in the log-log Cesaro sense. This does not show the means must converge.

## Rigidity of nearly maximal cumulative mean across the same nested horizons

Suppose a sequence T_n->infinity has c(T_n)->(1+sqrt(2))^2, i.e. it approaches the bound (31). For a fixed j>=0, put ell_j=T_n/2^(j+1), a_j=R(2ell_j)-R(ell_j), E_j=integral_{ell_j}^{2ell_j} R'(v)^2 dv. Then

    a_j/sqrt(ell_j) -> 1, E_j -> 1,
    integral_{ell_j}^{2ell_j} (R'(v)-a_j/ell_j)^2 dv = E_j-a_j^2/ell_j ->0.    (34)

Proof: each normalized increment a_j/sqrt(T_n) has limsup <=2^(-(j+1)/2). If a fixed increment had a positive deficit along a subsequence, then the sum of the first m increments would have that deficit for every m>j. The remaining R(T_n/2^m)/sqrt(T_n) is bounded by a constant times 2^(-m/2) from (31) (bounded c already suffices). Let m->infinity to contradict R(T_n)/sqrt(T_n)->1+sqrt(2). The energy conclusion follows by Cauchy and (30). Expanding the square proves the last identity.

For r in [2^(-(j+1)),2^(-j)], (34) says sqrt(T_n) R'(T_n r) converges in L2(dr) to the constant 2^((j+1)/2). The actual critical normalized mark profile F(exp(T_n r))*sqrt(T_n r/exp(T_n r)) therefore converges in L2(dr/r) on that interval to 2*2^((j+1)/2)*sqrt(r), by the earlier uniform history identity. This is a specific sawtooth-shaped necessary profile at near-maximal cumulative mean, across all fixed j simultaneously; no pointwise convergence asserted.

This near extremality also controls the real gap labels, not just scalar histories. Put H_{n,j}=floor(exp(ell_j)). Equations (29), (34), and 4c82's history-to-energy transfer show

    integral_{H_{n,j}}^{H_{n,j}^2} F(x)^2/x^2 dx ->4

for every fixed j. Take D an eventual upper bound for F(x)^2 log(x)/x (finite by regularity). For fixed 0<delta<1/2 define B=(H^(1+delta), H^(2-delta)], with integer endpoints floored. The omitted energy is at most

    D * [log(1+delta)+log(2/(2-delta))]+o(1)=D*eta_delta+o(1).

The earlier annular triangle bound (24) then gives, along each of these nested horizon sequences, T_B/H^2 >=1/2-D*eta_delta/8-o(1). Each of the m labels d in [1,H-1] not represented in B consumes H-d from the complement of the full triangle; even absent differences are counted in this complement. Distinct positive weights have sum at least m(m+1)/2. Hence

    limsup_n m/H_{n,j} <= sqrt(D*eta_delta/4).           (35)

Thus near maximal cumulative means force arbitrarily high density of actual short-gap labels in the interior remote physical band, on every fixed member of the nested polynomial scale family (take delta small). This is stronger than a positive union density in the near-extremal regime, but does not yield a contradiction for smaller positive means.

## Sharpness of the scalar argument, not a Sidon construction

It is important not to keep searching for a contradiction solely from (30). It has a bounded positive explicit scalar extremizer. Set a=log 2, g(u)=exp((u mod a)/2) with u mod a in [0,a), and define

    R(t)=integral_0^t g(log v)/sqrt(v) dv,
    c(t)=R(t)^2/t,
    z(t)=2 R(t) g(log t)/sqrt(t).

These functions are locally absolutely continuous where appropriate, z bounded and positive (since 1<=g<=sqrt(2), 2sqrt(t)<=R(t)<=2sqrt(2t)). Integrating (R^2)'=z gives c(t)=t^(-1) integral_0^t z(v)dv exactly; changing the lower endpoint to log 2 affects only O(1/t). For every t>0,

    integral_t^{2t} R'(v)^2 dv = integral_log(t)^log(2t) g(u)^2 du
                                 = integral_0^a exp(u) du=1.

At T=2^k, R' is constant on each I_j, so a_j=sqrt(ell_j) and summing all the intervals down to zero gives c(T)=(1+sqrt(2))^2 exactly. This proves sharpness of (31) from the scalar energy budget alone, not from Sidon consistency. Separately constant z=c=4/log 2 saturates (33). No claim that either history arises from any consistent code; further arithmetic interaction is essential.

## Exact finite Lean targets

For positive cell lengths L_i, rational slopes p_i and a=sum L_i p_i, E=sum L_i p_i^2, L=sum L_i, the exact Cauchy defect is

    L E-a^2 = sum_{i<k} L_i L_k (p_i-p_k)^2.

Prove by expansion and splitting ordered pairs, then use nonnegativity. Dyadic block increments telescope exactly; an energy cap on each block bounds the total using Cauchy and the geometric series. For rational implementation one can replace the sharp constant by 6, since 3+2sqrt(2)<6. The accompanying audit checks finite exact integer defects and nested block arithmetic on all 65,536 eight-cell slope vectors with values 0..3. It is only a sanity audit, not proof or pinned Lean verification.

## Reconciliation and handoff

Baseline 0715912b590fcf3133c8656e632c91e765c8dd46, atomic claim 1656cba10084e90afbf6cc18fb3ec7066e753670. Read both registries and shared SWARM_STATE, fleet and orchestration guides, 6b31, 73d2, 4c82 and original exchange Lean source. Upstream main 911f0d375cf012bb0f95a35089d5a4b6b5d9e36b observed, exact registered H2 proof absent there (404). Fork and PR search checked; PR #234766 open/unmerged, unchanged head 179e957e2791daaa46319d8c085a0a299a901e2b, mergeable on this read. No duplicate filing. Runs 48232951301 (3d5d768585a277d02e85fdb068245743c5b00b4a), 48234684579 (a5c482415f99f891d28c55b03ea307318bb9e7d6) and 48225667433 (b90e3e5fa7f465ba66c4dac7f260ed43ef002c3f) all queued, attempt 1, zero artifacts. Other recorded replacement 48266073497 queued; 48240339359 success belongs to live separate receipt lease sess-20261209-1116-receipt-4c82 and was not taken over. Existing conditional proof acceptance unchanged. No fresh per-file verdict on assigned runs. Local lean and lake absent; direct git DNS fails. Used expected-head non-forced connector updates in place of pull --rebase, read latest branch before committing. Research only. No new registered source or proof verdict. Release this exact scope; formalize finite defect and dyadic history inequality when pinned toolchain is accessible. To advance H2, work on arithmetic constraints involving the same marks rather than another scalar-only refinement, since the sharp scalar extremizer rules that out.
