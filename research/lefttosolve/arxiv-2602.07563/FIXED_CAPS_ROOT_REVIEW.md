# Root review: fixed first-pole caps and a closing-surplus cap

Reviewed 2026-12-04 by the W24 owner. The three immutable manuscripts below contain ordinary mathematical proofs. They are not Lean proofs of the physical transform and are not official checker receipts.

## Scope and immutable inputs

1. BALANCED_FIXED_ASPECT_FIRST_POLE_CAP.md, d6e7cfb9033479b3d021e1e8cffc57985026e2e7: for every compact interval of tau=k/n in (0,1), a fixed first-pole cap works on m=n>k at every sufficiently large rank. In particular this includes 2k by 2k boards.
2. UNIFORM_NONSATURATED_FIRST_POLE_CAP.md, 9992d3f9a76e89c8fded8b7506fc6c3201fcaf32: for every epsilon>0, one positive cap radius works for every m>=n>=(1+epsilon)k and every rank. There is no further lower long-side bound or separation between the sides.
3. SMALL_SURPLUS_PROPORTIONAL_CAP.md, 3eda73b683935ae212e99dcabed965cbb2f6b1c0: absolute c,C,beta_*>0 give nonvanishing at m>=Ck, 0<beta=(n-k)/n<=beta_*, |1-u|<=c beta, |u|<1. Constants remain uniform when the integer surplus is one.

All three statements are narrower than the unrestricted arxiv-2602.07563 target. The whole physical disk at arbitrary comparable or saturated dimensions, and the nearly saturated transition beta << |1-u| << 1 at a linear longer-side bound, are not established by these manuscripts.

## Balanced fixed coupling

I read the complete balanced manuscript and checked the transfer against the already reviewed Mellin, sector, and two-ray saddle sources.

The positive dominating measure simultaneously bounds ordinary and distinguished normalized marked coordinates. Its elementary moments give K1<=Cw, integral(w)<=C(1+Y)exp(-Y), integral(w^2)<=C exp(-Y), and sup(Kw)<=C exp(-Y/2). In the last inequality the two directed lengths cannot both be positive, so K(a,b)<=R[(1-s_b)+r_b]; that upper bound has bounded second moment. The exceptional distinguished U atom contributes zero in the reverse direction and preserves all these estimates.

For any fixed coupling, the rooted-tree recursion A_next=kappa K exp(A) has the supersolution 1+D w when Y is sufficiently large. Iterating from zero first gives existence of its positive majorant, then the sharper A<=C_kappa w. This avoids assuming small coupling. Every tree with at least three vertices has an internal vertex of degree at least two; rooting there makes its summed contribution controlled by integral(exp(A)-1-A), hence by integral(w^2). The size-weighted activity bound permits one-site deletion and an analytic logarithm on an auxiliary activity disk of radius proportional to 1/zeta. Cauchy's inequality there bounds the logarithm's terms of order at least two by Ck zeta^2. No assertion about a positive or diagonal matrix metric is used.

I checked the exact marked dimer numerator: the expired-U mass is (exp(z)-1-dz)/(exp(y)-1-dy), and the live-U-and-V mass is its reflected counterpart. The leading integral is y exp(y); all mixed exponential terms integrate to O(exp(Re y)), and the remaining polynomial term is negligible after division. The quadratic error for linearizing all edges is O((1+Y)exp(-Y)). The two directed terms on each ordinary unordered pair give the coefficient alpha(k-1)(k-2)/k^2. Thus D=(d+alpha)y+O(1+(1+Y)/k) has the correct coefficient and error, including distinguished edges.

On compact tau intervals, d+alpha approaches the positive tau/(1-tau). Sector Cauchy estimates and the bounded-height argument control give the existing saddle hypotheses. The complete unnormalized integrand remains regular below the height where the tree logarithm is used; the real initial path has the required beta-cutoff damping. Large bounded t is handled by the saddle and bounded t by the previously proved Mellin profile, so there is no uncovered transition between those two ranges.

Verdict: PASS as an ordinary theorem in the stated cap.

## Uniform nonsaturated cap

I checked both different side-gap arguments, including their overlap and the final compactness reduction.

For the variable V rate chi, replacing Y by Y'=Re(chi y)>=Y+c g0 Y in the directed integrals changes the first moment to C(1+H_R)exp(-Y), H_R=R/(1+g0 R), while preserving the second moment. The exact marked dimer integral in the manuscript has the correct expiry and survival factors and leading term exp(-y)B_g(y). For small g0, the arbitrary-coupling tree bound gives
D=(d+alpha)B_g(y)+O(1+(1+H_R)/k).
Choosing the side-gap split sufficiently small and the minimum height large makes H_R dominate the error uniformly, including g0=0. The positive-real-part and Cauchy estimates follow on the smaller sector.

For the positive-gap regime, I checked the graph accounting rather than discarding all higher trees. Every nonstar tree has an internal edge whose two ends each carry a further nonempty branch; its integral is at most Ck R exp(-2Y). Restoring the omitted edges between leaves of a spanning star costs O(R exp(-Y)); exponential size weights pay the leaf-pair count. Distinguished-root contributions are O(exp(-Y)). Incoming-centered stars are smaller by a fixed extra exponential because integral(w_-^2) decays faster than exp(-Y).

In the surviving ordinary stars, dimers must be counted once in each outgoing orientation while stars with at least two leaves have a unique center. The expression (k-1) integral[(1+a_+)^(k-2)-1] therefore has the correct multiplicity for both cases. The conditional edge mean tends to exp(-chi z)/chi; its error is integrated against the early-U density, rather than bounded only in supremum norm. Exponentiation errors and tail completion give the displayed D_infinity integral. Its d term is exactly d/g, matching the one-label normalization. At t=0 its integrand is nonnegative, so D_infinity>=1. Compact parameter continuity gives the necessary strict positivity at small |t|/k.

The O((1+Y)/k) remainder is used only at heights through sqrt(k), which includes the saddle and incoming path. The global absolute bound controls the greater outgoing heights; positivity there is not assumed. The real-path cost from a complex V rate is exp(C g0^2 |t|^2/k), paid by the original initial-path damping.

For bounded t, a subsequence with positive gap satisfies the actual stated hypotheses of IMMIGRATION_FIRST_POLE_LIMIT.md: B lies in a compact positive interval and eta=1-n/m is bounded below. The remaining g0->0 subsequences use the regularized Mellin argument with P->infinity. The preceding full nonsaturated linear theorem covers the unbounded longer-side ratios, leaving a compact aspect set here. Each of the finitely many remaining ranks gives only finitely many integer boards on that compact set. Their positive simple first-pole residue supplies a further finite reduction of the cap radius. Thus the quantifier "every rank" is justified.

Verdict: PASS as an ordinary theorem in the stated cap.

## Surplus tending to zero

I checked the unbounded-rate dependence explicitly. Here chi0=(1-tau)/beta can diverge and alpha/chi0=O(tau), so constants must not be hidden in alpha or chi.

Orienting each tree edge charges its loss to its V endpoint. If h edges enter a label, its h-th moment costs C^(h+1) h!/chi0^h. Retaining one actual oriented edge and integrating its ordinary U source gives an additional exp(-Y)/chi0. For the distinguished source the V tail gives the same gain. Other incoming edges at the source involve its independent V coordinate under the positive dominating product measure, so no independence of the original marked coordinates is being assumed.

The factorial sum is correct: the number of labeled trees of degrees D_i is (l-2)!/product((D_i-1)!), and multiplication by product(D_i!) leaves (l-2)! product(D_i). The coefficient of (1-x)^(-2l) bounds the degree sum exponentially in l. Together with orientations, the retained-edge degree factor, and choosing the l-1 other sites, this gives a summable rooted activity of order (C tau)^(l-1) exp(-Y)/chi0. Thus the argument remains uniform as beta tends to zero.

The resulting saddle amplitude is bounded away from zero with constant scale, and the absolute V density cost depends on the relative perturbation t/k, not on chi0. For bounded t and beta->0, the displayed mean bounds make both the mark and price losses vanish at x=s/k: alpha times the price mean is O(tau s/chi0). The complex-rate replacement has product second moment 1+O(1/k), uniformly in chi0. Small-s regularization uses the exact complex unit mass and O(s) loss estimates, not a uniform additive o(1); the beta cutoff gives an integrable large-s tail. The Mellin limit is consequently 1.

The finite-rank adjustment may also use the already Lean-checked bound m>=18000 k^(3/2), with C>=18000 sqrt(K0) for ranks k<=K0, so it does not require a new finite computation.

Verdict: PASS as an ordinary theorem in the stated proportional cap.

## Independent review and verification limits

The balanced cap was independently passed by both other proof agents. The uniform nonsaturated cap was independently passed by the general Mellin agent. The small-surplus cap was independently passed by the balanced/square agent. Root independently read all three complete manuscripts and their cited analytic inputs.

These are mathematical manuscript reviews, not machine-checked universal proofs. No new official checker acceptance or upstream parent-problem submission is recorded. The pinned exact rate-identity replays and the separately Lean-checked ten reverse-barrier helper lemmas remain valid evidence for their own narrower scopes.

