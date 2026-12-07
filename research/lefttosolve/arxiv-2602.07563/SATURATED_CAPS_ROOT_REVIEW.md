# Root review: saturated fixed pole cap and negative tube

2026-12-04. Root independently read the entire two manuscripts and checked their exact physical normalizations and deletion arguments. Both other proof agents independently passed both sources.

## A fixed pole cap at every positive aspect surplus

Source SATURATED_FIXED_FIRST_POLE_CAP.md, 529454c9623968a39bb0fefd2751a1daae1fd5f9, proves: for each epsilon>0, one c_epsilon>0 works in |u|<1, |1-u|<=c_epsilon for every n=k and m>=(1+epsilon)k, including all ranks. It does not cover m=k.

The conditional minimum law is exact: U and V rates sum to one, and integration by parts after the q=1-k/m exponential tilt gives the receiver mark. Independent Poisson thinning gives its exact maximum proposal distribution. The identity q^k F/H0=E product W_j is holomorphic on the physical disk, where each realized mark has modulus at most one. No first-order Taylor bound is imposed on an arbitrarily large receiver gap.

I checked the high/low split at the level of the actual random input records. A high donor's support contains its own anchor and receivers of proposals strictly above H; its size is bounded by 1+Poisson(tau X), with no factor H. Any covered receiver's full mark is determined by high proposals and its own actual height. If the receiver itself is high but all proposals lie below its height, both the high-only and full marks equal one. The independent low lists query every candidate donor, including discarded candidates, so their supports contain every height needed for evaluation.

A low selected anchor covered by a high support is forbidden. This constraint is internal to one overlap component. A low list querying a high donor intersects that donor's high record, and every high receiver mark has its own height or its high anchor within the same component. Thus all remaining dependencies factor exactly across disjoint unions of realized supports. The provisional low heights integrate independently; the positive prefactor (1-p)^k and high odds restore the full height law.

The activity bound discards only full high marks, using modulus at most one, and charges the near-one error eta=(1+H)|delta| only to selected low outputs. Independence of the support records then supplies product absolute bounds. Label symmetry gives the anchored mass bound by E[|S|exp(2a|S|)]. Choosing a before H makes the high support moment finite uniformly, and then its high probability can be made small; choosing delta afterwards handles the low support moment.

In the connected-support argument, each child has one extra exp(a|S|) union-size weight and at most exp(a|S|) for its descendants. The assumed exp(2a|S|) bound therefore pays both. The sum over neighboring children is b_*|R|, and its unordered forest exponential is at most exp(a|R|). Rooting a connected collection through a specified site, allowing repeated fresh records only in the positive majorant, bounds the exact polymer mass by b_*. The strict 1-exp(-a) deletion margin then proves nonvanishing for every finite rank. Constants depend only on epsilon.

Root reran check_saturated_poisson_maximum.py exactly: 225 rational receiver-law versus original-queue identities, 112 continuous coincident-rate integrations and 2356 deterministic support factorizations all passed. The general theorem is proved by the manuscript; these replays check its exact finite identities and collision handling.

Verdict: PASS as ordinary mathematics.

## Negative-real tube including the square

Source SATURATED_NEGATIVE_REAL_TUBE.md, ab650166fdc7c0c903aee17bc5f3444034a0338d, proves |u+A|<=10^(-5)A for every 0<A<=1/8 on every saturated rectangle, including square boards. The existing origin disk joins these disks into a uniform neighborhood of [-1/8,0].

The final infinite horizon is integrated out exactly, leaving endpoint masses that sum to one. Each fixed endpoint simply adds its nonnegative occupancy interval to the background. This is the correct closed induction family; arbitrary frozen horizon fields are not assumed to satisfy the needed endpoint bound.

I checked the partial fraction identity for the inverse reference rate and the exact cancellation l(1-b_l)/q_l<=A. The median quantile estimate uses b_(j_*-1)<1/2 only when the early endpoint set is nonempty. Its first reciprocal term sums to at most A; the harmonic term is bounded by A[1+log(D0/(d+J))]. The quantile lower bound on d+J then gives A[2+log(1/v)]. The resulting weighted phase second moment is finite. Late endpoints pay their own decreasing modulus, which is essential.

Root ran exact rational bounds for all scalar margins: the early weighted phase term is below .47, the late term below .28, the resulting normalizer exceeds .85 of its absolute reference mass, and the tail domination is below 5/4. The independent-reciprocal error is below .19. These checks use rational exponential intervals, not floating-point comparisons.

Sequential conditioning on distinct endpoints keeps the remaining partition in the same background family, so the factorial occupancy moments have the stated geometric bound. The finite Newton expansion of 1/(Q+1+N) is exact for integer N; all degrees beyond the number of labels vanish. It yields T=1-g and the positive-center disk with relative radius E/Q0. For Q0>=4/5 the logarithmic loss is strictly below (5/4)/Q0 and the argument-to-loss ratio below .43; root checked these inequalities by rational algebra after squaring the positive square-root comparison. The new-size marginal bound and the smaller-size conditioned bounds are used in the correct order, closing the simultaneous induction without circular conditioning.

The physical prefactors K_k and q_l are nonzero in the stated complex neighborhoods. The origin disk supplies the final finite cover up to zero. Verdict: PASS as ordinary mathematics.

Neither result is a complete original-problem proof or a Lean/official checker acceptance. The normalized residual Gaussian note, if archived separately, is not needed for either theorem.

