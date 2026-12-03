# Independent review of the joint carry and valuation bound

**PASS for the universal ordinary proof, its constants, its sharpness scope, and the provenance of the displayed finite-height bounds. This is not a Lean verdict.**

The reviewed note is frozen at SHA256 `030e3e1fe91b521e6de77f264c6e7125b6d0b0823e3951893051f1ace570b95b`. I did not change its bytes or rerun the existing arithmetic scans.

## Endpoint encoding and exact generating functions

The padded convention is essential and correct. For a fixed ambient cube n<p^d, writing n=p^e*q with q a p-unit determines t=d−e. The pair (t,q) recovers the endpoint. The same q at different padded lengths therefore represents different endpoints, not duplicate counts. The cost inequality t+V_p(q)≤d−1 is equivalent to failed payment at the single term n and also forces e≥1. This gives the exact count S_p(d−1).

The carry interpretation follows directly from Legendre's formula: each difference floor(2n/p^k)−2floor(n/p^k) is the indicator that 2*(n mod p^k) reaches p^k. These are precisely the digit-block outgoing carries. A final outgoing carry is included; the following zero digit adds no further carry.

For odd p=2h+1, the first nonzero digit has h choices in each outgoing state. The later transition counts and weights are correct. Independently expanding the determinant gives (1−x)(1−hx−px²), while the numerator is hx(1−x)(1+2x). Their cancellation gives the claimed recurrence. For binary digits, the initial unit digit has cost two and each later digit cost one or two, giving x²/(1−x−x²). Canonical representations would multiply the padded series by (1−x); that alternative convention is not mistakenly used in the endpoint count.

Both recurrence growth bounds follow by induction from positive seed comparisons with lambda^m. The binary lower comparison starts at indices two and three. Thus the asserted Theta order for cumulative word counts does not require an unmentioned analytic singularity argument.

## Critical moment and complete-window transfer

Both coordinates of the displayed eigenvector identity check after substitution of lambda²=h*lambda+p. The constant mu=(p−lambda)/h lies in (0,1], so the all-ones vector is at most mu^(-1)*(1,mu). Nonnegative matrix multiplication gives the claimed moment from incoming carry state zero. For p=2 the row sum is exactly lambda, so the binary moment equality and mu=1 are correct. The bound on A_p(d,R) has exponent d+R−1, including the strict V<R threshold; R=0 is treated separately.

For the window-cost bound, a maximum-valuation term controls every other term through the nonzero offset difference. Their valuations sum to at most v_p(j!)+v_p((L−1−j)!), which is at most kappa=v_p((L−1)!). The two cases split correctly at e0. When e<e0, failed payment lies in A_p(d,kappa+e0−1). When e≥e0, the maximizing offset j is below p^e, so the exact block identity gives V_p(n)≥V_p(q). Its correction remains nonnegative even if 2j≥p^e; the proof does not drop that case.

For each fixed j, the padded word recovers e=d−t and then n=p^e*q+j. The resulting map is injective. Some words counted by S_p(d+kappa−1) may not be valid images, which only enlarges the upper bound. The union over L possible offsets is therefore legitimate. Substituting the moment and geometric-series estimates yields exactly the stated constant C_{p,L}; passing to the least strict ambient cube gives the extra factor lambda at arbitrary heights.

The exceptional prime cutoff p<L is correct because the checked governor transfer already pays p≥L. Widths one and two have no exceptional primes.

## Sharpness and the missing input

The exact single-term count gives Theta(X^sigma_p) at all heights by monotonicity between consecutive powers of p. At a prime attaining sigma_L, these endpoints are included in unrestricted window failures because the window contains n. This proves the raw B_L lower bound after excluding finitely many endpoints below L.

That same lower-bound subset is excluded by the requirement that n itself be a governor. The note correctly claims a matching order only for unrestricted B_L, an upper bound for the governor transfer error, and no such lower bound in the exact aligned progression. The sufficient governor-run growth condition follows from success count≥G_L−B_L; it remains an unproved input, not an endpoint construction.

## Finite-height provenance

The joint audit hash is `a323cdb2296a3c392c4f7ffb6d9a2796575b1b3d5788850e2c62138a616d1e02`, and its embedded script hash matches the actual file. I inspected the recurrence and digit-DP implementation and checked the stored local-bound identities, aggregate sums and caps for all four displayed heights. No endpoint or cube scan was repeated. The exact bound at 10^48 is the stated integer 122133941329012669158223386301334921831775, and all four displayed new ratios agree with the records. The previous-width-19 comparison values agree with the preserved independent old audit.

The exact exponent certificate hash is `6a44ff7858084c6782ccbbb4d9cc1b908d2a1019098240ca90c2493cf6a0f8ac`. Its sign coverage puts all p<17 below0.803 and p=17 above0.803, while every p<19 is below0.804. This binds the stated maximizing exponent to the root's independent exact algebraic certificate; decimal logarithms are diagnostics only. These numerical certificates bound failures and do not count governor runs or successful endpoints.
