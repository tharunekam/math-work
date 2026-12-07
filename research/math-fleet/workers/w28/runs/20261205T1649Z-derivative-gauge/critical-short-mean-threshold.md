# A sharp mean-convergence threshold for the short-child envelope

For a squarefree m put R_m=φ(m)/m, q=P⁺(m), L=log m and h=log L. Take fixed α,β>0. For x<R_m put e=m(R_m−x), T=m/e and U_m(x)=(log m/log T+1/4)/(e(log T)²). Sum U_m(x) over all sufficiently large squarefree m satisfying both

    1 ≤ e ≤ exp(L/h^α),       |log(q/√m)| ≤ L/h^β.

The resulting nonnegative sum is locally integrable in x∈(0,1) if and only if α+β>1. In the convergent case it is integrable on the entire interval, hence finite almost everywhere. In the remaining case its integral is infinite on every nonempty open subinterval. Infinite integral alone gives no pointwise divergence conclusion.

## Integrating a single label

The permitted x lie between R_m−exp(L/h^α)/m and R_m−1/m. These are interior points for large m: squarefreeness gives φ(m)≥√(m/2) by comparison p−1≥√p for p≥3. Using dx=−de/m, as log T=(1+O(h^(−α)))L, the total integral per eligible m equals

    (5/4+O(h^(−α)))/(m L h^α).

Distinct labels can all be integrated by Tonelli's theorem. Restrictions on x can only decrease this upper bound; when R_m stays in a compact subinterval of the chosen integration interval they eventually leave it unchanged.

## Counting labels, with localization in x

In [M,2M], writing L₀=log M and h₀=log L₀, the number of eligible squarefree m under the largest-prime restriction is comparable to M/h₀^β. For the upper bound sum M/q (up to a fixed factor) over primes with log(q/√M) in [−2L₀/h₀^β,2L₀/h₀^β]. Each dyadic subinterval contributes O(1/L₀) to the reciprocal prime sum by the prime number theorem, and there are O(L₀/h₀^β) such subintervals.

For the lower bound take primes q between 2√M and √M exp(L₀/(2h₀^β)). Their reciprocal sum is at least c/h₀^β by the same dyadic argument and the lower prime number theorem estimate. For m=qA in [M,2M] one has A<q. Thus q is the unique largest prime, exceeds √m, and satisfies the stated upper bound. The intervals [M/q,2M/q] tend uniformly to infinity, and a positive fraction of the A are squarefree.

The lower bound continues to hold when R_m is restricted to any prescribed interior open interval J. Choose a fixed squarefree S with R_S in the interior of J: the Euler factors over primes larger than any prescribed cutoff can be combined to approximate any desired ratio, because their negative logarithms tend to zero and have divergent sum. Choose a smaller closed neighborhood of R_S inside J. Take A=S u, excluding from u all primes ≤K, where K exceeds all primes in S. The fraction of integers u obeying that finite exclusion in [Y,2Y] tends to ∏_(p≤K)(1−1/p), of order 1/log K. Among all integers u in this range the upper densities with a squared prime factor p>K or with Σ_(p>K,p|u)1/p exceeding a fixed δ>0 are O_δ(Σ_(p>K)1/p²). Indeed the squared-divisor count has error O(√Y) and the first moment count has error O(Σ_(p≤2Y)1/p)=o(Y). This upper density is O_δ(1/K). Choose δ small enough for the neighborhood, then K sufficiently large. A fixed positive fraction of u are thus squarefree and have R_u sufficiently close to 1; the elementary inequality 1−∏(1−1/p)≤Σ1/p suffices. Since q tends to infinity, R_m=R_S R_u(1−1/q) stays a fixed distance from the boundary of J. All counts are uniform as Y tends to infinity through the cofactor intervals.

## The threshold and the exceptional centres

Each dyadic interval of labels with M=2^t contributes between positive constant multiples of 1/(t(log t)^(α+β)) to the integral on J. Summing in t proves the criterion.

Even when this mean is finite there are exceptional centres of Hausdorff dimension one. For prescribed α,β choose γ>max(α,β,1), and repeat the construction in full-dimension-critical-short-parents.md with B(M)=(log M)²(log log M)^γ and Y=exp(log X/(log log X)^γ). The prime-pair average is now at least c/(log log X)^γ; the product with B/(log M)² is still bounded below. The proportion of good primes loses only powers of log X, the sibling separation and dimension estimates are unchanged since B(MX)/B(M) tends to 4. Along every selected short-child label, log e ≤ log Y+O(1) ≤ L/h^α, and log(q/√m)=(log(q/A))/2=O(log log m)≤L/h^β eventually. Hence these centres have divergent actual short-child potential in the stated envelope. They still violate the necessary finite-derivative cylinder separation, so this result leaves the registered pointwise derivative question open.
