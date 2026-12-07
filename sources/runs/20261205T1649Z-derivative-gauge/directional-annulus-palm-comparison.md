# Directional comparison of short intervals without a derivative hypothesis

Let μ be the full ordinary Euler totient-ratio law. Uniformly for x in a fixed compact subinterval of (0,1), every fixed A>0 and h=1/H→0,

    μ((x,x+h]) ≪_A [log² H/log log H] μ([x−4h,x−h]) + O_A(H^(−A)).

Indeed consider the prime band B=[xH/3,2xH/5]. Its total Bernoulli insertion odds Λ=Σ_B1/(p−1) satisfies Λ≍1/log H by the ordinary PNT, uniformly on the compact range of x. At any source X∈(x,x+h], inserting an absent band prime decreases the ratio by X/p, between (5/2)h and (3+o(1))h. Every resulting configuration lies in the displayed left annulus.

Put N=Σ_B B_p and K=ceil((A+2)log H/log log H). The usual Poisson-binomial estimate P(N≥K)≤(e E N/K)^K is O_A(H^(−A)), since E N≪1/log H. For a source with N≤K the unavailable odds are O(K/H)=o(Λ). Inserting each absent p multiplies its cylinder mass by precisely 1/(p−1); the identity for the full measure follows by conditioning on all other coordinates. Summing insertion pairs thus gives at least (Λ/2)[μ((x,x+h])−O_A(H^(−A))]. A resulting configuration has at most K+1 potential marked inverse choices, yielding the stated comparison.

In particular, finite left upper density at x forces every right increment to be O_x(h log² H/log log H), independently of whether either derivative exists. More generally the lower and upper one-sided local dimensions at every interior point satisfy

    lower dimension on the left ≤ lower dimension on the right,
    upper dimension on the left ≤ upper dimension on the right.

To obtain this, use the prior universal lower bound μ((x,x+h])≫h/(log H)^6 to absorb the additive error with A=3. Enlarge the left annulus to the half-window of width 4h and take logarithms; the multiplicative polylogarithmic loss is negligible in local dimension. These inequalities do not identify any finite positive common slope.

