# A sufficient total of 626m for every forbidden palette

For every integer m≥3 and c≥626m there is an exact c-edge-coloring of the countably infinite complete graph with no infinite induced complete subgraph using exactly m colors. The [all-total range](balanced-range-1564.md) already covers m≤1564. For larger m we refine the [occupied-label argument](occupancy-800.md) in both its finite and uniform estimates.

## Uniformity of the finite calculation

Let T(n)=n(n−1)/2, let S≥58 and r=ceil(S/2). In each of four roles independently permute seven slots per label on q labels. Use M=6q+60 positions. A dense r-tuple of positions occupies at most S labels altogether. Write (b)ₙ=b(b−1)…(b−n+1) and A(X)=(1+X)⁷−1. A single role has C(q,k)[Xʳ]A(X)ᵏ sets of r slots occupying exactly k labels. This is the coefficient identity in the preceding proof.

For 58≤S≤4095 choose q₀ to be the largest integer such that T(4q₀−1)+2<626(T(S−2)+3). We verify q₀≥334 and q₀≥4r throughout. The least q₀ is at least 334, so M≤7q. For each composition of the total occupancy u=k₁+…+k₄≤S, bound C(M,r) by Mʳ/r!. The q-dependent part of the resulting expected count is proportional to

    M^r ∏ᵢ (q)_(kᵢ) / (7q)ᵣ⁴.

For real q≥q₀ its logarithmic derivative is at most r/q+u/(q−r)−4r/q. The last term bounds the denominator contribution since 7/(7q−j)≥1/q. The expression is negative because u≤2r and q≥4r. Thus every required term is bounded by its value at q₀, uniformly for all q≥q₀.

At this fixed q₀ put P=2187S, Q=14197(4q₀−S) and y=P/Q. Then 0<y<1. Weight the occupied labels by y and use 1≤y^(u−S) for u≤S. Extending the weighted sum over all occupancies gives the bound

    D ≤ (6q₀+60)^r (r!)³ y^(−S)
        ([X^r](1+yA(X))^q₀)⁴ / (7q₀)ᵣ⁴

on the expected number of dense tuples. This order of operations uses monotonicity only on the original terms with u≤S.

Define Hₙ=n!Qⁿ[Xⁿ](1+yA(X))^q₀. Its constant term is one. Differentiating the polynomial power gives the integer recurrence

    Hₙ = P Σ ((q₀+1)j−n) C(7,j) (n−1)_(j−1) Q^(j−1) H_(n−j),

summed over 1≤j≤min(7,n). The exact rational bound reduces to

    (6q₀+60)^r Hᵣ⁴ / [P^S r! (7q₀)ᵣ⁴ Q^(4r−S)].

The [verifier](uniform-626.mjs) evaluates this rational for all 4,038 integers S from 58 through 4095 and checks D<1 in every case. The recurrence is also tested against direct expansion at small degrees. A second expansion as a binomial mixture of (1+X)^(7i) checks six full coefficients, including the maximizing case S=58. The [arithmetic record](uniform-626.json) gives the largest upper bound rounded upwards to millionths.

## Large support sizes

For S≥4096 use q₀=ceil(25S/4) and t=q/S≥25/4. Put R=4001/8000 and d=6003/1000. Then r/S≤R and M/q≤d. Take x=1/3, A=A(x), y=1/(4tA). The four-role bound of the preceding proof still applies. Concavity of log on [0,r] gives

    log(1−j/(7q)) ≥ (j/r) log(1−r/(7q)).

Summing for j=0,…,r−1 gives (7q)ᵣ≥[(7q)(7q−r)]^(r/2). Also log(1+z)≤z−z²/2+z³/3 for z≥0, by differentiation. At z=1/(4t), the factor (1+yA)^(4q) is at most exp(S−S/(8t)+S/(48t²)). Using r!≤e√r(r/e)ʳ as before yields

    D ≤ e³ r^(3/2) B^(S/2),
    B = B₀(t) exp(−1/(4t)+1/(24t²)),
    B₀(t) = 16 A² d R³ / [e x⁴ ·49· (7−R/t)² t].

In passing from the exponent r to S/2 the factor being raised is d t R³/[e³ x⁴ (7t)²(7t−R)²]<1, since t≥25/4, R<1, d<7 and 7t−R≥6t.

The rational comparisons in the verifier give B<99/100. On each of the intervals [25/4,63/10] and [63/10,13/2], let a,b be the two endpoints. Bound B₀(t) from above at a using e>2718/1000. Bound the magnitude of the exponential correction below by δ=1/(4b)−1/(24a²)>0, using exp(δ)≥1+δ+δ²/2. For t≥13/2, B₀(13/2)<99/100 by itself. Now n=floor(S/140)≥29. Since (100/99)^70>2, we have B^(S/2)<2^(−n). Also e³r^(3/2)<27S²<27·140²(n+1)²<2^n. The last inequality holds at n=29 and persists since (n+2)²<2(n+1)². This proves D<1.

The integer bound 4ceil(25S/4)−1≤25S+2 gives T(4q₀−1)+2<626(T(S−2)+3) throughout the large range. Multiplying the sufficient inequality by two leaves the polynomial 626((S−2)(S−3)+6)−4−(25S+2)², which is positive at S=4096 and has positive first and second differences thereafter.

## Completing the coloring

Both ranges have q≥334, M/q≤6.18 and 6/(7q−1)≤43/(50q). The expected number of position pairs sharing a recolored cross edge is at most 2(6.18)²(43/50)²<57. The dense-tuple estimate gives fewer than one further expected obstruction. Some sample has at most 57 obstructions altogether. Arbitrary deletion down from M−57=6q+3 supports then permits every smaller support count as well.

For m≥1565 let k be least with T(k)≥m and set S=k+1≥58. The triangular-plus-one and triangular-plus-two targets already have every larger total. In the remaining cases m≥T(S−2)+3. For c≥626m, the least order n with T(n)≥c−h and the parity required by the [tail and palette argument](occupancy-800.md) is at least 4q₀. Take q=floor(n/4). The needed support count is (T(n)−(c−h))/2≤(3n−6)/2≤6q+3. The construction therefore realizes c and excludes m in every infinite subset.

Run `node uniform-626.mjs` to reproduce the finite and rational checks. The paired coloring, local exclusion argument and color shifts are those of the preceding proofs. The improvements here are the uniform comparison in q, the exact occupied-slot calculation at q₀ and the stronger large-order bounds. Native Lean formalization is pending.
