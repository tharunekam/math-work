# Dense divisors of the joint denominator give a 2/7 threshold

Let a/b, H, m, c/d, q and t be as in [the exact peeling bound](rational-window-exact-peeling.md). In particular a/b is a fixed reduced rational in (0,1) which no squarefree Euler ratio attains, c/d=φ(m)/m and q=P⁺(d), t=d/q. For each fixed 0≤θ<2/7 and fixed C>0 there is ξ>0, depending on θ, such that

    H Pr(|c/d−a/b|≤C/H, t≤H^θ) ≪ H^(−ξ).

The finite-prefix probability uses independent marks with probabilities 1/p on the primes p≤H. This strengthens the preceding 1/4 threshold. It implies a necessary lower bound on the cofactor in the rational-window positive derivative test, using the existing full-law to prefix transfer. It does not evaluate the original derivative.

## One Euler ratio for the two denominator pieces

Write A=at, n=q−1, k=bc−atq, y=at+k and use

    h=gcd(c,n), v=n/h, j=gcd(c/h,φ(t)), D=φ(t)/j,
    Y=y/h, c₁=(Av+Y)/(bj), G=gcd(c₁,φ(v)),
    U=φ(v)/G, V=c₁/G, N=tv.

The reduced denominator after removing the primes of d from m is d₁=Dv, because φ(m/d)/(m/d)=c/φ(d). Thus d₁ divides the squarefree integer m/d and is coprime to d. In particular N is squarefree, and φ(N)=φ(t)φ(v). The identity

    b V φ(N) = D U (a N + Y)                                  (1)

holds exactly. Here k and Y are nonzero, |k|,|y|≪t and n≫H|k|/t. The letters U,V are positive integers; no cutoff on the number of prime factors is needed.

## Which dyads could carry probability mass?

Use dyadic intervals of factor two for t≈S, |k|≈K, n≈X, h≈h₀, j≈j₀, and G≈W/B where W=X/h₀. Write λ=XS/(HK), bounded below by a positive constant. All parameters have polynomial size in H; there are O((log H)^6) choices. Applying the two terms of [the progression bound](rational-window-second-progression.md) on these smaller bins, and counting O(S) values of t and O(K) signed k, gives respective upper bounds H^ε times

    H^(−1/2) S² K^(−1/2) λ^(−3/2) (h₀/S)^(1/2) (j₀/S),
    H^(−1/4) S^(1/2) K^(−1/4) λ^(−5/4) (h₀/S)^(1/4).

Indeed, h|y, j|φ(t) give H^ε possibilities per pair t,k. For each such pair the previous dyadic counts for G are B[W^(1/2)+W^(3/4)/j] up to H^ε. The weight per actual label is ≪H h²jG/(t²X³).

There is a further bound H^ε/(Bλ). Solvability of bj | Av+Y forces gcd(A,bj)≤gcd(A,Y)≤ab. Thus v ranges over O(1+W/j)=O(W/j) integers for fixed t,k,h,j; here W≫H/S²≫j throughout θ<2/7. Use G≪W/B and sum the same label weight.

For a power-saving conclusion, suppose there were a sequence of H increasing without bound with normalized mass at least H^(−o(1)). A dyad would have the same property. Pass to a subsequence so that the logs to base H of the dyadic parameters converge. Write s,κ,ρ,μ for the limiting exponents of S,K,S/h₀,S/j₀, respectively. They are nonnegative, s≤θ, and B,λ have limiting exponent zero by the last estimate. The second progression term has strictly negative exponent because s<2/7. The first therefore forces

    (κ+ρ)/2 + μ ≤ 2s−1/2.                                      (2)

In particular s≥1/4. Write M for the typical size of N on the dyad; its exponent is 1−s+κ+ρ, with N≈M. From (2), ρ≤4s−1 and μ+ρ≤4s−1. We have |Y|≤H^(ρ+o(1)), D≤H^(μ+o(1)), U≤H^o(1), and V≤H^(μ+o(1)), since c₁≪(t/j)v and φ(v)≫v/log log(3v).

## A divisor near the square root

Order the prime factors of N increasingly. Let e denote the product of an initial segment with e<√N, and p the next prime. If bVφ(e)/e ≠ aDU, the absolute difference is at least 1/e. By (1) it is at most

    bV (log₂ N)/p + DU|Y|/N.

Indeed the omitted factors of the Euler product change it by at most their reciprocal sum. The second term is o(1/e) uniformly for e≤√N, since μ+ρ≤4s−1<(1−s)/2 for s≤2/7. Thus p≤2 bV(log₂ N)e.

If equality bVφ(e)/e=aDU holds instead, the remaining Euler factors have relative loss |Y|/(aN). That loss is at least 1/p, so p≥aN/|Y|. As N≫Y², at most one prime could remain. Hence N=ep and Y=−ae. The exponents above give p≫t and |Y|=o(t) because ρ≤4s−1<s. Therefore p|v and t|e, contradicting |Y|=ae. This excludes equality unconditionally on the possibly nonnegligible dyads.

Set Δ=max(2,2bV log₂ N). The divisors of N contain an e in [√N/Δ,√N]. To see this, multiply the ordered primes until the product first reaches √N. The divisor list starts with 1. If the consecutive divisor ratios in a partial product are at most Δ and the next p is at most Δ times that product, merging the original list and its multiple by p preserves that property. This follows by viewing their two ranges on the log axis: either they overlap or their gap is at most log Δ. The first partial product to reach √N supplies the required divisor. Uniformly one can use an upper bound for Δ of exponent μ.

## Count those joint denominators

Choose an integer divisor e in [c√M/Δ,C′√M], using the common dyadic bounds (the letters c,C′ here are constants). Write N=e l. From (1),

    φ(e) divides DU(a e l+Y).

For fixed e,D,U,Y, the number of l is at most a constant times

    1 + M gcd(DU,φ(e)) gcd(e,Y) log log(3M)/e².                 (3)

When solvable, the progression gcd associated to ae divides Y and is at most a gcd(e,Y). We sum (3) with possible multiplicity for divisors e. Given N there are H^o(1) possible t|N and then v=N/t. For each Y≠0 and t there are O(1+K/|Y|) possible h because |hY−at|≈K. Each such h fixes q=hv+1, k=hY−at, c and the squarefree label.

For D≤Dmax and U≤Umax,
    
    ∑ gcd(DU,φ(e)) ≤ Dmax Umax τ(φ(e))²,

using gcd(xy,m)≤gcd(x,m)gcd(y,m). For 1≤|Y|≤Ymax, summing (1+K/|Y|) gcd(e,Y) costs H^o(1)(Ymax+K), by expanding over divisors of e. The additive term 1 of (3) obeys the same estimate. Since ∑_{e≥c√M/Δ}e^(−2)≪Δ/√M, the number of labels is at most

    H^o(1) √M Δ Dmax Umax (Ymax+K).

The limiting exponent is at most (1−s+κ+ρ)/2 + 2μ + max(κ,ρ). Each individual normalized weight is ≪ H h j/(S²X²B), of exponent at most −1+2s−2κ−ρ−μ. Combining these exponents and (2) gives

    −1/2 + 3s/2 − 3κ/2 − ρ/2 + μ + max(κ,ρ)
       ≤ −1/2 + 3s/2 − κ/2 + ρ/2 + μ
       ≤ −1 + 7s/2 − κ < 0.

This contradicts the chosen mass lower bound. Thus some uniform strictly positive power saving holds for each fixed θ<2/7. The endpoint is not included.

The divisor-density idea is related to the work of Anavi, Pollack and Pomerance on shifted divisor-function congruences; the prefix and resonance arguments above are given in full for the present parameters. The independent finite replay exercises (1), the single-progression divisibility and squarefree peeling directly.
