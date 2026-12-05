# An asymptotic for actual prime witnesses on sparse index curves

Fix a residue a modulo m≥1 and a real-parameter definable set Z⊂ℝ² of dimension at most one in an o-minimal expansion of the real field. Indices s,t are integers at least 2, with at least one of Fₛ and Fₜ odd. Put u=Fₛ+Fₜ². Let A(X) count the **distinct** integers u≤X from index pairs in Z such that gcd(a−u,m)=1. Write R(X) for the number of integers n≤X, n≡a mod m, having at least one representation n=p+u from any admissible pair in Z and an odd prime p. All logarithms are natural.

Assume no unbounded rational affine tail in Z contains a compatible admissible pair in the positive index quadrant, using the criterion in the companion note. If A(X) is eventually positive, then

    R(X) ∼ X A(X) / (φ(m) log X).

Moreover the number of those n having two or more distinct prime summands in such representations is o(R(X)). If A(X) vanishes identically, every possible prime summand divides m and R(X)=O_Z,m(log(2X)). The statement permits several index pairs to yield the same shift and therefore the same prime.

## Counting shifts

Write L=log X and use exponential Fibonacci growth to place relevant indices in a square of side O(L). The companion lattice-direction argument gives O_Z(L^(2/3)) lattice points on the finite collection of monotone strictly convex or concave arcs. Incompatible affine tails contribute no compatible points beyond their bounded initial portions. Thus A(X)=O_Z(1+L^(2/3)). All admissible pairs in Z together, including the affine portions, have cardinality O_Z(1+L) up to this height.

For each fixed c∈(0,1), the number of distinct shifts in cX<u≤X is O_Z,c(1). In this annulus one must have Fₛ>cX/2 or Fₜ²>cX/2. Each of these conditions together with u≤X puts the corresponding index in a bounded list of integers tending to infinity with X. Since Z has dimension at most one, the first-coordinate values for which its vertical fibre is infinite form a finite set, by o-minimal dimension and one-variable finiteness. All finite vertical fibres have uniformly bounded cardinality. The same facts hold for the horizontal fibres. Thus each candidate growing index has only a bounded number of partners for all sufficiently large X. This argument also treats horizontal and vertical affine components directly. In particular A(cX)=A(X)+O_Z,c(1). If A(X) tends to infinity, then A(cX)/A(X) tends to one. If it is eventually a positive constant, the same conclusion holds.

## Counting the union of shifted primes

Count compatible shifts separately. Their first moment is the sum over u≤X of the odd-prime counts π(X−u;m,a−u). For fixed c∈(0,1) a lower bound restricts to u≤cX, applying the prime number theorem in reduced progressions at (1−c)X. An upper bound applies it at X to all u. There are finitely many residue classes modulo the fixed m. Since A(cX)/A(X)→1, letting c decrease to zero gives first moment asymptotic to X A(X)/(φ(m) log X).

For distinct compatible shifts u,v, their intersection up to X contains at most O(X σ(|u−v|)/(log X)²) distinct integers by the uniform classical upper-bound sieve for a pair of primes, with σ(h)=∏_(ℓ|h)(1+1/ℓ). An odd difference gives no intersection among the odd primes. Uniformly in 1≤h≤X, one has σ(h)≪log log(3X). Multiplying the factors from ℓ≤log X uses Mertens. The logarithm of the remaining product is at most ω(h)/log X=O(1). Hence all double intersections together are

    O(X A(X)² log log(3X)/(log X)²).

Dividing by the first moment gives O_m(A(X) log log(3X)/log X)=o(1). The first two Bonferroni inequalities now give the asserted asymptotic for the union. The same double-intersection bound counts the n arising from more than one compatible shift. Incompatible shifts contribute at most O_Z,m(log(2X)) additional inputs, since a prime witnessing such a shift must be one of the finitely many prime divisors of m. With A(X)≥1 this contribution is smaller than the asymptotic main term. For fixed n distinct shifts correspond bijectively to distinct prime summands.

## Polynomially related indices

Let P∈ℤ[t] have degree d≥2 and positive leading coefficient c. On the graph s=P(t), omit any of the finitely many initial terms failing the positive index condition. The shifts F_(P(t))+Fₜ² eventually increase strictly, and log(F_(P(t))+Fₜ²)∼c(log α)tᵈ, where α=(1+√5)/2. Admissibility and gcd compatibility are periodic in t: use any common multiple B of 3 and the Fibonacci pair period modulo m, taking that period to be 1 for m=1. Both t and P(t) have their residues fixed by t modulo B. Let δ be the fraction of the B residue classes for which the pair is admissible modulo 3 and the gcd is one. The finitely many early pairs do not affect δ. For δ>0,

    R(X) ∼ [δ / (φ(m)(c log α)^(1/d))] · X / (log X)^(1−1/d).

If δ=0, only prime divisors of m can contribute. On t=P(s) the same formula holds with 2c log α in the denominator and the compatibility test taken on the swapped graph. Strict monotonicity outside a finite initial set gives a unique restricted index pair for each sufficiently large shift. The bounded shifts contribute O(X/log X) represented values and are negligible whenever δ>0. Hence almost all represented n in either asymptotic have just one restricted triple (p,s,t).

For m=1 and P(t)=tᵈ, the admissibility fraction is 2/3. The constants for the two orientations are 2/[3(log α)^(1/d)] and 2/[3(2 log α)^(1/d)]. In particular the parabola s=t² yields an actual count asymptotic to 2X/(3√(log α)√(log X)). Other admissible Fibonacci index pairs may still represent the same integer outside this parabola.

The uniform prime-pair sieve is recorded in the proof of Lemma 17 of Ballot and Luca. The definable-curve decomposition and lattice estimate are detailed in the companion note. This is an asymptotic for a restricted set of representations, leaving the pointwise Sun conjecture open.

- C. Ballot and F. Luca, *On the sumset of the primes and a linear recurrence*, Acta Arithmetica 161 (2013), 33–46. https://doi.org/10.4064/aa161-1-3
- Tạ Lê Lợi, *Lecture 2: Some properties of o-minimal structures*. https://maths.anu.edu.au/files/CMAProc43_Loi1.pdf
