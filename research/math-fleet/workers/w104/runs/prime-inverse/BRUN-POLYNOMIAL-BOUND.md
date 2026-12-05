# A polynomial-loss lower bound in every large even dimension

Let Q=2ᵐ and use natural logarithms. For every sufficiently large integer m there are at least **Q/m⁴² distinct nonfixed reciprocal pairs** of Frobenius orbits of power permutations in dimension 2m with all the following properties.

* Output one at increment one has at least **6m+4 inputs** on both permutations.
* Each permutation has binary Hamming weight at least **m/2−5√(m log m)**.
* The signed rational height of the base exponent modulo Q−1 is greater than **√Q/m²² at every Frobenius rotation** of either member.
* Representatives of both members have signed torus height modulo Q+1 greater than **Q^(1/6)m⁶**.

Here signed height is the minimum max(i,j) over positive coprime i,j representing the residue as ±i/j. The result improves the [earlier Q^(1−o(1)) construction](RATIONAL-BASES-ALL-EVEN.md) by giving an explicit fixed polynomial loss in m. Its proof uses the same two Artin–Schreier covers and replaces unrestricted Möbius inversion on the torus by a lower-bound combinatorial sieve.

## A dimension-two sieve on the divisor covers

Put M=Q+1, N=Q²−1. For coprime odd positive a,b, both coprime to N, use the torus curve h(u)ᵃh(v)ᵇ=1 with h(u)=u+u⁻¹. For α,β dividing M let N_(α,β) count pairs with u an α-th power and v a β-th power on the circle. The [divisor-cover genus calculation](RATIONAL-BASES-ALL-EVEN.md) supplies the uniform estimate

    |N_(α,β)−M/(αβ)| ≤ E,     E=2(a+b)√Q.

For each circle pair attach a squarefree label: it is the product of the primes ℓ|M for which u or v is an ℓ-th power. Label one is exactly the event that both coordinates generate the circle. For a squarefree d|M, the count A_d of labels divisible by d satisfies

    A_d=M g(d)+r_d,     g(ℓ)=2/ℓ−1/ℓ²,     |r_d|≤3^ω(d) E,

where g is multiplicative. Indeed, at each prime the union indicator is the sum of the two individual power indicators minus their intersection. Expanding the product over ℓ|d gives 3^ω(d) signed divisor-cover counts, and their main terms factor.

We apply the lower-bound form of Brun’s combinatorial sieve. In its dimension-κ form, suppose the local product over w≤ℓ<z of (1−g(ℓ))⁻¹ is at most K(log z/log w)^κ. For s≥9κ+1 the lower bound is XV(z)[1−exp(9κ+1−s)K¹⁰] minus the sum of |r_d| for squarefree sieve divisors d≤zˢ. Here X is the main scale and V(z) is the product of 1−g(ℓ) over the sieved primes below z. We use the conclusion of [Kedlaya’s notes on Brun’s sieve, Theorem 2](https://kskedlaya.org/18.785/brun.pdf).

The dimension bound holds with κ=2 and K=1.01 after treating a fixed finite set of small primes exactly. In detail, by Mertens’ product asymptotic, there is an absolute w₀ so large that for z≥w≥w₀ the product over all w≤ℓ<z of (1−1/ℓ)⁻² is at most 1.01(log z/log w)². A subset of those primes satisfies the same bound. First remove all bad primes below w₀ by exact inclusion–exclusion. Write V₀ for the product of (1−1/ℓ)² over ℓ|M below w₀; it is bounded below by an absolute positive constant. For d supported on the remaining primes, the new main scale is X=MV₀ and its error is bounded by C₀3^ω(d)E, where C₀≤4^π(w₀) is absolute. For w<w₀ the required bound follows from the bound at w₀ because no remaining sieving prime lies below w₀. [Mertens’ product theorem](https://dms.umontreal.ca/~andrew/Courses/Chapter2.pdf#page=16).

Set z=m(log m)³, use s=20, and write y=z²⁰. The main coefficient is at least one half since exp(−1)·1.01¹⁰<1/2. The product V(z) is bounded below by a positive absolute constant times 1/(log z)², by comparison with the product over all primes. Moreover

    Σ_(d≤y) 3^ω(d) ≤ Σ_(d≤y) τ₃(d) ≤ y(1+log y)²,

by summing over ordered triples of factors. For

    T = ⌊√Q/[m²⁰(log m)⁶⁶]⌋,      1≤a,b≤T,

the total sieve error is O(Q/(log m)⁴), since y=m²⁰(log m)⁶⁰. This leaves ≫Q/(log m)² pairs free of bad primes below z. Finally remove each prime ℓ|M with ℓ≥z. Its individual bad count is at most 2M/ℓ+2E from the covers (ℓ,1),(1,ℓ). There are at most m+1 such primes. Their combined cost is O(Q/(log m)³+mE), which is o(Q/(log m)²). Consequently every eligible a,b≤T has ≫Q/(log m)² ordered pairs of full circle generators.

The [short-relation intersection bound](RATIONAL-BASES-ALL-EVEN.md) excludes at most 8TH³ pairs with signed torus height at most H. Taking H=Q^(1/6)m⁶ costs O(Q/[m²(log m)⁶⁶]). At least one primitive pair of greater height therefore remains for each a,b. It supplies base residue −a/b, the claimed 6m+4 identity inputs and the same height on the reciprocal representative.

## Counting reduced fractions and both weights

Let B=2N, δ=φ(B)/B and K₀=2^ω(B)=Q^o(1). The count C(y) of positive integers ≤y coprime to B is δy+O(K₀) by elementary inclusion–exclusion. Counting ordered, individually B-coprime a,b≤T with gcd(a,b)=1 by a second Möbius inversion gives

    Σ_(k≤T, gcd(k,B)=1) μ(k) C(T/k)²
      = δ²T² ∏_(ℓ prime, ℓ∤B)(1−1/ℓ²) + O(TK₀ log T + TK₀² + T).

The absolute sum of the main terms beyond T is O(T), and the displayed error follows by squaring the bound for C. The product is at least 1/ζ(2). Also δ≫1/log m: for primes ≤m² use Mertens’ product theorem, and the sum of reciprocals of prime divisors of B above m² is O(1/m). Thus the main term dominates the error Q^(1/2+o(1)) and the count is ≫Q/[m⁴⁰(log m)¹³⁴]. Distinct reduced fractions yield distinct residues because their cross products are below Q−1.

A binomial lower-tail bound shows that at most Q/m⁵⁰ binary m-bit words have weight below m/2−5√(m log m). Indeed Hoeffding’s exponent is −2(5√(m log m))²/m. Removing these base residues and their inverses costs at most 2Q/m⁵⁰. A rotation of signed base height at most √Q/m²² accounts for at most 2m(√Q/m²²)²=2Q/m⁴³ residues, by counting reduced representations and rotations. Reciprocal-fixed base orbits cost at most m·2^ω(Q−1), since they satisfy u²≡2ʲ modulo Q−1 for some j. These losses are negligible compared with the lower bound for distinct base residues above. Cyclic carry reduction from an ambient binary exponent to its base exponent cannot increase the number of ones.

The surviving residues give ≫Q/[m⁴¹(log m)¹³⁴] nonfixed reciprocal pairs after division by at most 2m for rotations and reciprocity. This exceeds Q/m⁴² for every sufficiently large m. The argument makes no numerical claim about the first applicable m.

The [finite checker](brun-check.mjs) independently enumerates the label-divisibility conditions, verifies all 58 signed intersection expansions and their precise divisor-cover error estimates, and checks the 294 underlying cover bounds across the same 20 small examples as the rational-base theorem. [Replay output](brun-output.jsonl).
