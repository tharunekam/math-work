# Joint distribution of the Fibonacci indices in Sun's prime representations

Fix a progression a modulo q. Let Q0 be a common period for the legal pairs of index residues and their Fibonacci values modulo q. The admissible phases are those with at least one odd Fibonacci value and gcd(a−F_s−F_t²,q)=1. Write h for their number. As in the full first-moment proof, set

    c = q h / (2 φ_E(q) Q0² (log φ)²),      φ=(1+√5)/2.

For every Jordan-measurable set D⊂[0,1]² and 0<d<e≤1, count original legal triples (p,s,t), with n=p+F_s+F_t², such that dX<n≤eX, n≡a mod q, and

    (log F_s / log n, log(F_t²) / log n) ∈ D.

The count divided by X log X converges to (e−d)c area(D)/q. The same limit holds when each (n,p) is counted only once if it has at least one witness in D. It also holds after requiring distinct witnesses for the retained shifts by the separation rule in the companion note.

## Proof first for a rectangle

Put L=log X. For fixed index intervals corresponding to a rectangle [u1,u2]×[v1,v2] with u2,v2<1, initially measure exponents with denominator L. Binet's formula gives (u2−u1)L/log φ+O(1) indices s and (v2−v1)L/(2 log φ)+O(1) indices t. Within each individual phase the two counts are their respective lengths divided by Q0, with errors O(1). Their product, summed over all admissible phases, equals h (u2−u1)(v2−v1)L²/(2Q0²(log φ)²)+O_q(L).

For every such pair with shift w=F_s+F_t², count primes in (dX−w,eX−w] in the residue a−w mod q. Uniformly over these index pairs w=O(X^η), where η=max(u2,v2)<1, so the fixed-modulus prime number theorem gives ((e−d)/φ_E(q)+o_q(1))X/L. This follows also by enclosing the interval between untranslated endpoints perturbed by O(X^η) and using the trivial count for the endpoint displacement. An inadmissible residue permits only prime divisors of q, giving O_q(L²) incidences in total. Excluding p=2 has the same error. Multiplying gives the claimed limit.

Edges at exponent one are reached by trimming strips of width ε. The stripped family has O(εL²+L) pairs and each contributes O(X/L) prime incidences, so its normalized upper mass is O(ε). The same strip bound at interior endpoints shows that replacing L by log n introduces no error in the limit: log n=L+O_d(1) throughout the interval. By inner and outer finite unions of rectangles, using the area-zero boundary, the statement follows for every Jordan-measurable D. Finally the already proved total excess of indexed over distinct incidences is O(X). The number lost in any subset is bounded by the same excess. Discarding the comparable axes and the initial two index edges costs O(X) as well.

## Primes in a power-sized interval

For fixed 0<α≤1 let B_α(n) count distinct legal odd prime summands in [n−n^α,n). For every fixed ε>0 smaller than α, both summands ≤n^(α−ε) imply their sum ≤n^α for sufficiently large n. Conversely that sum ≤n^α forces each summand ≤n^α. The square [0,α]² has area α²; squeezing and letting ε decrease to zero gives

    Σ_{dX<n≤eX, n≡a (mod q)} B_α(n) ∼ (e−d)c α² X log X / q

when c>0. The same statement permits both indices to exceed any prescribed o(log n) lower bounds through the same rectangle squeeze. The leading coefficient is unchanged if the prime interval is made open at either end, by the same squeeze. For every fixed 0<b<c α² the second-moment bound in the companion note gives positive lower natural density of inputs in this progression with B_α(n)>b log n. This follows on every dyadic interval by subtracting the contribution of the complementary set and applying Cauchy–Schwarz. For b>c α² the first moment gives positive lower density for B_α(n)<b log n.

In particular, a positive lower density of even integers have more than 0.89425 log n different legal primes within √n below the input. A positive lower density of odd integers have more than 0.90875 log n there. Both conclusions allow both Fibonacci indices to grow at least as √log n. The only numerical input beyond the prior proof is division of the two exact certified high thresholds by four.

For a legal triple sampled uniformly from a fixed large dyadic block and a class with h>0, the two normalized Fibonacci exponents therefore converge jointly to independent uniform [0,1] variables. The exponent of n−p converges to their maximum because max(F_s,F_t²) ≤ n−p ≤ 2 max(F_s,F_t²). Its limiting distribution function is α² and its limiting mean is 2/3. All these assertions concern the distribution over incidences; the universal individual-input conjecture is still open.

The finite arithmetic and the second-moment literature source are in [positive-density-distinct-primes.md](positive-density-distinct-primes.md).

At X=250,000,000 the dyadic block has 1,074,014,160 distinct legal input/prime incidences in the square-root window and 4,465,274,421 over the full prime range. The finite comparison includes six cutoffs and four exact rational powers. Run `node check-power-windows.cjs` to reproduce it. At X=10,000 a separate direct sieve tests each input and each distinct shift separately.
