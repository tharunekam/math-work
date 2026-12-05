# Bounds on every essential prime's Fibonacci period, with simultaneous digit constraints

Suppose k distinct odd primes with prescribed forbidden residues form an inclusion-minimal congruence cover on either admissible A154258 parity grid. Let T_i be their true Fibonacci-state periods, d_i=T_i/gcd(T_i,6), and D=lcm_i T_i. Let w(m)=sum_q (q−1)v_q(m). Then, for every characteristic i,

1. d_i ≤ 2·3^(k−1).
2. w(d_i) ≤ 2k−1.
3. In fact there is a simultaneous Hall inequality for every chosen subset of the prime-power digits of d_i, as proved below. In particular, writing e=max_i v_q(d_i) and N(q,h)=#{i:v_q(d_i)≥h}, we have
   2N(q,h) ≥ 1+(q−1)(e−h+1) for every 1≤h≤e.

Consequently D divides 6 times the product over primes q≤2k of q^a(q), where a(q) is the smaller of floor((2k−1)/(q−1)) and floor(log_q(2·3^(k−1))). The exceptional base primes 2 and 3 are included by the leading 6. This gives log D=O(k log(2k)) by the elementary Chebyshev estimate and partial summation. The largest prime dividing D is at most max(3,2k). Every essential characteristic p divides some explicitly computable G_(6d)=gcd(F_(6d),F_(6d+1)−1), with w(d)≤2k−1 and d≤2·3^(k−1).

## A private row

Remove characteristic i. By minimality there is an admissible pair (s₀,t₀) covered only by i. Keep t=t₀ fixed and vary s through its class mod 6. This preserves the input parity and all index restrictions on the positive tail; periodicity extends the covering assertions to the whole phase parameter j in Z. For each characteristic ℓ the equality F_s+F_(t₀)²≡a_ℓ is a union of c_ℓ≤2 classes mod d_ℓ. Indeed the six-step Fibonacci state has exact period d_ℓ, independent of its start (the companion recurrence is invertible; (0,1) and its one-step translate form a basis). For fixed F_s, Cassini's equation gives at most two possible next-state coordinates. Exactly one class contains the private parameter j₀; it belongs to i. All other individual classes avoid j₀.

The one-dimensional gap lemma proved in translated-gaps/UniformRectangle.md implies that the complement of the k−1 other prime layers meets every interval of 3^(k−1) consecutive j. All survivors are in the c_i classes of i. Over a common multiple of the periods and of 3^(k−1), this implies 1/3^(k−1) ≤ c_i/d_i, proving the first bound (and d_i≤c_i·3^(k−1)).

## One-digit tests

Write j modulo L=lcm_ℓ d_ℓ by CRT, and write its q-primary component in base q for each q|L. A class modulo d_ℓ fixes precisely the first v_q(d_ℓ) digits at each prime q. For any chosen digit (q,h), 1≤h≤v_q(d_i), form q−1 test points by changing just this digit of j₀ to each other possible value. These are actual residues modulo L. The private class of i misses all tests. Any individual class avoiding j₀ can contain at most one of these tests, across all digits and values: at least one of its fixed digits disagrees with j₀, and this must be the sole changed digit of every test it contains. Both the coordinate and its new value are then determined.

For a nonempty subset U of the digits of d_i define I(U) to be those ℓ with v_q(d_ℓ)≥h for at least one (q,h) in U. Only classes with label in I(U) can hit a test. The private class is among their classes and misses every test. Therefore
```
1 + ∑_{(q,h)∈U} (q−1) ≤ ∑_{ℓ∈I(U)} c_ℓ ≤ 2 |I(U)|.
```
Taking all digits gives the weight bound (also trivial for d_i=1). Taking the upper digits h through e of one prime at a characteristic attaining e gives the asserted layered inequality. Different witnesses for different characteristics can occur on different ordinary rows, while the d_ℓ remain the same. It would require a separate argument to replace w(d_i) by w(lcm_ℓ d_ℓ) for this two-dimensional cover.

For a single squared-Fibonacci row the same proof uses sign-quotient state periods d′_i dividing d_i with d_i/d′_i≤2. Thus T_i divides 12d′_i; use a leading 12 instead of 6 in the universal multiple. The per-prime source restriction can be used during larger exhaustive classifications independently of prime magnitude.

The one-dimensional irredundant-cover weight bound also follows by extracting a minimal subcover retaining the private class and applying R. J. Simpson, *Regular coverings of the integers by arithmetic progressions*, Acta Arithmetica 45 (1985), 145–152, Theorem 2 and its first corollary. The direct digit proof gives the multi-threshold inequalities used here. https://matwbn.icm.edu.pl/ksiazki/aa/aa45/aa4524.pdf

These statements constrain congruence obstructions. They do not supply primality of any particular odd residual.
