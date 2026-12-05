# Centered agreement spectra at individual divisors larger than the box

Let A,B⊂Z[i] each have n>0 elements, with 1≤N(a−b)≤X for every cross pair. Let ℘ be r split rational primes in [P,cP], c fixed, and assume that at least k distinct members of ℘ divide every cross norm. Either Gaussian prime above each p may divide a cross difference, in a pair-dependent way. We prove a size obstruction using all n² pairs rather than counting just the points near one pin. It reaches examples with individual generators much larger than √X and even gives a full-scale obstruction for one sparse high-agreement family.

## A polynomial supported only on primitive conductors

For each p write (p)=π_p conjugate(π_p) at the level of prime ideals, and put

    f_p(w)=1_{π_p|w}+1_{conjugate(π_p)|w}−2/p.

Call p a hit if it divides N(w). At any hit f_p≥a₀=1−2/P; at each miss f_p=−2/p. Choose an integer 1≤j≤k. If

    2j(r−k)/(P a₀ (k−j+1)) ≤ log(3/2),

then for every cross difference w the elementary symmetric polynomial of degree j satisfies

    e_j((f_p(w))_p) ≥ (1/2) a₀^j binom(k,j).

Indeed let H≥k be the number of hits and write x for the H positive hit values and z for the absolute miss values. Double-counting a positive t-subset by its deleted member gives t e_t(x)≥(H−t+1)a₀ e_{t−1}(x). Therefore e_{j−l}(x)/e_j(x) ≤[j/((k−j+1)a₀)]^l. Also e_l(z)≤[2(r−k)/P]^l/l!. The absolute total of the nonconstant-in-z terms divided by e_j(x) is at most exp(2j(r−k)/(P a₀(k−j+1)))−1 ≤1/2. Finally e_j(x)≥a₀^j binom(H,j).

Under pairing exp(2πi Re(w conjugate(ξ))), the Fourier expansion of f_p consists precisely of the nonzero characters of each of the two Gaussian ideals above p, with coefficient 1/p. The subtraction removes the constant. In the product indexed by a j-subset, every resulting frequency has prime support exactly that subset and a single definite orientation above each prime. This follows either by reduction at each distinct prime or by the Chinese remainder theorem on dual character groups. Its coefficient is exactly 1/d, where d is the product of its j rational primes. Every local character tuple gives a distinct frequency, including across different subsets or orientations. In Gaussian fraction coordinates each reduced denominator has norm exactly d, with conjugated orientation relative to the primal ideal.

## Spacing after sharing a divisor

Fix 0≤s≤j. Form groups indexed by all oriented products of s distinct primes in ℘. A group contains every frequency whose reduced denominator is divisible by its oriented product. Each degree-j frequency occurs in exactly binom(j,s) groups. Two frequencies in one group can be expressed with a common Gaussian denominator of norm ≤(cP)^(2j)/P^s: use the least common multiple, whose norm is the product of the two norms divided by the norm of their gcd. Their difference modulo the integer lattice, when nonzero, has Euclidean length ≥P^(s/2)/(cP)^j since every nonzero Gaussian integer has modulus at least 1. This also handles separation across the edge of a fundamental domain.

Both colors lie in individually centered squares of side 2√X. The ordinary two-dimensional large sieve and Cauchy–Schwarz give on each group a bound C [X+(cP)^(2j)/P^s] n for the sum of |S_A(ξ)S_B(ξ)|. The elementary dual sinc-square proof is recorded in blob 140d50276456fa8613abd86d950be40f22b99d28. Sum over the at most 2^s binom(r,s) groups, divide by their exact covering multiplicity, and use 1/d≤P^(−j). Summing the pointwise polynomial lower bound over A×B then gives

    n ≤ C · 2^s binom(r,s) [X+(cP)^(2j)/P^s]
        / [binom(j,s) P^j a₀^j binom(k,j)].

All estimates involve the largest norm of an individual least common multiple within one frequency group; no full-product period is involved.

## An explicit high-agreement family

Let k→∞, r=k², and choose ANY r split primes in [P,2P], P≥k⁴, whenever such an alphabet is chosen. Assume

    X ≥ P^[k(1+4/log k)].

Take j=k, L=ceil(3k/log k), s=k−L (for all sufficiently large k). The local sign condition holds since k(r−k)/P≤1/k, and a₀^k→1. We have (2P)^(2k)/P^s≤X: in base-P logarithms the left exponent is k+L+2k log 2/log P, at most k+(4k/log k) for large k. Let E=Σ_d 1/d over all k-element products d of primes in ℘. Then E≥binom(r,k)/(2P)^k. The preceding bound yields

    n/(X E) ≤ C · 2^(k+s) / binom(r−s,k−s) = o(1).

For the last estimate, binom(r−s,L) ≥ ((r−s)/L)^L and log((r−s)/L) ≥ (1−o(1))log k, whereas L≥3k/log k and 2^(k+s)≤4^k. The total scalar union of represented positive integers ≤X divisible by some d is ≥c X E/√log(2X), by taking represented cofactors coprime to ℘ as in blob 161e73cf1b2811be679919da16e57d217e35bafd. Here max d≤X for large k. Thus the varying-divisor union cannot certify an o(n/√log n) palette at polynomial height X in n. At the displayed lower cutoff every d satisfies log d/log X→1 and d≫√X, while k·2^k/r→∞.

For an alphabet growing so sparsely that log P/log k→∞, this family admits the same conclusion at ALL X≤n^C for any fixed C. Indeed if X is below the cutoff and a pair exists then X≥P^k. Packing for one pin and all 2^k orientations per product gives n≤9 (X/P^k)·2^k binom(k²,k). Its logarithm divided by log X is at most O(1/log k+log k/log P)=o(1), contrary to X≤n^C. Above the cutoff the two-color calculation applies. No distribution assumption on the occupied coordinate residues or on the shapes of the masks enters.

## An independent full-agreement endpoint

If every pair hits each prime dividing one fixed squarefree split d, there is a geometric estimate valid even for d≫√X. At p use the two split coordinates in F_p². Every point of the first local mask agrees in at least one coordinate with each point of the second. If one common coordinate strip contains both masks, retain its one shared Gaussian congruence. Otherwise assign each prime at which one color is a singleton to that color, keeping its ordinary congruence modulo p in BOTH integer coordinates. In the remaining case each mask has at least two points and the two masks consist of opposite pairs of corners of a rectangle: two points in one mask sharing a coordinate would force the opposite mask entirely into its strip, and then force both into it. Two points differing in both coordinates instead force the opposite mask into their two crossed corners; these two in turn force the original pair.

Let C,S_A,S_B,R be the products of primes in the respective four cases and t=ω(R). Each color is covered by at most 2^t Gaussian ideal cosets, by choosing its one of two base points at each rectangle prime. The first color's resulting ideal norm is C S_A² R² and the second's is C S_B² R². We may discard constraints on the other color at a singleton prime. The larger of the two norms is at least dR. A Gaussian ideal coset of norm h has at most (1+2√(X/h))²≤2+8X/h points in a disk of radius √X. Applying this to the more restricted color gives

    n ≤ 2^(t+1) + 8X/d,

since R≥2^t. If X≤n^C and n→∞ then 2^t≤2^ω(d)=n^o(1) uniformly: for fixed ε>0, 2^ω(d)≤C_ε d^ε by separating primes at 2^(1/ε), and d≤X for nonzero covered differences. Consequently n≪ X/d for every sufficiently large n at polynomial height, regardless of the individual divisor's size or the assignments of orientations across the pairs. The scalar leaf is R(X/d)≫ n/√log(2X).

The results concern the use of the indicated divisibility cover as a certificate. Extra geometric restrictions could remove scalar values from a realized palette. General values of r,k,P,X are not all covered. All arguments are ordinary mathematical proofs.
