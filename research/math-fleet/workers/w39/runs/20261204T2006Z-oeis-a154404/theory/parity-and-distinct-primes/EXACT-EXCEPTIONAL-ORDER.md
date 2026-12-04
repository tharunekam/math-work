# Exact exceptional growth exponent on all 110 residues

For the modulus M=17160990, on **each** of the 110 residue classes where the logarithmic leading coefficient vanishes, the average number of different odd prime summands in Hou–Zeng representations has order (log X)^β with β=log(12)/log(23)=0.7925087653…. The same order holds for indexed representations. The bounds hold on [X/2,X] for every sufficiently large X. On every such interval a positive proportion of the progression has at least c_r (log X)^β different prime summands.

On the separate 17933-bit zero-plus-four progression, the same argument gives a lower bound of order (log X)^0.957544… with the exact exponent given below. Both conclusions concern the actual prime summands of the registered problem.

## Many escaping Catalan rows when one odd prime blocks the zero shift

Let r mod N be any fixed progression of known parity, and let one Fibonacci index class have exactly one blocking prime p, meaning that p is the only prime divisor of gcd(r−F_s,N). Suppose p is odd. For every other prime q|N choose a low-digit congruence in t:
* q=2: take t even and positive, which makes C_t even.
* q=3: take t≡7 mod 9. Doubling 7 in base 3 causes a carry, and 3 does not divide t+1.
* q≥5: take t≡(q+1)/2 mod q. Doubling causes a carry and q does not divide t+1.

These requirements form one class A mod L with gcd(L,p)=1. For every t in that class the corresponding external q divide C_t by Kummer's carry theorem and C_t=binom(2t,t)/(t+1). Now form t from base-p digits 0,…,h, where h=(p−1)/2. Its central binomial coefficient and t+1 are both units at p. Hence C_t is a unit at p. It follows that r−F_s−C_t is a unit modulo N.

Among the integers t<p^m with these allowed digits, the number congruent to A mod L is
```
(h+1)^m/L + O_L((h+1)^m θ^m),   θ<1 .
```
If L=1 this is exact. Otherwise expand the congruence indicator in additive characters modulo L. Every nontrivial character at each digit position has normalized digit sum of absolute value ≤θ for one fixed θ<1. Multiplication by p^j is invertible modulo L, and the allowed digits 0 and 1 give different phases. There are finitely many characters, so the strict bound is uniform in j. Multiplying the m digit sums proves the formula. Taking p^m≤T<p^(m+1) gives at least c T^β_p different admissible positive rows below every sufficiently large T, where β_p=log((p+1)/2)/log p. This argument guarantees the nonzero residue required for the escape.

For these rows with t≤(log X)/(8 log 4), combine all Fibonacci indices in the fixed cell with X^(1/3)≤F_s≤X^(1/2). All sums F_s+C_t are distinct because the Fibonacci gaps exceed the entire chosen Catalan range. The fixed-modulus PNT on the translated dyadic intervals now gives mean at least c (log X)^β_p for different prime summands. To obtain the relative proportion, retain exactly a constant times (log X)^β_p rows (rounded down), use Lee's second-moment bound on their translates and apply Cauchy–Schwarz as in EXCEPTIONAL-CLASSES.md.

## Complete classification on the small modulus

The 720-index scan in order-cells.json finds a cell with p=23 as sole blocker for each of the 110 exceptional residues. For the other direction, since each index has at least one zero-shift blocker, any row with a unit cell must avoid divisibility by at least one prime q|M. The number of such rows up to T is O(T^β). For an odd q this follows from the carry count for B_t or B_(t+1) recorded in README.md. Among the finitely many possible q the largest exponent is β=log(12)/log(23), and the 2-adic exceptions contribute O(log T). The bounded-error fixed-modulus first moment in README.md yields the claimed upper estimate for indexed counts and hence also for distinct primes. Combining with the lower estimate determines the order on every class. This improves the initial log log X lower bound.

## The 17933-bit wheel at index 1986

For the least residue R and modulus N in the factored zero-plus-four receipt, exact integer arithmetic gives gcd(R−F_1986,N)=12315241. Trial division through its integer square root proves this number prime. The full Fibonacci period supplies the same singleton obstruction for every occurrence of this index class. Thus a positive proportion of that progression in every large dyadic interval has at least a constant times (log X)^γ distinct prime summands, for γ=log(6157621)/log(12315241)=0.9575442657…. The constants depend on the fixed wheel. This compressed modulus differs from the original 104340-bit one examined at the same Fibonacci index in target-height/fixed-index.mjs. None of these statements supplies a pointwise lower bound on every individual target.
