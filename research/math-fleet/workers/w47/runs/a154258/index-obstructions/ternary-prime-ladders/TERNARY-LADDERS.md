# Exact ternary Fibonacci covering ladders

For every k≥1 there are k distinct odd primes and choices of forbidden residues for which the escaping squared-index phases j in the ACTUAL Fibonacci sequence F_(6j)² are exactly the multiples of 3^k. Thus the side 3^k in the one-dimensional translated escape lemma is sharp even for a fixed ordinary Fibonacci summand and the exact admissible even-input phase. The smallest strictly positive escape in this construction is j=3^k. In fact for infinitely many even n the first *prime* residual in the row s=4, t=6,12,18,… occurs at the precise index t=6·3^k.

A second ladder handles the odd multiples of three at the same time. For every k there is an explicit odd progression in which all residuals z−F_t² that can be odd primes require t divisible by 3^(k+1), apart from equality with one of the finitely many prescribed primes. It produces explicit unbounded odd integers z that have no representation as a prime plus *any* positive Fibonacci square, even allowing the prime 2. Every fixed odd ordinary Fibonacci summand F_s consequently has infinitely many even counterexamples n=z+F_s to the restricted A154258 row with that particular s. The original conjecture allows s to vary.

## Primitive ranks without a primitive-divisor theorem

For i=1,…,k put h=3^i and write F,L for the Fibonacci and Lucas sequences. The triple and discriminant identities give
```
C_i = F_(3h)/F_h = 5 F_h²−3,
D_i = L_(3h)/L_h = L_h²+3 = 5 F_h²−1.
```
These are odd integers exceeding one. The Fibonacci residues modulo 3 have period eight with zeros at multiples of four, so 3 does not divide F_h. Also 3 does not divide L_h, starting from L_3=4 and using the triple identity. Every prime p_i dividing C_i divides F_(3h) and is coprime to F_h. The Fibonacci rank of appearance divides every index with F_j=0 mod p_i (equivalently use gcd(F_a,F_b)=F_gcd(a,b)). Since 3h is a power of three, the rank is exactly 3h. Every prime q_i dividing D_i divides F_(6h)=F_(3h)L_(3h) and divides neither F_(3h) nor F_(2h)=F_hL_h. Indeed D_i is coprime to F_h and C_i, since D_i−C_i=2, and is coprime to L_h. Its rank is exactly 6h. These 2k primes are all distinct, and none is 2,3,5.

Over the splitting field in characteristic p≠2,5 put α,β for the roots of X²−X−1 and w=α/β. Its order is the rank of appearance because F_t=(α^t−β^t)/(α−β). Directly
```
5F_t² = (−1)^t (w^t+w^(−t)−2).
```
For a primitive cubic root u the trace u+u^(−1) is −1. For a primitive sixth root it is +1. If 3 divides t and its 3-adic valuation is i≤k, the order of w^t is 3 at p_i, and is 6 at q_i when t is odd. Hence 5F_t²=−3 mod p_i for even t at level i and 5F_t²=1 mod q_i for odd t there. Conversely at p_i for t=6j, the congruence 5F_t²=−3 forces w^t to be a nontrivial cube root (solve u²+u+1=0). It holds exactly when the 3-adic valuation of j is i−1. The k forbidden fibers therefore cut out precisely the complement of the multiples of 3^k.

For the exact first-prime assertion, choose even n with 5(n−F_4)=−3 modulo all p_i. Set t_0=6·3^k. Each p_i divides F_(t_0), so n−F_4−F_(t_0)² is in a reduced residue class modulo 2∏p_i. Dirichlet's theorem gives infinitely many primes there, equivalently infinitely many such n. Take n large enough that each of the finitely many covered earlier residuals exceeds its covering prime.

## Explicit integers with no prime plus Fibonacci square representation

Put m=3^(k+1). Write U=F_m/2=∏C_i and V=L_m/4=∏D_i. They are coprime and odd, with 5U²−4V²=1. Both are coprime to 5 by the product formulas. For k≥2 set U'=U/109, using C_2=5777=53·109; the factor 53 remains to cover the second p-layer. Choose the odd CRT class
```
5z≡−3 mod U',   5z≡1 mod V.
```
It has period 2U'V=F_m L_m/(4·109). As L_m≤(7/3)F_m for m≥4, this period is less than F_m²/4. Therefore one can take z in [F_m²/2,3F_m²/4]. For every t with F_t²≤z we have t<m. In fact F_(m−1)≤2F_m/3, so z−F_t²≥F_m²/18>2. Odd Fibonacci values thus give an even composite residual. An even Fibonacci value requires 3|t. Its valuation i is at most k and the corresponding covering prime divides z−F_t². For these t≤m−3 the lower bound improves to (1/2−1/9)F_m². All covering primes are at most D_k<5F_(m/3)² and F_m≥17F_(m/3). Thus the divisor is proper. Fibonacci values beyond m have squares exceeding z. The construction proves the claim for all k≥2, with explicit examples and elementary direct divisibility checks supplied for k≤6. At k=1 the combined two-prime congruences also give z=897.

## Quantitative density within explicit progressions

Alternatively use just one p_i and one q_i in each level, and set Q=2∏p_i q_i. In the odd reduced-shift progression defined by the two CRT formulas above for these primes, the relative upper density of z admitting ANY representation z=p+F_t² is at most
```
Q / (2 φ(Q) 3^(k+1) log φ),  where φ=(1+√5)/2 in the logarithm.
```
Indeed p=2 or p a prescribed covering prime yields only O_k(log X) exceptional integers below X. Every other prime requires t divisible by m. There are at most (log X)/(2m log φ)+O(1) such positive indices with F_t²≤X. For every one, the number of possible primes up to X in the required fixed class modulo Q is at most (1+o(1))X/(φ(Q)log X), by the prime number theorem in progressions, uniformly over the finitely many classes for fixed Q. For a nonreduced class the bound also holds, since the only primes then possible divide Q. Summing and dividing by X/Q proves the estimate. The rank of appearance divides p−1 or p+1: Frobenius either fixes w or sends it to its inverse. Hence p_i≥3^(i+1)−1 and q_i≥2·3^(i+1)−1, and Q/φ(Q) is bounded absolutely by a convergent product. The upper density within these progressions is O(3^(−k)).

Already k=1 uses just 17 and 19. The progression is z≡251 mod 646; its relative representable upper density is at most 646/(2·288·9·log φ)<0.260. At least 74% of this explicit progression thus fail the prime-plus-Fibonacci-square restriction.
