# Charges on cyclotomic factors of the binary component of a unitary perfect number

Let n be a positive even unitary perfect integer, a=v₂(n)>0, and let
```
R = Σ_{p odd, v_p(n)≥2} v_p(n).
```
For odd a, **τ(a)≤R+1**, strengthened to **τ(a)≤R when 3 is repeated**. For even a write a=2^t m with m odd and t≥1. If m=∏q_i^b_i>1 and k is its number of prime factors without multiplicity, then
```
R ≥ τ(m) − ∏b_i − 1 + 1_{k even} ∏(b_i−1).
```
In particular Ω(m)≤R whenever k≥2. For k=2 the stronger assertion is R≥b₁b₂+1. These are restrictions on the binary exponent in terms of repeated odd prime multiplicities. They impose no a priori bound on the prime bases. The proofs use no prime-search catalogue.

## Disjoint allocation even when the binary component is not squarefree

For odd or even a write a=2^t m with m odd, t≥0 and B=2^(2^t). The binary factor U=2^a+1 is the product of C_d=Φ_(2d)(B) over d|m. Call a prime ordinary if it is odd and divides n exactly once. For each d start S_d with the **ordinary** prime divisors of C_d. From an ordinary p in S_d descend to every ordinary prime divisor of p+1. By ∏_(p^e∥n)(p^e+1)=2n, each ordinary prime is supplied with multiplicity one by exactly one numerator factor, and every ordinary child is smaller than its ordinary parent. Thus all S_d are pairwise disjoint. An ordinary divisor of U belongs to exactly one C_d; repeated prime divisors of U may be shared by several C_d.

For each d charge the sum of the multiplicities of all repeated odd primes in C_d and in ∏_(p∈S_d)(p+1). The total of the charges is ≤R: the first terms partition the contribution from U and the second terms use disjoint ordinary numerators. Numerators belonging to repeated odd primes and unrelated ordinary components may supply the unused capacity. A part is **free** when its charge is zero. In that case C_d is a product of distinct ordinary roots and every odd factor of every p+1 from the part is an ordinary child in S_d. There are no other denominators left after cancellation:
```
W_d=∏_(p∈S_d)(1+1/p) = 2^K_d/C_d,    K_d=Σ_(p∈S_d)v₂(p+1).
```
Every such part is nonempty, and any product of disjoint ordinary-part weights is <2 because the full unitary ratio equals 2 and the binary component contributes >1. The factor allocation is an extension of the [W154 repeated-53 argument](CYCLOTOMIC-SUPPLIERS.md). The unique ordinary supplier and Mersenne-path method for squarefree odd part already appear in S. W. Graham's 1989 proof. [Graham, §§2–4](https://www.fq.math.ca/Scanned/27-4/graham.pdf)

## Normalized cyclotomic factors and the least terminal

For d>1 put r=rad(d), s=d/r, X=B^s and H=C_d/B^φ(d). Möbius inversion gives
```
H=∏_(c|r)(1+X^(−c))^μ(r/c).
```
Writing ε=1/[X(X²−1)], the product of the factors with c≥3 lies in [1−ε,(1−ε)^−1]. Indeed its logarithm has absolute value at most Σ_(c odd≥3)X^−c=ε, and exp(ε)≤1/(1−ε). At odd support size ω(d), the first term is (1+1/X)^−1. At even support size it is (1+1/X). If the part is free, W_d H=2^K_d/B^φ(d) is an integral power of two (its exponent can be negative).

Suppose X≥4 and ω(d) is odd. Then 1/2<H<1 because (X+1)ε<1. Hence W_d H=1. In particular
```
W_d ≤ (1+1/X)/(1−ε) < X/(X−1),
1−1/W_d = 1−H ≥ [1−1/(X(X−1))]/(X+1).
```
The strict comparison uses ε<X^−2. Every prime in S_d exceeds X−1, since its weight 1+1/p is ≤W_d. As X is even, every such odd prime exceeds X.

Choose one ordinary child of each nonterminal prime. Uniqueness of the supplier partitions the part into decreasing disjoint paths, one per terminal. Every terminal is a prime 2^v−1 with prime exponent v (there are no other odd factors in its numerator). As all primes exceed X≥4, all these exponents are odd. If a vertex b supplies a child c, then b+1≥2c, so b−1≥2(c−1). The sum of 1/(p+1) along a path terminating at z is strictly less than 2/(z−1). If u is the least exponent of a terminal, the others, in increasing order, have exponents at least u+2,u+4,…. Consequently
```
1−1/W_d ≤ Σ_(p∈S_d)1/(p+1) < 8/[3(2^u−2)].
```
For X≥8 the lower estimate for the gap is at least 55/[56(X+1)]. It follows that X<2^u<2+(448/165)(X+1)<4X. Since X is a power of two, u=log₂X+1. For X=4 the lower estimate is 11/[12(X+1)]; hence 4<2^u<2+(32/11)·5<17, and u odd again implies u=3. Thus a free odd-support part with X≥4 forces the specific terminal
```
2^(2^t s+1)−1.
```
This proves the needed general case of the [prime-power least-terminal argument](MERSENNE-TERMINAL.md).

For X≥4 and ω(d) even, d>1, the same tail estimate gives 1<H≤(1+1/X)/(1−ε)≤(5/4)/(1−1/60)<4/3. Thus a free part satisfies W_d H=2, so W_d>3/2. Two such parts cannot coexist because their weight product would exceed 2. No estimate in this paragraph is applied at X=2.

## Odd binary valuation

Here t=0, B=2 and C₁=3. Any free part S_d with d>1 omits 3. If 3 is ordinary it is already supplied by C₁; if it is repeated it cannot be ordinary. All primes in the free part are 1 mod 3, because another residue class would make 3 a factor of its successor p+1, which would have to be ordinary inside the same part. Since every odd factor of p+1 in the part is therefore 1 mod 3, the exponent v₂(p+1) is odd for every p∈S_d.

Every root p|C_d satisfies (2^((a+1)/2))²≡−2 mod p. The standard supplementary laws of quadratic reciprocity give p≡1 or 3 mod 8. The second option would give v₂(p+1)=2. Hence **every root of a free part at d>1 is 1 mod 8**, and C_d≡1 mod 8. If d>1 is squarefree, the unnormalized Möbius product ∏_(e|d)(1+2^e)^μ(d/e) is 3^μ(d)≡3 mod 8, since e>1 is odd and each factor is a unit modulo 8. Thus all nontrivial squarefree parts are charged. This handles X=2 separately, including both support parities.

For non-squarefree d, s=d/rad(d) is odd and at least 3, so X=2^s≥8. An odd-support free part would have a Mersenne terminal of exponent s+1, an even integer ≥4. This is impossible.

There is also an absolute bound on the product of any free component omitting 3. Along a selected path with terminal z=2^u−1 its ith ancestor is at least 2^i(z−1)+1. The product along the whole path is strictly less than
```
∏_(i≥0) [2^i(z−1)+2]/[2^i(z−1)+1] = (z+1)/(z−1) = 1/(1−2^(1−u)).
```
The finite partial products telescope. All exponents u are distinct and odd ≥3, and Σ_(u≥3 odd)2^(1−u)=1/3. Since the part is finite, the product of the lower denominators is at least one minus their sum and is strictly greater than 2/3. Thus W_d<3/2. This is Graham's path-product bound (Lemma 2), applied inside an individual part. It rules out every even-support non-squarefree free part at d>1, which would instead require W_d>3/2. Consequently **each d>1 is charged**. If 3 is ordinary, S₁={3} and its charge is zero because 3+1=4. If 3 is repeated, C₁=3 already contributes one. We have proved the stronger inequality
```
R ≥ τ(a)−1 + 1_{v₃(n)>1}.
```

## Even binary valuation

Now B≥4. Each free odd-support d>1 forces a terminal of exponent 2^t s+1. The same prime cannot belong to two distinct parts. At most one such d is free for each s. If d has prime-exponent vector e_i, its corresponding s has exponents max(0,e_i−1), so there are ∏b_i possible s when m>1. If k is even, the ∏(b_i−1) choices where every exponent of s is positive force d to have all k prime factors and hence even support. They cannot represent an odd-support part.

A free even-support d>1 must contain the ordinary terminal 3 by the path-product bound; in particular at most one can be free. If d=1 is itself free it has W₁=2^K/(B+1) with 1≤W₁<2. The unique possible numerator is 2B, hence W₁≥8/5, incompatible with a second free weight >3/2. Thus d=1 and all even-support d>1 together contribute at most one free part. Subtracting the resulting upper bound on free indices from τ(m) proves the displayed estimate. For k≥2 one has τ(m)−∏b_i−1≥Σb_i by expanding ∏(1+b_i). For k=2 the parity correction yields b₁b₂+1.

## Descent from any complete set of free divisor parts

For any v|m, suppose **all** d|v are free. Their weights multiply to
```
∏_(d|v)W_d = 2^K / (B^v+1).
```
The left side is ≥1 and <2. The only possible dyadic numerator is 2B^v. The integer
```
n_v = B^v · ∏_(d|v) ∏_(p∈S_d) p
```
therefore has unitary ratio (1+B^−v)∏_(d|v)W_d=2. Its odd part is squarefree. Graham's full classification gives exactly the following possibilities for this derived integer: 6 with 2^t v=1, 60 with 2^t v=2, or 87360 with 2^t v=6. This applies to the derived n_v even when the ambient n contains repeated odd primes. Consequently every divisor v of m with 2^t v outside {1,2,6} has at least one charged index d|v. This is a simultaneous restriction on the placement of the charges, in addition to the cardinality bounds. It uses Graham's theorem, not a new classification of the squarefree case. [Graham's theorem](https://doi.org/10.1080/00150517.1989.12429544)

In particular, when R=0 every divisor ideal is free, so the only ambient possibilities are the three already classified by Graham. At a=2 and v=1 the root 5 supplies 3, giving 60. The only further prime-base extension of this case has v=3 and a=6: the new factor is 13, which supplies 7, giving 87360. At v=9 the factor C₉=4033 contains 37, which would supply 19 and then the already supplied 5. At a=1 the single ordinary root 3 gives 6. Entirely free ideals with t≥2 are impossible. These observations do not require a Mersenne-prime search.

There is a useful substitution when t=1, even if the actual part at d=1 is charged. Let v>1 divide m and suppose all indices d|v with d>1 are free. Their union of ordinary primes has weight 2^K/[(4^v+1)/5]. Normalizing by 4^(v−1) gives the factor (1+4^−v)/(1+1/4), strictly between 1/2 and 1. The total weight is <2, so the normalized dyadic product equals one. The union therefore has weight (1+1/4)/(1+4^−v)<5/4 and cannot contain 3. It also omits 5, which is either repeated or the unique ordinary binary root belonging to C₁=5. Adjoin the **external** ordinary set {3,5}, regardless of how these primes occur in the ambient n. Its weight is 8/5. Multiplication by the binary weight (1+4^−v) now gives exactly 2, with all odd factors distinct. Graham forces v=3 and the free union to be {7,13}. In particular every prime-base singleton other than 3 is charged whenever a≡2 mod4, even if 3 or 5 repeats, and the only possible free singleton has precisely those two ordinary primes.

The five known unitary perfect integers have (a,R) respectively (1,0), (2,0), (1,2), (6,0), (18,4). The odd-a bound is immediate in the first and third examples. The only examples with m>1 and even a have odd parts of a equal to 3 and 9, both prime powers; thus no two-base example is being asserted. Wall's fifth number has odd repeated factor 5⁴. The [exact integer replay](verify_general_divisor_budget.mjs) checks all five unitary identities, actual charges and squarefree descents; their total binary-branch charges are respectively 0,0,1,0,3. It independently enumerates the allowed s for each of the 256 odd m≤511. [Subbarao–Warren, 1966](https://doi.org/10.4153/CMB-1966-018-4) · [Wall, 1975](https://doi.org/10.4153/CMB-1975-021-9)

This is an ordinary mathematical proof reviewed on December 5, 2026. The counting and conditional descent statements extend the W154 cyclotomic allocation beyond its unique-53 setting. Graham supplies the prior forest method and squarefree classification; Subbarao and Warren give the basic product identity, parity conditions, and finiteness at fixed binary exponent or fixed number of primes. The divisor-count inequalities and their conditional application to arbitrary ambient n have no Lean kernel receipt.
