# Small external prime powers obstruct a free cyclotomic part of even support

Let n be even and unitary perfect. Write a=v₂(n)=2^t m with t≥1 and m odd, and put B=2^(2^t). Use the components C_d=Φ_(2d)(B), their disjoint sets of ordinary primes S_d, and the nonnegative repeated-prime charges from [the general divisor-budget proof](GENERAL-DIVISOR-BUDGET.md). Suppose d>1 divides m, has an even number of distinct prime factors, and has zero charge. Write s=d/rad(d), X=B^s, and R for the sum of the exponents of the repeated odd primes of n.

1. Every odd prime-power component p^e∥n outside S_d satisfies p^e>X.
2. Every prime dividing B+1 is repeated in n. Every prime r≡2 modulo 3 dividing 2^a+1 has **even** exponent in n. If k=ω(B+1), then s<7R/(6k²).
3. If J is the number of distinct repeated odd primes of n, then
   J ≥ k + #{h|m : h>1 and φ(h)<s} ≥ k+τ(s)−1.
4. If there is exactly one repeated odd prime z, then B+1=z is a Fermat prime, its exponent is even, z does not divide m, and d is squarefree. In particular no such free component exists when the only repeated odd prime is 53, for **any** even binary exponent a.

These are necessary conditions for a free component. They do not assert its existence. The last assertion about 53 uses the fact that 53−1=52 is not a power of 2.

## The external component bound

Let H=C_d/B^φ(d) and W=∏_(p∈S_d)(1+1/p). The even-support estimate and free-part cancellation give WH=2, W>3/2 and H≤(1+1/X)/(1−ε), with ε=1/[X(X²−1)]. Each outside component contributes a factor 1+p^(−e). The binary abundance factor is strictly greater than one, hence
```
1+p^(−e) < 2/W = H,
p^e > 1/(H−1) ≥ X−1/X−1/X² > X−1.
```
The middle inequality follows by direct expansion. Since p^e is odd and X is an even integer, p^e>X.

By Graham's path-product bound, an uncharged component omitting 3 has W<3/2. A complete proof for the present disjoint paths appears in the [divisor-budget argument](GENERAL-DIVISOR-BUDGET.md). Thus 3 is ordinary and is in S_d. It does not divide 2^a+1 because a is even. The unique numerator supplying 3 therefore belongs to an ordinary parent within S_d.

The ordinary roots in C_d cannot be 2 modulo 3. Indeed C_d≡1 modulo 3 since B≡1 modulo 3 and Φ_(2d)(1)=1 for odd d>1. To see the latter identity without division modulo 3, evaluate the polynomial identity T^d+1=∏_(h|d)Φ_(2h)(T) at T=1. The first factor is 2 and every other factor is a positive integer, so every other value is 1. An uncharged C_d is squarefree. Two distinct roots that were 2 modulo 3 would each supply 3; one such root alone would make C_d equal to 2 modulo 3. Neither case is possible.

Consequently every r≡2 modulo 3 dividing U=2^a+1 is outside S_d. If it is ordinary, its place is the root of another component, since ordinary roots have only one supplier. Its numerator r+1 would supply 3 again. If it is repeated with odd exponent e, its numerator r^e+1 would also supply 3 again. Therefore its exponent is even.

Every prime divisor r of B+1 is outside S_d. A repeated prime is outside it by definition, and an ordinary one would be a root in C₁. If B+1 is composite then r≤B<X+1 and part 1 forces r to be repeated. If B+1 is prime then it is 2 modulo 3 and its exponent is even. For the distinct primes r|B+1 with ambient exponents e_r,
```
R ≥ Σe_r > s log B · Σ 1/log r ≥ s k² log B / log(B+1).
```
The last step uses Cauchy–Schwarz and ∏r≤B+1. Finally (B+1)^6<B^7 for B≥4, since (1+1/B)^6≤(5/4)^6<4≤B. This gives the claimed strict bound on s.

## Counting more forced repeated primes

For any h|m, h>1, the normalized cyclotomic bounds give C_h < (4/3)B^φ(h). Indeed the largest allowed normalized factor is at most (1+1/B)/(1−1/[B(B²−1)])≤75/59<4/3. If φ(h)<s, this puts C_h<X. This h is distinct from d, because φ(d)=s φ(rad(d))≥s. All ordinary prime divisors of C_h would be roots in S_h, contradicting the external bound. All its prime divisors must therefore be repeated.

Bang–Zsigmondy's theorem at B^(2h)−1 supplies a primitive prime divisor p_h with multiplicative order exactly 2h for B modulo p_h. Here B≥4, 2h≥6, and neither exceptional case applies. The prime divides Φ_(2h)(B)=C_h, by primitivity and the cyclotomic factorization. Different h have different orders. The primes dividing B+1 have order 2 and are distinct from every p_h. This proves the first lower bound on J. Every h>1 dividing s also divides m and has φ(h)<h≤s, proving the second. [Bang–Zsigmondy theorem, Theorem 13](https://www.maths.ed.ac.uk/~chris/papers/n_squared6.pdf)

## One repeated prime

B+1 is then a power of z. It cannot be a proper power. It lies strictly between (√B)^2 and (√B+1)^2, which excludes even exponents. An odd prime divisor k of the proposed exponent gives a factorization z^e−1=(z^(e/k)−1)(1+z^(e/k)+⋯+z^((k−1)e/k)) whose second factor is an odd integer greater than one, impossible in B. Thus z=B+1. The exponent of z in n is even by its residue modulo 3.

If z|m then C_z=(B^z+1)/(B+1) contains exactly one factor z. Indeed B=z−1 and the binomial expansion of (−1+z)^z+1 modulo z³ is z², since z≥5 is odd and z divides the middle binomial coefficients. Every other prime divisor of C_z is 1 modulo 3 by the uniqueness of the repeated prime and the preceding exclusion of other 2-modulo-3 binary roots. This contradicts C_z≡1 modulo 3. Hence z∤m. The bound J≥1+τ(s)−1 now forces s=1.

The last conclusion also has an elementary proof independent of primitive divisors. If a prime q divides s, then q divides m and q≠z. The positive factor C_q=(B^q+1)/(B+1) is less than B^q≤X, and C_q≡q modulo z by evaluating its alternating polynomial at B=−1. Its prime divisors therefore include a prime other than z that is too small to occur outside S_d. This contradiction again gives s=1.

This proof uses Graham's prior bound on paths ending at Mersenne primes. The new conclusions concern the remaining prime powers of the ambient integer. They are written mathematical deductions and await Lean verification. [S. W. Graham, 1989](https://www.fq.math.ca/Scanned/27-4/graham.pdf)
