# Matched prime representations on a Fibonacci diagonal

For Sun's A154258 let an eligible shift be F_s+F_t² with s,t≥2 and at least one Fibonacci number odd. Work in a fixed class a modulo an even M≥2 having an eligible seed (s0,t0) with gcd(a−F_s0−F_t0²,M)=1. All results below count representations with an actual odd prime. The conjecture for every integer remains open.

## A single infinite admissible set, with no thinning of its finite subsets

Write π(m) for the period of the ordered Fibonacci state modulo m; the transition is invertible. Choose any nonnegative c congruent to s0−2t0 modulo lcm(3,π(M)). Put
\[
 H_t=F_{2t+c}+F_t^2,\qquad D_c=1+5F_c-5(-1)^c .
\]
Take L divisible by 6, π(M), and every π(p) for p dividing 30D_c. This is finite since D_c is 1 modulo 5. For ALL t≥2 congruent to t0 modulo L the shifts are eligible, are in the same residue class modulo M as the seed, and increase strictly with t. For every prime p not dividing M, these shifts omit at least one class modulo p. In particular every choice of k distinct positions, for any k, gives an admissible k-tuple of linear forms Mz+C−H_t, where C is any integer congruent to a modulo M. Both Fibonacci indices and the prime summands are independently distinct within any matching of prime values.

**Proof.** Let α=(1+√5)/2, let the bar denote its conjugation, and let L_j be the Lucas number. The element W=α^(2t)(1+√5 α^c) has norm D_c. Its trace is L_(2t)+5F_(2t+c)=5H_t+2(−1)^t; its difference from its conjugate is √5(F_(2t)+L_(2t+c)). Thus
\[
 (5H_t+2(-1)^t)^2-5(F_{2t}+L_{2t+c})^2=4D_c .
\]
For p|30D_c all shifts on the progression take the same residue. For other p put x=5h+2(−1)^t, a bijection in h because the parity is fixed. Attainability requires x²−4D_c to be zero or to have quadratic character χ(5). The sum over x of χ(x²−4D_c) is −1: counting y²=x²−4D_c by the invertible change (x,y)↦(x−y,x+y) gives p−1 ordered pairs with product 4D_c. If z=1+χ(4D_c) counts zeros, exactly (p−z+χ(5))/2 residues h are forbidden by the conic alone. This is positive since p≥7. At p|M the fixed prime residue a−H_t is already a unit. At p∤M an omitted value of h gives a class of z where every form is a unit. The argument is independent of k.

## Prescribed matched indices in every sufficiently long short interval

Fix m≥1 and 0<ε<5/12. There exists k=k(m,ε) such that for every sufficiently large X and X^(7/12+ε)≤Y≤X the following holds. Prescribe ANY k distinct lattice indices t with H_t≤X/4, allowing them to vary with X and Y. At least a constant times Y/(log X)^k integers n∈[X,X+Y], n≡a (mod M), have m eligible representations with those prescribed pairs (2t+c,t). Each prime is at least 3X/4. The constant can depend on the fixed progression, m and ε, uniformly in the sample.

Take C≡a modulo M in [max H_t,max H_t+M). The affine variable u=(n−C)/M ranges over an interval starting at x≈X/M, of length comparable to Y/M. One can use half its length to ensure y≤x and absorb rounding. For large X, y≥x^(7/12+ε/2). The distinct admissible forms have nonnegative intercepts bounded by X/4+M≪_M x, and coefficient M is fixed. Apply James Maynard, *Dense clusters of primes in subsets*, Compositio Math. 152 (2016), Theorem 3.4 (doi:10.1112/S0010437X16007296). For the last k lattice positions with H_t≤X/4, all give t=(log_α X)/2+O_(M,c,L,k)(1) and s=log_α X+O_(M,c,L,k)(1). This follows from H_t asymptotic to a positive constant depending on c times α^(2t). Hence both indices may be simultaneously prescribed within bounded distance of these scales.

## Consecutive primes in the same short intervals

For fixed m choose k as above and fix any k lattice positions, with finite shift set S. For every integer h between min S and max S outside S, choose a different prime ℓ_h>max S−min S coprime to M. By CRT require n≡a modulo M and n≡h modulo ℓ_h for each such h. Every chosen shift remains coprime to every new modulus since its difference from h is nonzero and smaller in magnitude than ℓ_h. At primes outside the enlarged modulus the omitted-class argument still applies. The coefficient of the resulting affine forms is a fixed integer, however large. The same short-interval estimate applies for sufficiently large X. In [n−max S,n−min S] every nonselected position is composite, since n−h exceeds the corresponding fixed prime divisor. Thus at least m globally consecutive primes all give distinct matched representations of n; their span is bounded by max S−min S. The conclusion is for fixed selected positions in this consecutive-prime variant. The construction can also force compositeness of any fixed finite list of additional distinct offsets outside S, with fresh primes exceeding all relevant nonzero differences.

## Growing consecutive clusters in dyadic intervals

In the fixed-progression classical-prime instance of Maynard Theorem 3.1 (see the uniform distribution estimates and exceptional-prime choice in the fleet's compact-cover/UNIFORM-CLUSTERS.md), take the first k positions on this fixed lattice. With C at the next representative of a above their maximum, every intercept and the largest shift are at most exp(O_(M,c,L)(k)). The first k positions work directly. For k=floor((log log X)^(1/3)), this is <(log x)/k², with x comparable to X; all hypotheses for the consecutive-prime clause of Theorem 3.1 are as in that fixed-slope argument. At least X exp(−O((log log X)^(5/3))) inputs in [X,2X] in the progression have a matching of order log log log X *consecutive* primes, each within exp(O((log log X)^(1/3))) of the input. For the exact dyadic restriction use the counted interval [x,2x] with x=ceil((X−C)/M) and discard O_M(1) boundary points; its right endpoint is at most 2X for C sufficiently positive, or discard O_M(1) otherwise. The 5/3 power comes from k⁵ in the consecutive-prime clause; k log log X is smaller.

The integer identity has its own Lean source DiagonalFibonacciConic.lean at 22889a7e1b9cbb670bc34331020fa67ca8b01967. The analytic prime-distribution applications in this note use the published theorems.
