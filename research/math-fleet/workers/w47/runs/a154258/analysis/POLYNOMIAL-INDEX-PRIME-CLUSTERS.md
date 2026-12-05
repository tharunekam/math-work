# Growing strings of preceding primes on polynomial Fibonacci index curves

Let P,R be integer-coefficient polynomials taking values at least two at all sufficiently large positive integers. At least one is nonconstant. Put d=max(deg P,deg R) and h(j)=F(P(j))+F(R(j))² on the admissible domain. Fix a progression a modulo Q. A seed is an integer j₀ in the domain with at least one of the two Fibonacci values odd and gcd(a−h(j₀),Q)=1. One seed suffices even if initially below the monotone tail, since its Fibonacci states and parity recur periodically under polynomial substitution.

Write L=log X, L₂=log log X, L₃=log log log X. The following are paper theorems about actual prime witnesses in the original problem. They apply to every fixed polynomial curve and progression with a seed.

1. For each 0<δ<min(1/5,1/d), at least X exp(−C L^δ L₂) inputs n in [X,2X] in the progression have at least c L₂ distinct prime summands with index pairs exactly (P(j),R(j)). All the prime deficits are at most exp(C L^(dδ)). If both polynomials are nonconstant, the ordinary indices are pairwise distinct and the squared indices are pairwise distinct.
2. Fix 0<γ<min(1/4,1/d). For at least X exp(−C L₂^(1+γ)) inputs n in the same progression, **every one of the largest ⌊c L₃⌋ primes at most n** has a representation on this same curve. Their deficits are at most exp(C L₂^(dγ)), or (log X)^o(1). All integers from n through n+c′ L/(L₂^γ L₃) are composite. Constants may depend on the fixed data and exponents. The bounds still allow density zero.
3. Without a seed every prime in any representation on this curve and progression divides Q. Thus the seed condition characterizes the progressions in which the number of consecutive largest primes furnished by the curve is unbounded.

## A common thinning that works for every prime and every tuple length

Refine Q to a fixed even modulus q=lcm(Q,2) and choose the lift a′ whose residual at the seed is odd. If 2 divides Q this follows already from the seed gcd. Take T divisible by 60 and a Fibonacci state period modulo q. Choose J≡j₀ (mod T) sufficiently large that all nonconstant indices increase strictly from J onward and all indices are at least two. Consider exactly the original curve at j=J+Ti for i=1,2,… . Its shifts are strictly increasing and its eligibility and the reduced residue a′−h modulo q are constant.

For every odd prime ℓ outside q, the possible values of h(J+Ti) occupy fewer than ℓ residues. For ℓ=5 the indices remain constant modulo the state period 20. For ℓ≠5 let π be the Fibonacci state period modulo ℓ, and let D=π/gcd(π,T). If 5 is a square modulo ℓ then π divides ℓ−1, so D<ℓ. Otherwise π divides 2(ℓ+1). Since 4 divides T and 4 divides 2(ℓ+1), D divides (ℓ+1)/2, again strictly below ℓ. These divisibilities follow by diagonalizing the Fibonacci companion matrix over the splitting field. In the split case its two nonzero eigenvalues have (ℓ−1)-st power one. In the nonsplit case Frobenius interchanges the two roots with product −1, so each has (ℓ+1)-st power −1. The roots are distinct away from 5.

If i≡i′ mod D then J+Ti≡J+Ti′ mod π. Integer-coefficient polynomial evaluation preserves this congruence in both indices. Consequently h(J+Ti) depends modulo ℓ on at most D parameter classes. This proof works for two varying polynomials of arbitrary degree and keeps every index pair on the given curve. In particular it does not require T to increase with the number of primes desired.

## Quantitative prime clusters

Use the first k indices of the thinning. Their shifts hᵢ are positive and bounded by exp(C₀ k^d), by Fibonacci growth. Choose b≡a′ mod q just above max hᵢ and use the pairwise distinct forms qz+b−hᵢ. At primes dividing q the values are units. For all other primes the previous section excludes at least one forbidden residue of z. The forms therefore constitute an admissible tuple.

The fixed-slope distribution estimates for Maynard’s Theorem 3.1 are proved in [the fixed-row deduction](GROWING-PRIME-CLUSTERS.md). They apply verbatim with intercept bound exp(C₀ k^d) when k=(log x)^δ and dδ<1. Indeed the total endpoint-shift error at level x^(1/4) is x^(1/4+o(1)), and the remaining exceptional-prime-adjusted distribution error is O_q(x exp(−c√log x)). The latter dominates the required saving (log x)^(−100k²) because δ<1/5. Take x=ceil(X/q). The interval of parameters supplies targets n=qz+b in [X,2X] after discarding at most O(b+q) endpoints, negligible in both applications.

For the first claim choose k=⌊(log x)^δ⌋. Theorem 3.1 gives at least c log k primes at ≫x exp(−C k)/(log x)^k parameters. This gives the first multiplicity and count. For the second choose k=⌊(log log x)^γ⌋. Now b≤exp(C (log log x)^(dγ))=(log x)^o(1), which is o((log x)/k²). The consecutive-prime proof, especially equation (6.13), gives ≫x exp(−Ck⁵)/(log x)^k parameters with at least c log k primes among the forms and no other prime in [qz,qz+η log x], where η=c₀/(k log k). Since 5γ≤1+γ, the logarithmic loss is O(L₂^(1+γ)). The exhibited primes all lie below n, and the interval extends past n by at least η(log x)/2. This gives the full predecessor and composite-interval conclusions. If there is no seed, gcd(a−h,Q)>1 at every eligible index. Any represented prime then divides Q, proving the converse.

## A nonlinear example for both parities

The curve (s,t)=(j,j²+1) supports both parities. For odd inputs take j₀=2, giving h=1+5²=26. For even inputs use j₀=3, giving h=2+55²=3027. Consequently in both parities X^(1−o(1)) inputs have arbitrarily long growing strings of largest primes represented on this one fixed parabola. Meanwhile, the total proportion with even a single witness on the parabola tends to zero: for n≤X only O(√log X) parameters are possible, and each shift accounts for O(X/log X) primes. The earlier [sparse-curve count](../density/SPARSE-CURVE-PRIME-ASYMPTOTIC.md) supplies finer first-order information. The unrestricted pointwise problem remains open.

James Maynard, *Dense clusters of primes in subsets*, Theorem 3.1 and §6. https://doi.org/10.1112/S0010437X16007296

For the classical Fibonacci period divisibilities see the discussion preceding Theorem 1 in Mohammad Javaheri, *Upper bound residues of the Fibonacci sequence modulo primes*. https://mathstat.dal.ca/FQ/Papers/60-1/javaheri01142021.pdf
