# Average number of composite residuals near the square-root cutoff

Let S be the distinct shifts F_s+F_t² with s,t≥2 and at least one Fibonacci number odd. Write A(y)=#(S∩[0,y]) and set A(y)=0 for y<2. All logarithms are natural. The shift count on this branch gives A(y)=B(log y)²+O(log y), where B=4/(9(log φ)²). The two shift parities each have half this leading coefficient. The count is for distinct shifts, so duplicates of index pairs give no extra residuals. See [the shift count](../consecutive-shifts/prefix-maximum/PROOF.md) and [the collision classification](../shift-collisions/EXACT.md).

For 0<c<1 and integer n≥5, let E_c(n) count distinct odd composite residuals r≥3 for which n−r∈S and the least prime divisor of r is at least c√n. Write I_c(X)=Σ_{5≤n≤X} E_c(n). Then

    I_c(X) ∼ 4B log(1/c) X.

The sum on either input parity has half the leading coefficient. This law counts occurrences (n,r). Several composite survivors at the same input count separately. The original registered problem requires a prime residual for each input.

## Exact decomposition

Put ρ=c⁻². For a semiprime r=pq with odd primes p≤q its exact contribution is

    A(min(X,ρ p²)−pq).

Indeed n=pq+h, and the two upper bounds on n are precisely X and ρp². Use the real arguments of A directly, or floor before looking up an integer shift. A surviving r with three or more prime factors counted with multiplicity satisfies p³≤r<n≤ρp². Thus p<ρ and n<c⁻⁶. Its contribution can be included exactly by examining this fixed initial range. At the real cutoff c=1 there are zero composite survivors. The registered integer cutoff floor(√n) instead permits a prime square. The [exact registered reduction](../analysis/prime-square-sieve/SIEVE-REDUCTION.md) treats that boundary.

## Fixed-c proof

Scale p=u√X and q=v√X. The region in which a semiprime can contribute is 0<u≤1 and u≤v≤min(ρu,1/u). There v≤1/c, and its area is

    ∫₀ᶜ (ρ−1)u du + ∫꜀¹(1/u−u)du = log(1/c).

For every fixed bounded rectangle of scaled coordinates the prime number theorem gives the product measure limit: the number of ordered prime pairs multiplied by (log X)²/X tends to four times its area. Unordered pairs p≤q are obtained by restricting to the displayed triangular region; the diagonal has limit measure zero. Rectangle approximation applies because the boundary has planar area zero. On each subregion with min(1,ρu²)−uv≥ε>0, the weight A(X(min(1,ρu²)−uv))/(log X)² tends uniformly to B. On the entire region this weight is bounded by A(X)/(log X)². Letting ε decrease to zero gives the asserted coefficient. Excluding 2 and accounting for the fixed initial nonsquarefree or higher-factor exceptions leaves the limit unchanged; prime squares themselves are included in the semiprime formula. For odd residuals the parity of the input is opposite to that of the shift; replace A by the corresponding one-parity count.

## A shrinking gap from the square root

The same asymptotic holds when c=c_X is constant over the sum to X but varies with X, provided c_X≥c₀>0 and log(1/c_X) log X tends to infinity. Here is a proof with an explicit source for uniformity.

Write ℓ=log X. Let C_r(x) count p<q<rp with pq≤x. Decker and Moree prove C_r(x)=2x log(r)/(log x)²+O(r log(er)x/(log x)³), uniformly for r>1. For the upper bound, take r=ρ+ℓ⁻² to include the equality case q=ρp, multiply by A(X), and allow O(π(√X)A(X)) for squares and O_c₀(1) for the higher-factor exceptions. For the lower bound use r=ρ−ℓ⁻²>1 for large X. Restrict pq to [Y,X−H], with Y=X/ℓ² and H=X/ℓ⁵. Every such pair satisfies p²≥Y/ρ and ρp²−pq>p²/ℓ²≥X/(ρℓ⁴)>H eventually. All shifts h≤H therefore give legal inputs. The unweighted lower count C_r(X−H)−C_r(Y) has the same leading term as C_ρ(X). Indeed log(ρ±ℓ⁻²)∼log ρ, the absolute O(X/ℓ³) error is little-o of X log ρ/ℓ², and the removed range through Y is negligible. Finally A(H)∼A(X)∼Bℓ². The two bounds agree.

In particular, at the input-dependent level (1−(log n)⁻ᵅ)√n, 0<α<1, the total number of composite incidences through X is asymptotic to 4B X/(log X)ᵅ. Restrict first to n≥X/(log X)⁵ where log n/log X→1 uniformly, and bound between the two endpoint choices for c. The omitted initial interval contributes at most O(X/(log X)³) incidences since each input admits at most A(X) shifts. For the two frozen endpoint sums the omitted interval has the same bound.

More generally, for any sequence z(n)/√n→1, all but o(X) integers n≤X have **no** composite odd residual with least prime divisor ≥z(n). For each fixed c<1 eventually z(n)≥c√n. The upper density of exceptional inputs is bounded by 4B log(1/c); let c increase to 1. This conclusion includes the floored threshold. For a fixed c and k≥1, the upper density of inputs with at least k composite survivors is at most min(1,4B log(1/c)/k).

## Credit and scope

Andreas Decker and Pieter Moree, *Counting RSA-integers* (2008), give the unweighted two-prime estimate and its uniform error. The shift-weighted incidences, exact decomposition, and comparison with the registered residual sieve above use that theorem and the W47 Fibonacci shift count. The fixed-c proof needs only the prime number theorem in addition to the shift count. These are mathematical derivations. They do not supply the missing pointwise sieve-survivor existence argument. [Paper and Theorem 1](https://arxiv.org/abs/0801.1451)
