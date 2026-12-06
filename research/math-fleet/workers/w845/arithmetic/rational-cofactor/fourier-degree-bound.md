# Fourier support of any rational flat nine-row product

For the unshifted nine-factor product, let p(n) be the ordinary partition coefficient reduced to the **integer** 0 or 1. Its least period is T = 10080. If C is any flat signed product, then C(n)² = p(n) identically. The following necessary condition also applies to any rational sequence with this pointwise square, independent of its factorization.

**Claim.** In a reduced rational generating function C = P/D, normalized by D(0)=1, one must have deg D ≥ 218 and deg P ≥ 173. The bound on the numerator uses the prescribed parity. These inequalities concern the unshifted product.

## Exact spectrum

For q dividing T, let E_q be the sum of the squared absolute values of the Fourier transform of one period at the frequencies of exact order q (the transform here is the unnormalized finite sum). If B(d,r) counts the ones at indices congruent to r modulo d, Ramanujan's identity and character orthogonality give

    E_q = Σ_{d|q} d μ(q/d) Σ_{0≤r<d} B(d,r)².

The integer recurrence for p, initialized at 1 and successively multiplying by (1−X^k)^−1 modulo two for k=1,…,9, gives 4,860 ones. Exactly 60 of the 72 orders have positive energy. The missing orders are 2,6,10,14,18,30,42,70,90,126,210,630. Since p is rational-valued, the Fourier transform vanishes either on all primitive frequencies of an order or on none. Summing φ(q) over the 60 present orders gives 9,765. The energy total is T·4860. Independently, 2 has order 10080 in the prime field F_20161. Exact modular evaluation of the integer word at one primitive q-th root for each q certifies the same 9,765 nonzero frequencies, even without needing to certify the zeros.

## Orders in a rational target

A rational generating function with a finite coefficient alphabet is ultimately periodic by the finite recurrence-state argument. Its tail therefore has a finite Fourier spectrum S, a union of complete primitive-root orbits since its entries are integers. The distinct frequencies of the tail are exactly the poles of the reduced generating function, using inverses of roots if necessary. In particular |S|=deg D. Squaring the tail pointwise shows that every frequency of p occurs as a product of two members of S. Comparing sizes alone yields d(d+1)/2 ≥ 9765, or d≥140.

One can account for the rational Galois orbits even when the period of the tail exceeds T. For an orbit of order n, view its elements as the product of their prime-power components. If v_p(n)≤v_p(T), retain all primitive components of that same order. If v_p(n)>v_p(T), replace those primitive components by *all* p-power roots of order dividing p^v_p(T). This never increases the count, since φ(p^a)≥p^s for a>s. Take the Cartesian product of the replacement components and then the union over S. This produces a union U of complete orbits in μ_T with |U|≤|S|.

Every product from S·S originally lying in μ_T is still available in U·U. In a primary component, if both orders were within T retain the two original components. If one exceeds the allowed exponent then both must do so, with the same exponent for the product to lie within the allowed group. The two replacements may be chosen as the specified product and the identity. The Chinese remainder decomposition allows these choices independently at all primes.

Reducing the reduced rational fraction modulo two gives D̄ = D₀ P̄ with D₀ = ∏(1−X^k). The denominator is an integer product of distinct cyclotomic polynomials and has leading coefficient ±1, so this identity does not lose its degree. For odd m=1,3,5,7,9 its respective required multiplicities are 21,4,1,1,1. Thus the orbits of orders 2^a m present in U must have total φ(2^a) at least the corresponding multiplicity. Indeed the original orbits with precisely this odd part and a≤5 are retained. The presence of any original 2^a m with a>5 puts **all** orders 2^j m, 0≤j≤5, in U, and their total multiplicity is 32. This argument gives only necessary conditions.

## Finite covering calculation

Each selectable orbit of order n|10080 costs φ(n). At each prime, a product of primitive roots of exponents a,b has exponent max(a,b) if a≠b. For a=b>0 it can have any exponent 0 through a for an odd prime and 0 through a−1 for 2. Exponent zero paired with zero gives zero. All such local possibilities occur, by the Chinese remainder theorem. For a missing required output order, branch on every affordable pair of input orbits whose product contains it. If all orders are covered but a parity multiplicity is deficient, branch on every affordable missing orbit in that class. Already selected sets can be memoized. Positive remaining cost disallowing an addition and the sum of unavoidable deficits are valid reasons to end a branch.

No cover of cost ≤217 exists. The direct residue-based implementation independently enumerates actual exponents modulo 10080 for every pair of orbits and exhausts 510 distinct states at budget 217. A cover of cost 218 exists with orders 4, 5, 7, 9, 16, 20, 21, 24, 32, 40, 63, 80, 160. This only calibrates the sharpness of the **covering calculation**. It does not construct the signs or amplitudes of a rational flat target.

Finally deg D = 45 + deg P̄ ≤ 45 + deg P, giving deg P ≥ 173. The numerical receipts and both coverage programs accompany this note.
