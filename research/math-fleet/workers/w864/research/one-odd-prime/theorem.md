# Every shifted quartic factorization when the base has at most one odd prime

Let k>1 have at most one distinct odd prime divisor. Then k⁴+1 is a product of two integers greater than one, each congruent to 1 modulo k, **if and only if** one of the following holds.

* k is a perfect cube.
* There is an integer a≥1 such that 2^(4a−1)−1 is prime and k=2^(3a+1)(2^(4a−1)−1).

This applies to arbitrary powers of the odd prime. Neither factor is assumed prime.

## Proof

Use the established Vieta classification. For some integer g≥2, set U₀=0, U₁=1 and Uⱼ₊₂=g²Uⱼ₊₁−Uⱼ. The possible k are precisely gUₙ with n≥2. For these k the two factors are 1+k gUₙ₋₁ and 1+k gUₙ₊₁. The adjacent U terms are coprime by the recurrence, and the positive terms increase at least threefold. The addition formula Uᵢ₊ⱼ=UᵢUⱼ₊₁−Uᵢ₋₁Uⱼ follows by induction. It gives U_d|Uₙ whenever d|n, by induction on n/d. [Vieta classification](../fixed-even-multipliers.md)

Suppose n has an odd divisor d=2m+1≥3. Then the following product divides k:

    U_d=(U_{m+1}−U_m)(U_{m+1}+U_m).

Both factors exceed two (for g=2,m=1 the smaller equals three), and their gcd divides two by adjacent coprimality. For even g the U terms alternate parity, so the two factors are odd and coprime. They supply distinct odd primes. For odd g, its odd prime divisor must be the only odd prime dividing k. Reduction of the recurrence modulo g gives U_d≡(−1)^m mod g, so U_d would be a power of two. Both displayed factors would then be powers of two greater than two, despite having gcd at most two. This excludes odd d in every case, so n is a power of two.

Write V_j=U_{j+1}−U_{j−1} for j≥1. The addition formula and the identity U_j²−U_{j−1}U_{j+1}=1 give U_{2j}=U_j V_j and V_{2j}=V_j²−2. The latter identity also follows from the trace and determinant of the j-th power of the companion matrix. Hence V₁=g², V₂=g⁴−2, V₄=(g⁴−2)²−2.

At n=2, k=g³, giving the first family. At n≥4, V₂ divides k, is greater than two, and has an odd divisor: it is odd for odd g and exactly twice an odd integer greater than one for even g. Every odd prime dividing g is coprime to V₂. The one-odd-prime hypothesis therefore forces g=2ᵃ with a≥1. If n≥8, both V₂ and V₄ divide k. They are exactly twice odd integers greater than one, and their gcd is gcd(V₂,2)=2. This yields two odd primes, again impossible.

It remains that n=4 and k=g³(g⁴−2)=2^(3a+1)(2^(4a−1)−1). Its odd part must be a power ℓᵉ of a prime. It is 7 modulo 8, so e is odd. If e>1 then ℓᵉ+1=(ℓ+1)(ℓᵉ⁻¹−ℓᵉ⁻²+⋯−ℓ+1) has an odd factor greater than one. This contradicts ℓᵉ+1=2^(4a−1). Therefore e=1. Conversely n=2 and n=4 in the Vieta construction give exactly the displayed factorizations.

## Consequences for the base-3 problem

For k=2ˢℓᵉ with ℓ odd prime and 0≤s≤4, suppose N=k⁴+1 is composite. If p|N and ℓᵉ|p−1 then p is odd. It is 1 modulo 8, and in fact 1 modulo 16. To see the latter, k has order eight modulo p. It is a quadratic residue modulo p: (2/p)=1 and (ℓ/p)=(p/ℓ)=1 since p≡1 mod 4 and p≡1 mod ℓ. Euler's criterion now forces 16|p−1. Thus p and its proper companion N/p are both 1 modulo k. The classification gives either 3|s and 3|e, or (s,ℓ,e)=(4,7,1), since 3a+1≤4 implies a=1.

Outside those exceptions the ℓ-part of φ(pᶠ) at *each* prime power pᶠ exactly dividing N has exponent at most e−1, because p≠ℓ. For any a≥1 an actual Fermat pass modulo N makes a a unit. Its order, which divides k⁴, therefore divides 2^(4s)ℓ^(e−1). Conversely this smaller exponent divides k⁴, so the two tests are equivalent. This argument bounds the order componentwise; it does not require a bound on the sum of valuations in φ(N).

For k=16ℓ in particular, **every composite base-3 witness would divide 3⁶⁵⁵³⁶−1**. The only exceptional ℓ=7 has N=3361·46817 and fails the original test by exact modular exponentiation. The exception is real for other bases: the unit 137267445 has order seven modulo that N, and its 65536th power has residue 22612612. In the previous two-exponent criterion the variable-order alternative for 16ℓ has thus been completely excluded. The fixed-integer divisibility and the unrestricted original problem remain to be decided.
