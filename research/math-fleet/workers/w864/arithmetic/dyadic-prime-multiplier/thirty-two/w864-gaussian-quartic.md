# A compound fourth-power character for divisors of k⁴+1

Let ℓ be an odd prime, s≥1, k=2^sℓ, and d a positive divisor of k⁴+1 with d≡1 (mod ℓ). The quadratic divisor law implies d≡1 (mod 16). In the Gaussian integers, let β=a+bi be the primary gcd of d and k²+i. Then Nβ=d, a≡1 (mod 4), and b≡0 (mod 4). Define

    Cℓ(a) = (2(a+1)/ℓ) if a≢−1 (mod ℓ),
    Cℓ(a) = 1           if a≡−1 (mod ℓ),

where the quotient in parentheses denotes the Legendre symbol. The sign determining the next binary digit of d is

    (−1)^((d−1)/16) = (−1)^(s b/4) Cℓ(a).

This formula also holds at d=1. Both signs occur for s=5.

## Proof

Every rational prime p dividing k⁴+1 is 1 modulo 8. Its two Gaussian primes are conjugate. Only one of them divides k²+i, since any common divisor of k²+i and its conjugate divides 2i. Thus a prime power p^e in d contributes exactly e copies of this oriented primary Gaussian prime π to β. The primary representations π=aₚ+bₚi satisfy 4|bₚ and aₚ≡1 (mod 4). Products preserve these two conditions.

Write [u/v]₄ for the Gaussian quartic symbol. As i≡−k² (mod π), the quartic Euler criterion gives

    [k/π]₄ = (−i)^((p−1)/8).

For any u,v≡1 (mod 8) we have (uv−1)/8≡(u−1)/8+(v−1)/8 (mod 4). Multiplication over prime powers gives [k/β]₄=(−i)^((d−1)/8)=(−1)^((d−1)/16). The supplementary law for 2 at p≡1 (mod 8) gives [2/π]₄=(−1)^(bₚ/4). If two primary factors have real parts 1 modulo 4 and both imaginary parts divisible by 4, the sum of their imaginary parts divided by 4 agrees modulo 2 with the imaginary part of their product divided by 4. Hence [2/β]₄=(−1)^(b/4).

Put ℓ*=ℓ for ℓ≡1 (mod 4) and ℓ*=−ℓ for ℓ≡3 (mod 4). This makes ℓ* primary. All p|d satisfy [−1/π]₄=1. Gaussian quartic reciprocity gives [ℓ/β]₄=[β/ℓ*]₄, since (d−1)/4 is even. It remains to compute this last symbol. Modulo ℓ the Gaussian norm of β is 1, so β+β⁻¹=2a.

If ℓ≡3 (mod 4), then ℓ* is Gaussian prime and the residue of β is a norm-one element z in the quadratic field of ℓ² elements. The exponent (ℓ²−1)/4 gives [β/ℓ*]₄=z^((ℓ+1)/2), since (ℓ−1)/2 is odd and the latter power is a sign. For z≠−1 we have (z+1)^(ℓ−1)=z⁻¹ and 2(a+1)=(z+1)²/z. Raising to (ℓ−1)/2 gives z^(-(ℓ+1)/2), the same sign. If z=−1 then (ℓ+1)/2 is even, giving sign +1.

If ℓ≡1 (mod 4), it has conjugate Gaussian prime factors. The two corresponding residue maps send i to opposite square roots of −1 and β to reciprocal elements z,z⁻¹ in the field of ℓ elements. Under the first identification the quartic values of β at the two primes are both z^((ℓ−1)/4), because changing the identification conjugates fourth roots of unity. Their product is the ordinary quadratic character of z. For z≠−1, the identity 2(a+1)=(z+1)²/z gives this quadratic character as Cℓ(a). For z=−1 it has quadratic character +1, since ℓ≡1 (mod 4). In either residue-field case a≡−1 precisely when z=−1. This proves the formula.

The Gaussian quartic law and its supplements appear in David A. Cox, *Primes of the Form x²+ny²*, §4.B, and Richard A. Mollin, *Algebraic Number Theory, 2nd edition*, Theorem 6.8. The first source is available at https://www.math.utoronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf and the second at https://webhomes.maths.ed.ac.uk/~v1ranick/papers/mollin.pdf.

## Two obstructions to an unconditional lift

For ℓ=3 and s=5, the prime d=15121 divides 96⁴+1 and has d≡1 (mod 3) and d≡17 (mod 32). Its pair (a,b)=(105,64) gives the supplement +1 and C₃(a)=−1.

For ℓ=211 and s=5, k=6752 and

    k⁴+1 = 50641 · 41041900337,
    50641 = 89 · 569,    41041900337 = 3361 · 12211217.

Both positive proper factors are 1 modulo 211 and 17 modulo 32. Their respective oriented Gaussian pairs are (225,−4) and (3601,−202556). For both, the supplement is −1 and C₂₁₁(a)=+1. These two controls exhibit different causes of the obstructing sign. The second uses composite divisors; none of the four individual prime divisors is 1 modulo 211. The formula leaves the prime-only question at large ℓ open.
