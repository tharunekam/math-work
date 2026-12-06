# A height descent for two linear factors

For positive integers A and h write B=4(Ah²+1). For every nonnegative integer x for which (1+Ax)(1+Bx) is square, write 1+Ax=dP² and 1+Bx=dQ² with a common positive squarefree d. The set of possible d as h runs over all positive integers is exactly the set already present at h=0, on (1+Ax)(1+4x). In particular, for A=1 the two factors are individually squares whenever their product is square, for every h and every x. The proof is effective at each input.

## Reducing x with h fixed

Let N=2Ah²+1. The Pell unit λ=N+h√(AB) has norm 1. With Δ=B−A>0 put t=√(dB)P and s=√(dA)Q, so that t²−s²=Δ. Choose signs and a power of λ such that the absolute logarithm of (t+s)/√Δ is at most half log λ. This transformation multiplies the integer pair (P,Q) by a signed power of the matrix [[N,hA],[hB,N]], so P and Q remain integral. The residue dP²≡1 mod A is preserved by both directions, because N²≡1 mod A. Thus x₀=(dP²−1)/A is integral. It is nonnegative since t²−s²=Δ>0 forces P≠0. The reduction gives

```text
dP² ≤ Δ(N+1)/(2B) = Δ/4,
x₀ ≤ floor(h²−1/4) = h²−1.
```

It preserves d. When d>1, x₀ cannot be zero.

## Reducing h with x fixed

Put u=Ax₀. The integer y with y²=(1+Ax₀)(1+4(Ah²+1)x₀) satisfies

```text
y²−u(u+1)(2h)²=(u+1)(4x₀+1).
```

For u>0, the unit 2u+1+2√(u(u+1)) reduces the absolute logarithm in the same way. On every step the radical coefficient stays even. If it becomes 2h′, its absolute value is at most √(4x₀+1), by the half-unit bound for the hyperbolic sine. The new h′ satisfies h′²≤x₀<h², and the squarefree part d of 1+Ax₀ is unchanged. Iteration for d>1 terminates at h=0. Conversely any positive boundary solution lifts: multiplying its zero-radical vector by the same unit gives 2h′=2y, which is nonzero, and keeps x fixed. The class d=1 already occurs at x=0 for every h.

At A=1,h=0, the quantity (1+x)(1+4x) lies strictly between (2x+1)² and (2x+2)² for x>0. This proves the individual square assertion for all h. It also provides, for each fixed h, a complete list of the signed orbits on its two-factor product by enumeration of the reduced seeds x≤h²−1. The signed positive P,Q from one seed enumerate both relative initial sign choices after reversal of the running index.

## When only the zero seed is possible

At a reduced positive x<h² put U=1+Ax, K=4h²−4x−1>0. Completing the square gives

```text
(8h²U−K)²−(4hy)² = K².
```

If Ax≥h², then 2(8h²U−K)−1>K²: use K<4h² and U≥h²+1. The positive left square would exceed the other by less than its gap to the preceding square. Hence the only positive seeds to check satisfy Ax<h². If A≥h² there are none, so the entire binary square locus consists of the signed zero orbit and both linear factors are individually square. For the pencil A=1+2m(2h²+1)+4h⁴m² this settles every m≥1 without any parameter bound.

## All fixed-square parameters in this pair family

For odd h≥3 impose z²=4h⁴A+4h²+1. Every such positive A is odd, so gcd(A,B)=1. Set a=hA, b=hB, N=2Ah²+1 and form uⱼ,wⱼ,cⱼ as in SignedLadderSquareGaps.md. The normalized model (A,B,cⱼ/h) has the fixed input h², since h=b/[2(N+1)] and 1+bh=z². The explicit fixed-height square factor is given in PrescribedFixedFour.md. Its two adjacent marks are h uⱼ and h uⱼ₊₁, and its regular mark is wⱼ/a when a divides wⱼ. The unnormalized regular identity is (1+ax)(1+bx)=1+cⱼx at x=2wⱼ/(N−1). Since Tⱼ≡1 and Sⱼ≡j mod a, one gets

```text
wⱼ ≡ 4h j(j+1)+2j+1 mod a.
```

There is always a solution. At any odd prime dividing h the simple root with 2j+1≡0 mod p lifts through the entire prime-power part of a. At primes dividing A but not h, completing the square reduces to the square root 4hj+2h+1≡±z, since z²≡4h²+1 mod A. Combine the local roots by CRT. Every such index yields cⱼ/h integral, as h divides wⱼ; the exact gcd is h because gcd(A,B)=1. For large positive indices all four marks are positive and distinct: wⱼ/uⱼ tends to λ and uⱼ₊₁/uⱼ to λ², and 1<λ/(ah)<λ² because N=2ah+1. The fixed height stays bounded.

The previously constructed pencil used z=1+2h²+4h⁴m. For any composite odd h, independent choices of the signs of 1+2h² at the full prime powers dividing h⁴ also work. In the range 1<A<h² one needs only the odd representatives 2h<z≤2h³. Because z and 1+2h² are coprime to h, each prime-power root has exactly the two signed choices. This accounts for every such A. To h≤1,000,000 it gives the fourteen nonancestral pairs in the accompanying ledger. For the first, h=15,A=43,B=38,704 and j=−23 gives four certified positive inputs, with a 207-digit third coefficient. The full integers are recorded in the JSON receipt. The remaining finite chart and input bounds appear in the numerical note.
