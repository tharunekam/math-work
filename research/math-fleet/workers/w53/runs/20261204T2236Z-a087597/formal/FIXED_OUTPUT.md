# Finitely many triangular inputs have a prescribed decimal difference

Let D(m) read the absolute differences between neighboring decimal digits of the ordinary natural number m, from the most significant digit to the least. For a single digit put D(m)=0, in agreement with the canonical definition. Define T(k)=k(k+1)/2 for k≥0.

**Theorem.** For every natural q, there are finitely many k such that D(T(k))=q. Consequently an infinite subset of A087597 requires unbounded outputs. More strongly, for positive outputs their cores q/10^v, where 10^v is the largest power of ten dividing q, are unbounded.

## Proof for one output

It is enough to consider m=T(k)>0. Let r be its decimal length, A its leading digit and ℓ the length of q, with ℓ=0 for q=0. Padding the differences with leading zeros to length r−1 shows r≥ℓ+1. All input digits at positions ℓ through r−1, counted from the units position zero, equal A. Thus, for a suffix value 0≤B<10^ℓ (including B=0 when ℓ=0),

    9m=A·10^r+9B−A·10^ℓ.

There are only finitely many A and B for the given q. Set y=3(2k+1) and C=8(9B−A·10^ℓ)+9. Then y²=8A·10^r+C. In particular C≡1 modulo 8, so C≠0 even when it is negative. Write r=3s+e, 0≤e≤2, and u=8A·10^e. Multiplication by u² gives the integral Mordell equation

    (uy)²=(u·10^s)³+u²C.

For each fixed A,B,e, the nonzero constant u²C defines a nonsingular Mordell curve and there are finitely many integral points. Each first coordinate in this image determines s, and the resulting m determines k. The omitted m=0 adds just one exception. This argument implies finiteness for any fixed finite set of outputs.

## Proof for trailing-zero-stripped outputs

Fix a positive core U. For q=U·10^v=T(j) one has (2j+1)²=8U·10^v+1. Write v=3s+e and take u=8U·10^e. The very same transformation gives (u(2j+1))²=(u·10^s)³+u². Again the constant is nonzero, so only finitely many v occur. Combining this with the first part gives the stronger assertion for A087597.

These finiteness assertions concern ordinary integers and do not compute the final exceptional input. The Lean file CanonicalDigitRun.lean proves the rescaling identity; the general integral-point theorem and the fixed-output word description are used in this paper proof.

## Sources

The primary OEIS statement and reference example m=171, D(m)=66 are at https://oeis.org/A087597. The decimal difference is at https://oeis.org/A040115.

For the classical global finiteness theorem, see M. A. Bennett and A. Ghadermarzi, *Mordell’s equation: a classical approach*, LMS J. Comput. Math. 18 (2015), 633–646, introduction, https://doi.org/10.1112/S1461157015000182. Their computation is conductor-independent here: only the unrestricted, qualitative fixed-nonzero-constant theorem discussed in their introduction is invoked.
