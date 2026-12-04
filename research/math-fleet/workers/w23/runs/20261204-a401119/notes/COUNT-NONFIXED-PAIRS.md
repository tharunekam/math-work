# At least 2^(m/2−11) distinct nonfixed reciprocal pairs excluded in dyadic half-degree m≥64

This is an **ordinary proof**, not a kernel receipt. It counts exponent
orbits, rather than polynomial descriptions which might encode the same
power. It is a consequence of the rational-tangent theorem in Git blob
1f4234f751e4fa96a1145b7942c72b1c73c4e7f0. It does not show that *all*
noninverse orbits are absent.

Let m≥64 be a power of two, q=2^m, M=q+1 and L=2^(m/4−5)=q^(1/4)/32.
Choose a=2i, b=2j−1 for 1≤i,j≤L such that gcd(a,b)=1 and
gcd(ab,M)=1. Each slope s≡a/b mod M exists. By CRT there is a uniquely
defined unit d mod(q²−1) with d≡−1 mod(q−1) and d≡−s mod M. The two
moduli are coprime because q is even.

For these ratios a+b≤4L, so 1024(a+b)⁴≤2^18 L⁴=q/4≤q. The dyadic
rational-tangent theorem gives δ(d)≥6. The inverse map has the same
differential uniformity; its exponent is again normalized to −1 on the
base and its slope is s⁻¹. (To see the differential symmetry directly,
F(x+a)=F(x)+b is bijective, on substituting y=F(x), with
F⁻¹(y+b)=F⁻¹(y)+a for nonzero a,b. The zero-output row is empty for
a nonzero input difference and a permutation.)

Two normalized exponent residues are Frobenius-conjugate if and only
if their slopes agree up to sign. Indeed, a conjugation by 2^t preserving
the −1 residue mod(q−1) requires m∣t: the exact order of 2 mod(2^m−1)
is m, since no smaller positive power minus one reaches 2^m−1.
Modulo M, 2^m≡−1, supplying both signs. Our reduced positive fractions
give different slopes even up to sign. If a_i b_j≡±a_j b_i mod M,
the sum of the two positive products is at most 8L²<M. Thus the negative
sign is impossible, and the positive sign forces identical fractions
as integers, hence identical numerators and denominators. Likewise
a_i a_j≡±b_i b_j is impossible: the negative sign fails by size and
the positive sign by opposite parity. This includes i=j. Therefore none
of our fractions is reciprocal-fixed and no two produce the same unordered
reciprocal pair of Frobenius orbits.

It remains to count. A common prime divisor of a,b is odd. For each such
prime p≤2L there are at most L/p choices of i and L/p+1 choices of j.
The elementary telescoping bound

    ∑_(p odd) 1/p² ≤ ∑_(k≥1) 1/(2k+1)² < ∑_(k≥1)1/[4k(k+1)]=1/4

shows that discarded noncoprime pairs number at most
L²/4+L(1+log₂(2L)) ≤ L²/4+Lm/4. Here the latter term bounds the
ordinary harmonic sum up to 2L, and log₂(2L)=m/4−4.

For each prime p dividing M the order of 2 modulo p is 2m:
it divides the power of two 2m, but cannot divide m since 2^m≡−1
and p is odd. Thus p≥2m+1. Write ω for the number of distinct such
primes. Then (2m+1)^ω≤M<2^(m+1), hence ω≤(m+1)/7 as 2m+1≥129.
The union over unit failures discards at most

    ∑_(p|M) [2L²/p+L] ≤ 2ωL²/(2m+1)+ωL < 0.15L²+Lm/4.

The coefficient bound follows from 2(m+1)/(7(2m+1))≤130/903<0.15
for m≥64. Also L≥16m: at m=64 this holds, and doubling m multiplies L
by 2^(m/4)≥2, preserving the inequality. In total the number retained is
at least (1−1/4−0.15−1/32)L²>L²/2 = 2^(m/2−11). Every retained pair
of integers yields a different pair of actual exponent orbits as claimed.
