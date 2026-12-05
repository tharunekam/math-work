# A density-one obstruction for binary geometric sums

Let s≥1 and k≥2 be integers and d=1+2ˢ+⋯+2^((k−1)s). Suppose 3∤d and k+1 has an odd divisor m≥5 coprime to s. Then for every even n with

    2^(n/2) ≥ 2(d−3)²(d−5)+9

the direction-one differential of x↦xᵈ on GF(2ⁿ) has a fibre of size at least six. For each fixed s this covers a density-one set of eligible lengths, and the same conclusion holds jointly among eligible parameter pairs in growing rectangles. The field-size bound is per exponent. The argument uses the [singleton-fibre criterion](SINGLETON-FIBRES.md).

## Cubic twists of the inverse

Put q=2ᵐ and N=q²−1. If s is even, its multiples visit every even position modulo 2m once per m terms, because gcd(m,s)=1. Write k+1=Lm. The rotated exponent 2ˢd equals the sum of the first k+1 summands minus one. It is congruent to L·N/3−1 modulo N. The rotated function on nonzero inputs of GF(q²) is therefore χ(x)ʰ/x, where χ(x)=x^(N/3) and h≡L mod 3. Output Frobenius preserves fibre sizes over GF(q) and permutes the nonbinary values.

For each tag z∈GF(q), the two roots x,x+1 of X²+X=z lie in GF(q²). At z≠0 both inputs are nonzero. If x belongs to GF(q), its cubic character is one, as 3 divides q+1. Otherwise x^q=x+1. The two character factors are λ and λ^q=λ⁻¹. When both are one the derivative output is 1/z. If λ≠1, its output is

    y=λ/x+λ⁻¹/(x+1)=(x+λ)/z.

Here λ+λ⁻¹=1. The element t=x+λ belongs to GF(q) and z=t²+t+1. For y≠0 this gives c=1/y=t+1+1/t. Thus t²+(c+1)t+1=0. If c≠1 a rational t requires the absolute trace of 1/(c+1) to be zero, by the Artin–Schreier criterion and invariance of trace under squaring.

There exists c≠0,1 with Tr(c)=0 and Tr(1/(c+1))=1. To see this, let A be the trace-one elements of GF(q)* and B their reciprocals. Both have size q/2 and contain 1. If their intersection were just 1, their union would exhaust the q−1 nonzero elements. Then Tr(a)+Tr(1/a)=1+δ₁(a) on the multiplicative group. As polynomials reduced modulo X^(q−1)−1, the left side has at most 2m monomials from the signed powers ±2ʲ. The right side has the q−2 monomials X through X^(q−2), by the geometric-sum formula for δ₁. Since q−2>2m for m≥5, uniqueness of polynomial interpolation contradicts their equality. Take a second a∈A∩B and put c=a+1.

The two lifts of z=c are rational since Tr(c)=0. They give the output 1/c. Any other tag with trivial character giving this output would equal c. Nontrivial character tags are ruled out by the trace obstruction. At zero the output is one. Thus the folded polynomial has a singleton fibre at a nonbinary output.

If s is odd, eligibility forces k odd, since the terms alternate modulo three. Then 2m divides k+1, and gcd(2m,s)=1. Every complete 2m-block visits all positions, so the rotated exponent is −1 modulo N. Its folded output is 1/z on every nonzero tag and one at zero. Consequently every nonbinary output is a singleton. This untwisted argument also works for m=3 when s is odd, 3|k+1 and 3∤s. For even s it works at m=3 when 9|k+1 and 3∤s, because L≡0 mod 3.

## Removing the dependence on the test field

The multiplicative order of 2 modulo d divides sk. The odd part r of d−1 equals 1+2ˢ+⋯+2^((k−2)s), and divides 2^(s(k−1))−1. Finite critical inputs of (X+1)ᵈ+Xᵈ are 1/(w+1) for w≠1 of order dividing r, by differentiating. For r=1 there are none. Thus the finite critical values lie in GF(2^(s(k−1))). The substitution z=x²+x is étale and surjective over the algebraic closure, so this includes all finite critical values of the folded polynomial. The odd integer m divides k+1 and is coprime to s. It is therefore coprime to sk and to s(k−1). The selected nonbinary output on undoing the Frobenius rotation is unramified and the chosen extension degree m is coprime to ord_d(2). The singleton-fibre theorem gives the six inputs and its explicit bound. Here d≥7 automatically for the admissible parameters.

## Counting the parameters

For fixed s it is enough that k+1 have a prime factor p≥5 not dividing s. Every possible exception has k+1 supported on the finite set of primes dividing 6s. Up to K, such integers number at most the product of 1+floor(log_p(K+1)) over those primes. This is O_s((log K)^ω(6s)), where ω counts the distinct prime factors. The eligible lengths have positive density: k odd for odd s and 3∤k for even s. If 3|d there is no power permutation in any even dimension.

For a finite set of primes p≥5, the class p|k+1, p∤s occupies p−1 out of p² residue pairs at each prime. The Chinese remainder theorem makes the proportions independent across these primes and independent of eligibility modulo six. As both sides of a parameter rectangle grow, the upper relative density of exceptions is at most the product of 1−(p−1)/p². This tends to zero as the set of primes increases by divergence of the sum of reciprocal primes.

The auxiliary replay evaluates all three actual folded powers on each listed field, including composite odd degrees, and checks the explicit trace-selected singleton outputs. Its field-polynomial, generator and multiplicity checks are independent of the density proof.
