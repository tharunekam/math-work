# The B = 6 section and the input 4

For the coefficient triple (8,b,576b³+432b²+105b+8), the positive linear section x=24b+10 exists for b=3(w²−9)/64 with w>3 and w²≡9 mod 64. This follows from (1+cx)=(1+bx)(24b+9)² and 1+8x=9w². At input 4 the factorization from this substitution is equivalent to 3(3w²−11)²−704z²=64. Indeed (1+8·4)(1+4b)(1+4c)=9(4b+1)²·11(192b²+96b+11), so the reduced condition is 192b²+96b+11=11z². Setting t=(3w²−11)/16 converts it to 12t²−11z²=1 with 3w²=16t+11. Here t is a positive integer and z is odd.

## A quadratic norm and a conic

The integers of Q(√−11) are Z[(1+√−11)/2]. They are norm-Euclidean. Rounding first to the nearest horizontal lattice row and then to the nearest point on that row leaves squared distance at most 11/16+1/4<1. Thus they form a unique factorization domain. The norm formula gives units ±1.

The element (1+z√−11)/2 and its conjugate are coprime since their sum is 1. Their product is 3t². The prime 3 splits as the two conjugates of π=(1+√−11)/2, which are nonassociate of norm 3. Unique factorization, with conjugation if necessary, gives (1±z√−11)/2=ε π ((a+b₀√−11)/2)², with ε=±1 and a≡b₀ mod 2. Taking traces and norms yields a²−22ab₀−11b₀²=4ε and t=(a²+11b₀²)/4. Reduction modulo 3 gives (a+b₀)²≡ε, hence ε=1. Substituting in 3w²=16t+11 gives

    12w² = 27a²−242ab₀+55b₀².

If b₀=0 then a=±2 and w=3. Otherwise write (2w−3a)/b₀=p/q in lowest terms with q>0. Substitution gives Ba=Ab₀, with A=55q²−3p² and B=2q(9p+121q). The case B=0 would force A=0, contrary to the identity below. Writing h=gcd(A,B)>0 gives (a,b₀)=k(A,B)/h, with |k|=1 or 2 since gcd(a,b₀)² divides 4.

## Divisors and the quartic

The identity

    27A+(9p+121q)(9p−121q)=−13156q²

bounds h. For an odd prime ℓ≠3 dividing h, ℓ cannot divide q, and its full power in h divides both A and 9p+121q. Thus it divides 13156=4·11·13·23 with exponent at most one. For p,q odd, A≡4 mod 8 and 4 divides B. In the other parity cases A is odd. If 3 divides q, the 3-adic order of A is exactly one. Otherwise A≡q² mod 3 is nonzero. Finally A²−22AB−11B²=(2h/k)² is divisible by 3 because A+B≡0 mod 3. Hence 3 divides h and q.

Write q=3v. We have A'=A/3=165v²−p², B'=B/3=6v(3p+121v) and h'=h/3. The possible h' are all products of one element from each of {1,4},{1,11},{1,13},{1,23}. Now

    F(p,v) = p⁴+396p³v+12078p²v²−352836pv³−8405991v⁴
           = A'²−22A'B'−11B'² = (2h'/k)².

This is a list of 32 positive targets. The monic polynomial F(x,1) is irreducible over Q because its reduction modulo 5 has no monic divisor of degree 1 or 2. The verifier checks all 30 possible divisors. Every admissible w>3 yields an integer pair (p,v) in this list with v>0 and gcd(p,3v)=1. For each returned pair the inverse construction recovers k, a, b₀, w and tests the original square conditions with integer arithmetic.

## Reproduction and scope

Run python verify.py results with PARI/GP on the executable search path. The verifier uses thueinit(P,1) and thue(T,N) for every target. Flag 1 selects the unconditional number-field computation. The resulting JSON contains every returned pair, both signs, direct substitution checks and the complete list of positive admissible lifts. The argument addresses simultaneous membership of 4 and the linear section for this coefficient family. Other fifth inputs and the general six-input problem require separate arguments.

PARI/GP reference: https://pari.math.u-bordeaux.fr/dochtml/html-stable/General_number_fields.html#thue

## Certified result

PARI/GP 2.19.1 solved all 32 Thue equations with the unconditional flag on December 6, 2026 (UTC). Exactly three targets have solutions.

| Target | All pairs (p,v) |
| ---: | --- |
| 1 | (−1,0), (1,0) |
| 16 | (−2,0), (2,0) |
| 173080336 | (−121,3), (121,−3) |

The other 29 targets have no integer pairs. The first four returned pairs have v=0; the remaining two satisfy 3p+121v=0, hence B'=0 and b₀=0. This exhausts the descent's b₀≠0 case. The excluded case b₀=0 gives |w|=3, |z|=1, which solves the original quartic by substitution.

The same list solves the quartic for **all** integers w,z. The equation forces w odd modulo 4. Then u=(3w²−11)/8 is an integer and 3u²−11z²=1. Odd u would give z²≡2 mod 4, so u is even and t=u/2 is integral. For |w|=1 this is impossible, while |w|≥3 yields t>0 and the preceding descent applies to |w|. Thus the complete solution set of 27w⁴−198w²+299=704z² is (±3,±1), with independent signs. No positive parameter in this B=6 linear-section family admits the extra input x=4.

All 32 native rows and a second exact substitution for every pair are recorded in [certified-result.json](certified-result.json). [Native solver run](https://github.com/tharunekam/math-work/actions/runs/47597622548/job/145918219270)

### Rational rescalings of the five marked sections

Start with a positive rational parameter q in (8,q,c(q)) and multiply all three coefficients by a positive rational r, dividing the marked inputs by r. Suppose the coefficients of the rescaled triple are integral and both 3/r and 4/r are integers. Their difference gives 1/r∈ℤ, and the integral coefficient rq then gives q=(rq)(1/r)∈ℤ. The product at the rescaled linear section is unchanged by rescaling. Its squarefree part is that of 192q+81, hence its being square forces 192q+81=9w² with w an integer. The condition at 4/r yields exactly the already solved quartic. Therefore no positive rational chart scaling can realize all five specified marked inputs on an integral triple in this B=6 family.
