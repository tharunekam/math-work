# The prime-power divisors of a marked input

Let F(X)=(1+aX)(1+bX)(1+cX), where 0<a<b<c are positive integers. Let F(x)=y² with positive integers x,y, and let n=p^e divide x, with e≥1. The coefficient bounds below need no rank computation.

* For odd p, n³<3c²x². For p=2, n³<6c²x², improving to n³<c²x² when a+b+c is even. In particular every odd prime-power input has x<3c², and every power-of-two input has x<6c².
* For all primes, n≤√x exp(6√(log x log(64c))). The logarithms are natural.
* On c=a+b, every prime-power input has x<c. In this family the exponent 1/2 in the general estimate can be attained, with a constant depending only on the coefficients, for all prime-power divisors of arbitrary x.

## A quadratic approximation and its exceptional abscissa

Put s=a+b+c, Q=ab+ac+bc, P=abc and Δ=s²−4Q. Write T=8+4sx−Δx². Direct multiplication gives

    (8y−T)(8y+T)=x³(64P+8sΔ−Δ²x).

If p is odd, both factors cannot vanish modulo p because y is a unit there and their sum is 16y. Thus n³ divides one factor. For p=2, y is odd and the smaller of the two valuations is at most four. If e≥3 then 8 divides x, so 8 divides 64P+8sΔ−Δ²x. Consequently n³ divides twice one of the factors. If s is even then Δ=s²−4Q is divisible by four, 64 divides 64P+8sΔ−Δ²x, and 4n³ divides one factor. For e≤2 use n≤4<c² and n≤x directly.

For x≥c² and either sign,

    |8y±T|/x² ≤ |Δ|+8y/x²+4s/x+8/x² < 3c².

Indeed, Δ=(b−a)²+c²−2c(a+b) decreases in both a and b on 0<a<b<c. The extreme triples with c fixed have (a,b)=(1,2) and (c−2,c−1), yielding |Δ|≤3c²−6c−1. Since cx≥27, (1+1/(cx))^(3/2)<17/16. Hence the three remaining terms sum to at most (17/2)√c+12/c+8/c⁴<6c+1. For c≥4 it follows at once from (17/2)√c≤(17/4)c and 12/c+8/c⁴<4. For c=3 its left side is less than 19. When neither sign vanishes these inequalities give the first assertion, including the even-s case at two. For x<c² the required estimates follow directly from n≤x.

If a factor vanishes then Δ≠0 and x=8(sΔ+8P)/Δ². Conversely at this value the quadratic approximation supplies a rational ordinate. Any rational ordinate whose square is integral is an integer. For this abscissa to be positive, t=c−a−b must be positive, since

    x=8t(t+2a)(t+2b)/(t²−4ab)².

In fact every prime-power divisor of this exceptional integral x is less than c². First divide a,b,c by g=gcd(a,b,c). The primitive coefficients have exceptional abscissa gx, so it suffices to bound each primary component there. In the primitive triple an odd prime cannot divide all of t,t+2a,t+2b. Its component in the exceptional value is at most (t+2a)(t+2b)=c²−(a−b)². If t is odd, its 2-valuation is three. If t=2r then x=4r(r+a)(r+b)/(r²−ab)². At most two of r,r+a,r+b are even since otherwise all three original coefficients would have been even. The 2-primary component is at most 4(r+a)(r+b)=c²−(a−b)². This handles the exceptional value even when x is composite.

## Uniform approximation at every order

Fix an integer k≥3. The formal expansion of √F with constant term 1 has coefficients f_i such that 4^i f_i is an integer of absolute value at most (12c)^i. Indeed, the individual binomial coefficients in √(1+uX) have dyadic denominators dividing 4^i, by the Catalan formula. The convolution for f_i has at most 3^i terms for i≥1, each of absolute value at most c^i.

There are k+1 undetermined coefficients in polynomials A,B of degrees at most floor((k+1)/2),floor((k−2)/2), respectively. Match the coefficients of A−B√F through degree k−1. Multiplication of equation i by 4^i gives an integral homogeneous system with entries bounded by (12c)^k. There is a nonzero integral kernel vector of height at most H=k!(12c)^(k²). This follows by choosing independent columns and one more column, and applying the determinant formula on independent rows. B cannot vanish identically because deg A<k. Since F has three distinct simple roots, A²−B²F is nonzero.

Divide the common power X^j out of A,B, keeping the same letters for the reduced polynomials. The resulting norm is divisible by X^(k−j) and has degree at most k+1−2j, so j≤1. The reduced constant terms satisfy A(0)=B(0)≠0. The norm is X^(k−j)(U+VX), allowing V=0. The absolute values of U and V are bounded by

    H₀=2(k+1)H²(1+c)³.

To see this, bound each coefficient of a square by (k+1)H² and use the sum F(1)≤(1+c)³. For x>H₀ the norm is nonzero. If e≤v_p(A(0)) then n≤H<√x. Otherwise v_p(A(x))=v_p(A(0)). The smaller valuation of A(x)±B(x)y is at most v_p(2A(0)), while their product is divisible by n^(k−j). Since |A(x)±B(x)y|≤(k+1)H[1+(1+c)^(3/2)]x^((k+1−2j)/2), we obtain

    n ≤ H₀^(1/(k−1)) x^(1/2+1/(2k)).

Here (k+1−2j)/(k−j)≤(k+1)/k. This argument also works when a branch value is negative; absolute values occur throughout.

Write L=log x, D=log(64c). We have log H₀≤3k²D. For example use 2 log(k!)≤k², 3 log(1+c)≤k²D/3 and log(2(k+1))≤k²/2. If L≥108D take k=floor(√(L/(12D))), so k≥3, k≥(3/4)√(L/(12D)) and x>H₀. The excess log(n/√x) is at most

    3k²D/(k−1) + L/(2k) ≤ 4√(LD).

For L<108D the elementary bound n≤x gives log(n/√x)≤L/2<6√(LD). This proves the uniform estimate.

## The plane c=a+b

Here F(x)=L(L+abx²) with L=1+cx. Consequently

    (2L+abx²−2y)(2L+abx²+2y)=a²b²x⁴.

Both factors are positive. At an odd p dividing x their smaller valuation is zero, and at 2 it is at most two, by the difference 4y. For m=x/n this gives

    n² ≤ ab m²+2√(1+cx)                       if p is odd or ab is even,
    n² ≤ 4ab m²+4√(1+cx)                     otherwise.

Indeed, the larger real factor is (√L+√(L+abx²))². Use n⁴≤this value in the first case, and n⁴≤4 times this value in the second, take a square root, and rearrange. If the side to be squared is negative the resulting upper bound holds directly. Since x≥1, the same factor is ≤x²(√(1+c)+√(1+c+ab))², also giving the stated square-root exponent for fixed coefficients.

For x=n, in the first case x≥c would give x²≤x²/4+2√(1+x²), impossible for x≥3. In the second case x is even and a,b are odd. For x≥c+2, the inequalities (x²−c²)/4≥(x+c)/2≥√(1+cx) contradict x²≤4ab+4√(1+cx), since 4ab<c². Only x=c remains. The large factor absorbs the 2-adic divisor x⁴/4; equivalently pick a sign with u=2(±y−L)/x² integral, because (y−L)(y+L)=abx²L and the lesser 2-valuation is one. Substitution gives u²x²=4(ab−u)L. Thus h=4(ab−u)/x² is a positive integer, with u²=hL. At x=c≥8, h≥2 would give c²≤4ab/h+4√((1+c²)/h)<c²/2+2√2√(1+c²)<c², impossible. For h=1, u²=c²+1 is impossible. The only smaller even c admitting positive distinct odd a,b and equal to a power of two is c=4, with (a,b)=(1,3), and F(4)=1105 is nonsquare. This proves x<c in every case.

## Numerical controls

The separate exact verifier checks 8,314,880 coefficient/input cases (4060 triples with c≤30 and x≤2048), all 698 marked pairs in that box, all 1,607 positive integral exceptional osculating cases with c≤100, and the order-3 through order-16 polynomial approximation systems on six distinct curves. These finite controls supplement the unbounded proof.

The c=a+b census reuses the 1,027,761 distinct primitive models of PositiveInputs.md. Above 65,536 it checked 226,900,545 additional prime-power abscissas with base prime ≤97 within the proven caps, using exact GMP square tests. There were no additional inputs. This completely covers those 25 prime bases on every one of the models. For 61,644 models the bounds already put *all* prime-power inputs within the completed 65,536 box. Indeed x<c implies the integer caps x²≤ab+2c−1 in the first case or x²≤4ab+4c−1 in the second case.

On all 41 models with two previously known positive inputs, every x between 1 and 50,000,000 was checked. Of 2,050,000,000 cases, 227 passed the modular filters and all were checked with integer square roots. These checks recovered the known inputs in the box and yielded no additional marks. On each of the 41 models the fully unbounded prime-power sector lies inside this box.

The coefficient constructions and all original bounded sums are reproducible from the earlier PositiveInputs.md packet. Run python3 verify-prime-power.py for the analytic controls and python3 replay-plane-powers.py PATH for the model and 41-fiber receipts, where PATH is the directory containing PositiveInputs.md, pure-seeds.mjs and exact-results.json.
