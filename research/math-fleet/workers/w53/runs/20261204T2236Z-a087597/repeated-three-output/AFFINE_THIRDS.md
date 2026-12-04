# Affine thirds with persistent runs of fives or eights

Let T(n)=n(n+1)/2 and let D take absolute differences of adjacent canonical decimal digits. Fix a positive integer u congruent to 1, 4, 5 or 8 modulo 9, an integer v with 3|(u+v), and a rational function f in Q(X). Only finitely many positive integers k satisfy

    n=f(10^k) in the natural numbers,    D(T(n))=T((u·10^k+v)/3).

On the right the index is a natural number for all sufficiently large k. No bound on its inverse triangular inputs is asserted when they may depend arbitrarily on k.

## The prescribed prefix

Write X=10^k and Q=T((uX+v)/3). Then

    Q/X² = γ + O(1/X),       γ=u²/18.

The integer part of 10γ is followed by an infinite fractional part δ/9, where δ is the least nonnegative residue of 5u² modulo 9. It equals 5 for u≡±1 and 8 for u≡±4. Thus the significant digits of γ have a fixed finite prefix followed by a constant run of δ. Choose the unique integer r satisfying 10^(r−1)<γ<10^r. The inequalities are strict since γ is nonterminating. Eventually Q has exactly ℓ=2k+r digits. Its digit word is read as the fractional expansion of Q/10^ℓ, with no omitted initial digits.

Set θ=γ/10^r, which starts with a nonzero digit after the decimal point. Let q≥0 be fixed such that all digits of θ after the first q equal δ. For any N≥q the distance from 10^N θ to the nearest integer is min(δ/9,1−δ/9)>0. We have |Q/10^ℓ−θ|≤K/X for a fixed K. Choose an integer c≥0 with K·10^(−c)<min(δ/9,1−δ/9). Taking N=k−c≥q ensures floor(10^N Q/10^ℓ)=floor(10^N θ). Hence the first N output digits are precisely those of θ, including N−q consecutive differences δ after its initial q digits.

## Padding and the forced inverse tail

Let m=T(n) have L digits and D(m)=Q. Then h=L−1−ℓ≥0 counts the initial zero differences. The first h+1 input digits are the same nonzero leading digit a. Remove the first h copies, leaving an active word of length ℓ+1 whose first digit is still a. For the initial q differences there are only finitely many inverse digit paths. Denote the resulting digits by d_0=a,d_1,…,d_q. Every digit has at most one neighbor at distance δ when δ=5 or 8. Across the following run the digits therefore alternate between d_q and its unique legal neighbor b. Paths without a legal neighbor cannot occur once N>q. In particular b−d_q is either δ or −δ.

Form the infinite decimal fraction z with digits d_0,…,d_(q−1) followed by d_q,b,d_q,b,… . If q=0 this is simply the alternating expansion starting at d_0=a. For an integer I encoding the first q digits (I=0 if q=0),

    z=I/10^q + (10d_q+b)/(99·10^q).

The numerator 10d_q+b is congruent to b−d_q modulo eleven, nonzero even when one of the digits is zero. Hence v₁₁(z)=−1. The rational number F formed by retaining the first h copies of a and continuing with this infinite active word, scaled to L digit places, satisfies

    F=(a/9)10^L + 10^(ℓ+1)(z−a/9).

This accounts for all leading padding, including h=0. The active words agree in at least N+1 digits, so |m−F|≤10^(ℓ−N)=O(X). Since ℓ=2k+r, on each fixed choice of a and initial path this gives

    m=(a/9)10^L + C X² + O(X),
    C=10^(r+1)(z−a/9),       v₁₁(C)=−1.

The finitely many initial choices include every path, even when the prescribed fixed prefix branches.

## Polynomial comparison and rational functions

Suppose first f is a nonconstant rational-coefficient polynomial with infinitely many hits, and put Y=2f+1, d=deg Y≥1. Its leading coefficient U is positive. Since m=(Y(X)²−1)/8 grows as (U²/8)X^(2d), the integers L−2dk are bounded. Pass to an infinite subsequence on which this offset t and the finite initial digit path, including a, are constant. No unique offset at a leading-power boundary is needed. Then

    Y(X)²=A X^(2d)+B X²+O(X),
    A=8a10^t/9,  B=8C,  v₁₁(A)=0,  v₁₁(B)=−1.

Every coefficient of degree at least two must agree, as a nonzero polynomial of degree at least two cannot be O(X) along an unbounded sequence. If d=1 this yields U²=A+B, whose valuation at eleven is −1, impossible. If d≥2 then U²=A, so v₁₁(U)=0. The nonzero coefficient B shows Y cannot be a monomial. Let V X^e be its highest term below U X^d. The second-highest term of its square is 2UV X^(d+e), forcing d+e=2. Therefore d=2, e=0 and 2UV=B. Now v₁₁(V)=−1 while U·10^(2k) is an 11-adic unit, so Y(10^k)=U·10^(2k)+V is never an integer. Constant f gives only finitely many hits since Q grows unboundedly.

For general f divide in Q[X] to write f=p+g, with p polynomial and g a proper rational function. Exclude its finitely many poles. Some integer M≥1 satisfies M p(n)∈Z for every integer n. If f(10^k) is integral for infinitely many k, then g(10^k) belongs to (1/M)Z at each such k and tends to zero. It therefore vanishes at infinitely many distinct arguments, forcing g=0 identically. The polynomial argument applies.

## A distinct example and the scope of the method

Take u=4, v=−1. The output is (8X²+2X−1)/9 and its word consists of k−1 eights, one nine, and k ones. Indeed the prefix of k−1 eights followed by nine has value (8X+1)/9; appending k ones gives X(8X+1)/9+(X−1)/9. At k=3 the index is 1333 and its triangular number is 889111. The only digit pairs at distance eight are 0↔8 and 1↔9. This is different from the repeated-threes example u=1,v=−1. In the unused unit classes u≡±2 modulo nine the constant run is two, which permits the nonalternating legal walk 2,4,6,4,2. The present forced-alternation argument supplies no conclusion in those classes or for genuinely denominator-nine slopes.
