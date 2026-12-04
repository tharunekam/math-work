# Repeated-threes output indices exclude every fixed rational-polynomial input index

Let T(n)=n(n+1)/2 and let D concatenate the absolute differences of adjacent digits in the ordinary decimal expansion. Fix a nonconstant polynomial P over the rationals. Only finitely many positive integers k have n=P(10^k) a natural number with

    D(T(n)) = T((10^k−1)/3).

This exclusion concerns a triangular output family with a denominator divisible by 3. The result uses only decimal prefixes, polynomial degrees and the valuation at 11. It supplies no cutoff for arbitrary input indices.

## The decimal prefix estimate

Write X=10^k. The target word is k−1 fives followed by 6 and k−1 ones. Suppose m=T(n) has L digits. Then L≥2k and h=L−2k≥0. Its leading digit a belongs to {1,…,9}. Its first h digits equal a, and the following k digits start with a and alternate with b, where b=a+5 for a≤4 and b=a−5 for a≥5. A decimal infinite stream with these same first h+k digits, scaled to L integer places, has value

    F = (a/9)·10^L + ((b−a)/99)·10^(2k).

Indeed the infinite constant-a stream, scaled to 2k integer places, has value (a/9)10^(2k). Replacing its digits by a,b,a,b,… adds (b−a)10^(2k)/99. The original leading h digits stay fixed. The half-open intervals of width 10^(L−h−k)=X cut at this prefix contain both m and F. In particular |m−F|<X. This also holds when b=0, since the alternating tail retains infinitely many nonzero digits.

## Polynomial comparison

Suppose infinitely many k work. Then P has positive leading coefficient. Put Y=2P+1 of degree d≥1 and write U for its leading coefficient. Since m=(Y(X)^2−1)/8, the limit of m/X^(2d) exists and is positive. Hence L−2dk is bounded and integral. Pass to an infinite subsequence on which this offset t and the leading digit a are constant. Set A=8a10^t/9 and B=8(b−a)/99. The prefix estimate implies

    Y(X)^2 = A X^(2d) + B X^2 + O(X).

All quantities on the right other than X are fixed on this subsequence. A polynomial bounded by O(X) at an unbounded sequence cannot have degree greater than one.

If d=1 then t=h≥0 and U²=8(11a10^t+b−a)/99. The numerator is nonzero modulo 11 since b−a=±5. Its 11-adic valuation is −1, impossible for the square of a rational number.

If d≥2 then U²=A, and U is an 11-adic unit since 1≤a≤9. The term B X² is nonzero, so Y must have a nonzero term below its leading term. If V X^e is the highest such term, the second-highest term of Y² is 2UV X^(d+e). Comparing coefficients of degree at least two forces d+e=2. Thus d=2, e=0 and Y=U X²+V with 2UV=B. Since v_11(B)=−1 and v_11(U)=0, v_11(V)=−1. For every X=10^k the term U X² is an 11-adic unit, so Y(X) has valuation −1 and cannot equal the integer 2n+1. This contradicts every remaining case.

Constant P also yields only finitely many hits since the target output grows strictly with k. The argument leaves moving ordinary indices and non-polynomial families open. The finite search in the adjacent README has different coverage and is independent of this exclusion.
