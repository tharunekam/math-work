# Effective growth and rational leading digits for exact triangular outputs

Let T(n)=n(n+1)/2, F(n)=D(T(n)) and n≥1. All logarithms are natural. This note gives two effective bounds, including an improvement that uses triangularity of the output. For arbitrary indices we also determine all subsequential limits of log F(n)/log n.

## Uniform distance to a repdigit

For m with L digits and leading digit b, put R=b(10^L−1)/9. Then
|m−R|/10 ≤ D(m) ≤ 90|m−R|.
If m=R, both sides vanish. Otherwise let j be the highest position where a digit differs from b. The position immediately above j equals b, so 10^j≤D(m)<10^(j+1). Also |m−R|<10^(j+1). If the differing digit is larger, b≤8 and compensation by lower digits is at most b(10^j−1)/9. If smaller, cancellation is at most (9−b)(10^j−1)/9. Thus |m−R|≥10^j/9. The upper estimate on D holds for padded internal differences when R is any constant word of the same length, including all zeros or all nines: even if j is the very top position, the numeric difference statistic is still below 10^(j+1).

## An effective bound for every index

Let H=log(6n+3). Then

    F(n) ≥ H / (121927680000 · log(e+H)²) − 63/80.

Write m=T(n), and use b,L as above. The signed telescoping identity in SMALL_VALUES.md gives E=9(2n+1)²−8b10^L with |E|≤U=80F(n)+63 and E≡1 mod 8. Split L=3v+r, 0≤r≤2. Take c=b10^r, X=2c10^v, Y=3c(2n+1). Then Y²=X³+B with B=c²E≠0. The integer c is at most 900 and its radical is at most 70, by checking b=1,…,9. Hence |B|≤810000U and r₂(B)≤4900U, where r₂ is the product of p^min(2,v_p(B)) over p dividing B.

Von Känel's Corollary 7.4 for integral Mordell points gives log Y≤log|B|+4A(log A)², A=2^8·3^5 r₂(B). Put x=304819200U. Since A,|B|≤x, it follows that H≤5x(log x)². If x<H then log x<log(e+H), and if x≥H the weaker inequality x≥H/[5log(e+H)²] is immediate. Rearranging that inequality proves the displayed bound.

## An effective superlinear bound for exact pairs in the rational cases

Assume F(n)=T(j) and 8b·10^(L mod 2) is a square. For all sufficiently large such n,

    F(n)/n ≫ (log n / (log log n)²)^(1/4)

with effective absolute constants. In particular, for any fixed positive K only finitely many such pairs have F(n)≤Kn; the proof gives an effective procedure to bound their possible indices. RATIONAL_CENTERS.md gives the exact answer for K=1.

Put k=floor(L/2), q=10^k, s=sqrt(8b·10^(L mod 2)), and t=3(2n+1)−sq. Here s∈{4,8,20}, t is odd and nonzero, and q is comparable to n by digit length. The difference of squares E=t(3(2n+1)+sq) and the bound |E|≤80F(n)+63 give F(n)≫n|t| for sufficiently large n. Conversely |9(m−R)|=|E+8b−9|/8, so the repdigit comparison gives F(n)≪n|t|. Every comparison here has effective absolute constants.

If q≤t²+9 then |t|≫sqrt(n) for large n, more than required. Otherwise write m=hq+r, 0≤r<q, and u=(t²−9)/8. An exact expansion gives

    9m=(s²/8)q²+(s/4)tq+u.

The coefficients s²/8 and s/4 are integers. Thus 9r=a q+u for an integer 0≤a≤9, since −1≤u<q. The lower k-digit block differs from the repdigit a(q−1)/9 by (u+a)/9. Its padded internal difference number B₀ is therefore nonnegative and at most 10|u+a|=O(1+t²).

For large n we have k≥1 and h>0. The boundary between h and the padded lower block contributes its absolute digit gap g at position k−1. Consequently

    F(n)=A·10^(k−1)+B₀,     A=10D(h)+g.

The number A is a nonnegative integer and A=O(1+|t|) by F(n)≪n|t| and q comparable to n. If A=0 then n|t|≪1+t², which already implies the asserted bound. Otherwise put y=2j+1 and write k−1=3v+w, 0≤w≤2. Let C=8A10^w, X=C10^v and Y=Cy. Then

    Y²=X³+C²(8B₀+1).

The Mordell parameter is a *positive* integer of size O((1+|t|)^4). Its r₂ is bounded by the same quantity. Von Känel's estimate yields log Y≪(1+|t|)^4 log²(2+|t|), effectively. On the other hand Y≥y=sqrt(8F(n)+1)≫sqrt(n). If |t|≥(log n)^(1/4) the result follows at once. Otherwise log(2+|t|)≪log log n, and solving the inequality gives the result using F(n)≫n|t|. This theorem restricts the three stated leading cases only.

## The whole range of growth exponents

For unrestricted indices, SMALL_VALUES.md proves F(n)≫ε n^(1−ε) using Ridout's theorem. The upper bound F(n)≤n² is immediate. For x=10^k and n₀=(x−1)/3 with k≥2, F(n₀)=15·10^(k−2) and T(n₀) exceeds its corresponding repdigit by (n₀+3)/6. For any 0<α<1, take n=n₀+floor(n₀^α). The increase in T is asymptotic to n₀^(1+α) and is o(n₀²), so the leading digit and length remain the same. Indeed the normalized leading value of T(n₀)/10^(2k−2) tends to 50/9, strictly between 5 and 6. The repdigit comparison now gives F(n) comparable to n^(1+α). The exponent 1 occurs along n₀. The exponent 2 occurs along n=10^k, since T(n) begins with digits 5 and 0 for k≥2. Thus the subsequential limit set of log F(n)/log n is exactly [1,2].

References: [R. von Känel, Integral points on moduli schemes of elliptic curves, §7.3.2, Corollary 7.4](https://doi.org/10.1112/tlms/tlu003). [D. Ridout, Rational approximations to algebraic numbers](https://doi.org/10.1112/S0025579300001182). The arithmetic bounds above are paper proofs using those published theorems.
