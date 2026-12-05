# Classifying every pair of positive integral inputs related by doubling

Let E be y²=(1+ax)(1+bx)(1+cx) with distinct positive integers a<b<c and the group identity at infinity. Suppose P and 2P both have positive integer abscissas. Write x(P)=u and x(2P)=v. Then, for an arbitrary positive integer v, the entire list is

    a=1,   b=4v+4,   c=(4v+3)²,   u=4v+1.

Conversely every such v gives the indicated pair. As a consequence an arbitrary curve in MO511399 has at most one pair of positive integer abscissas related by doubling. None has three positive integral abscissas related by two successive doublings. The family itself recovers the two previously studied sections of (1,b,(b−1)²). The classification addresses all positive coefficient triples.

## The tangent equation

Set A=abc, B=ab+ac+bc, C=a+b+c and F=Au³+Bu²+Cu+1. The change U=Au, V=Ay gives the monic cubic V²=U³+BU²+ACU+A². The usual tangent formula gives 4AFv=N, where

    N=A²u⁴−2ACu²−8Au+C²−4B.

In normalized root coordinates α=1/a, β=1/b, γ=1/c write S=α+β+γ, T=αβ+αγ+βγ, R=αβγ and f=(u+α)(u+β)(u+γ). Subtracting 4v from u gives

    f(u−4v)=S u³+3T u²+9R u+4SR−T².

Since T≤1 and u≥1, the right side is strictly positive. Also 4v≥u−S, since the tangent formula in these coordinates reduces this bound to (mn+nl+lm)²≥3mnl(m+n+l) at m=u+α,n=u+β,l=u+γ. The difference is half the sum of the squared pairwise differences of mn,nl,lm. Distinct α,β,γ make the bound strict. Thus 0<u−4v<S≤11/6. Integrality forces u=4v+1 and S>1.

If a≥2 the only possibilities with S>1 are (2,3,4) and (2,3,5). For (2,3,4), (u−1)AF−N=48u³+24u²−1. For (2,3,5), it is 6(5u³−5u²−5u−1). Both are positive for u≥5. Hence a=1.

## Bounding the smaller remaining coefficient

One must have b<5u. This is immediate for b≤3. For b≥4 write s=1/b and t=1/c. The exact sum of squares used above gives

    s+t = ½ ∑cyclic (u+α)(β−γ)² / ((u+β)(u+γ)),

where (α,β,γ)=(1,s,t), because u−4v=1. In the two terms containing (1−s)² and (1−t)², these squares are at least 9/16. The numerators have linear factors at least u, and the denominators are at most (u+1)(u+1/4). Thus

    2/b ≥ s+t ≥ 9u / (16(u+1)(u+1/4)) ≥ 25/(56u),

using u≥5. Consequently b≤112u/25<5u. The accompanying symbolic checker also verifies this exclusion by expanding N−(u−1)AF after u=X+5, b=5u+B₀ and c=b+C₀. Every coefficient is nonnegative and the constant is strictly positive.

## The integer discriminant forces b and c

With a=1, the polynomial (u−1)AF−N in c has discriminant

    b(u+1)²(u+3)(bu+1)²(bu−b+4).

At an integral root of the polynomial, this discriminant is an integer square. This also holds if the quadratic coefficient vanishes. Since u=4v+1, canceling rational squares gives b(v+1)(bv+1)=y₀² for a positive integer y₀. A rational number whose square is integral is an integer.

Set K=(2v+1)b+1 and k=K−2y₀. The identity K²−4y₀²=(b−1)² proves k is positive. Rationalization gives k=(b−1)²/(K+2y₀)<b/u, since y₀>bv. As b<5u, one has k≤4. Reducing (b−1)²=k(2K−k) modulo b shows b divides (k−1)². If k≥2, then b≤9 and k<b/u≤9/5<2. Therefore k=1. Substitution gives b=4v+4=u+3.

The polynomial for c now factors as

    ((u+2)²−c) · (c(u³+4u²+3u+1)−1).

The second factor is positive, hence c=(u+2)². At u the positive ordinate is (u+1)(u²+3u+1). At v the positive ordinate is (v+1)(2v+1)(4v+1). Substituting b and c in the tangent equation gives the claimed abscissa of the double for either sign of the point. Once a,b,c are fixed, u and v are fixed, which proves the uniqueness and excludes two successive positive integral doublings.

## Lean verification

PositiveDoubles.lean proves the equivalence for every ordered choice of five positive natural numbers, using the denominator-cleared tangent equation as its predicate. BoundsSmall.lean supplies the general inequalities. Arithmetic.lean, Force.lean and UnitEnd.lean handle the square discriminant, its integer root, and coefficient recovery. A separate theorem verifies the two ordinates. The proofs compile with core Lean 4.33.1 and use propext, Classical.choice and Quot.sound. The local search scripts provide additional arithmetic controls.
