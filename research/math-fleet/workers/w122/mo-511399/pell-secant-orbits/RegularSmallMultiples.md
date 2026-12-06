# Small multiples on every positive regular specialization

Let 0<a<b be integers. An integral positive regular mark x is equivalent to c=a+b+abx. Write p=ab and s=a+b, let P₀ be (0,1) on y²=(1+az)(1+bz)(1+cz), and let T_c be the rational 2-torsion point with abscissa −1/c. Translation of P₀ by T_c gives the regular abscissa x. The other two nontrivial 2-torsion translations of every multiple of P₀ lie on the bounded real component and have negative abscissa.

**No distinct secant partner for the regular mark.** By InverseSecants.md its only possible distinct partner under translation by ±2P₀ is the abscissa y of 3P₀+T_c. With L=3px²+4sx+4 it is

    y = x(p²x⁴−16px²−16sx−16)/L².

In the difference formula of that note, the two signed ordinates at x are ±(1+ax)(1+bx). The positive choice returns x, and the negative gives the displayed expression. Suppose y were a positive integer. Put j=x−9y. Expansion of jL² gives positive coefficients at every positive power of x, namely 24ps, 168p+16s², 176s, 160 from degree four downwards. A second expansion gives

    (8s−3pj)L² = 72p(2s²−7p)x³ + 16s(8s²−21p)x²
                 + 16(16s²−30p)x + 128s.

All terms are positive because s²≥4p. Thus 0<j<8s/(3p)≤4. Reducing (x−j)L²=9x(p²x⁴−16px²−16sx−16) modulo x yields x | 16j. Moreover x>j and x≡j modulo 9. No divisor qualifies for j=1 or 2. For j=3 there are only x=12,48. The inequality 3<8(1/a+1/b)/3 forces a=1 and 2≤b≤7. The twelve substitutions in regular-multiples.mjs all fail. This rules out an additional positive integral secant partner for every a,b,x.

**The double.** The complete all-curve classification in ../integral-doubling/RESULTS.md already identifies this family and every pair of positive integral points related by doubling. The specialized calculation below explains its place among the first three multiples of the distinguished origin. Its abscissa is y=(px²−4)/(4c). If it is a positive integer, then 0<x−4y=(sx+4)/(px+s)<s/p≤3/2 since s²>4p. Thus x−4y=1, which requires a=1. Substitution gives x=b−3 and y=(b−4)/4. Conversely b=4t with t≥2 gives a positive integer double at t−1 on (1,4t,(4t−1)²) with regular input 4t−3. These are distinct. Translating the double by T_c gives L/(pcx²), at most (3+6/x+2/x²)/(3+2x), which is strictly below one when x≥2. At x=1, positivity of an integral value requires c≤11. Direct evaluation gives only y=x=1 on (1,4,9).

**The triple.** Adding P₀ to its double gives abscissa y=8x(px²+2sx+4)/(px²−4)² whenever px²≠4; in the omitted case 3P₀ is the identity. Since s/p≤3/2, one has

    y ≤ [8/(px)] [1+3/x+4/(px²)] / [1−4/(px²)]²

when px²>4. For p≥64 this is below one already at x=1, and for x≥10 it is below one already at p=2. Checking all positive a<b with ab<64 and x≤9 gives 15 positive integral abscissas in the JSON receipt. Fourteen are distinct from the regular mark. The same receipt checks the twelve substitutions for 3P₀+T_c and all small candidates for 2P₀+T_c.
