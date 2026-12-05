# Applying the directed candidate to Sadowski's five positive marks

For the published positive Pell family a=1, b=12t+7, c=12t²+19t+8, s²=33t²+46t+17, take integer t≥1 for which s is integral and the five published positive abscissas are integral and distinct. Write them as t, 4t+1, (21t+13±3s)/2, and H=(16t²+20t+5)(144t³+276t²+157t+24). This particular family and its known five marks are due to Sadowski.

Given one such mark x, put q=2(cx+1)/(bx+1)−1. For every m≥1 define the candidate X_m=[(b−1)T_m(q)²−b]/b, with T_m the ordinary Chebyshev polynomial. The m=1 directing formula was studied in the sibling chebyshev packet. Higher m keep the square classes of the first two factors of F(X_m), because T_m(q)²−1=(q²−1)U_{m−1}(q)². They still require the last square and a positive integer abscissa. The same formula with either smaller coefficient as the distinguished c is always negative in the ordinary directed m=1 case; in fact |q|<1 then implies |T_m(q)|≤1 for every m.

In the present family c=1+b(t+1). Since bx+1≡1 modulo b, the rational q can always be reduced modulo b and q≡2x+1. Thus an integral X_m requires b | T_m(2x+1)². For m=1 the residues at t=−7/12 of 2t+1, 8t+3, and 2H+1 are −1/6,−5/3,13/2, respectively. For the two conjugate marks take the product of the residues (21t+14)²−9s², which has residue −19/2. These denominators use only 2 and 3 and are invertible modulo b, so b must divide respectively 1,25,169 or 361. The only divisor with b=12t+7≥19 is 19 in the last case, but there t=1 and s²=96. This excludes all five anchors for m=1.

**For four of the five anchors, all m≥1 are excluded.** Let D be the reduced denominator of 2q. Since 2T_m(q) is a monic integer polynomial of degree m in 2q (use the Chebyshev recurrence with initial terms 2,z), its reduced denominator is exactly D^m. Integrality of X_m gives D^(2m) | 4(b−1). On the other hand

    D=(bx+1)/gcd(bx+1,4(x−t)).

Every published x other than t exceeds t: for the smaller conjugate this follows from (19t+13)²−9s²=16(4t²+5t+1)>0. Hence D>b/4. For t≥5 we have b≥67 and b²>64(b−1), already contradicting D²≤4(b−1). Of t=1,2,3,4 only t=4 has integral s; for its four larger anchors D is 18,72,441,1212201. Their squares all exceed 216.

The remaining x=t has q=2t+1 and is unconstrained by this denominator argument. For each fixed m, however, b must divide numerator(T_m(−1/6))². Hence we can exhaust all t for each chosen exponent with exact integer divisors, without a cutoff in t or the Pell orbit. The script checked m=1,...,24. The 88 congruence-compatible b occurrences across these 24 lists yielded no positive parameter with integral s. Thus no sixth arises for any of these powers, or from any power on the four other marks. Exponents beyond 24 at x=t are open here. The argument concerns the displayed Chebyshev inputs only.
