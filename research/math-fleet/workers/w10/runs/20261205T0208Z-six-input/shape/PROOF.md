# No integral specialization for the shape (−4,12,23)

There is no integer n for which both 166635n+42876 and 10051n+2585 are squares. In particular the three-square system for D′=19596+76176n has no solution at any height. This resolves one shape in the construction for MathOverflow 511399.

Write the first square as (3a)² and the second as b², choosing a,b nonnegative. Divisibility by 3 follows from divisibility of the first square by 9. Eliminating n gives

    a²=18515n+4764,     b²=10051n+2585,
    19a²−35b²=41,       b²≡9 (mod 23).

Put m=13719 and h=532. The identity m²−665h²=1 shows that T(a,b)=(ma+35hb,19ha+mb) and its integral inverse preserve 19a²−35b². For b≥90 apply its inverse, giving u=ma−35hb and v=mb−19ha. Then u>0 since

    19[(ma)²−(35hb)²]=35b²+41m²>0.

We have |v|<b. Indeed (19ha)²=(m²−1)b²+779h², strictly between (m−1)²b² and (m+1)²b². For the upper inequality use 779h²=220475696<222264000=(2m+2)·90². Thus (u,|v|) is a new solution with smaller second coordinate. This descent reaches b≤89 in finitely many steps.

Reduction modulo 19 forces b²≡1. The possible nonnegative b≤89 are in the table. The third column is the integer square root of the second.

| b | (35b²+41)/19 | floor square root |
|---:|---:|---:|
|1|4|2|
|18|599|24|
|20|739|27|
|37|2524|50|
|39|2804|52|
|56|5779|76|
|58|6199|78|
|75|10364|101|
|77|10924|104|

The only terminal point is (2,1). Modulo 23, T cycles (2,1)→(12,10)→(9,12)→(2,1). Independent changes of signs of the coordinates preserve the set of these three residue pairs and their sign variants as a whole. To see that T also preserves the sign-expanded set, let R(a,b)=(a,−b). Then RT=T⁻¹R, while joint negation commutes with T. Consequently each solution of 19a²−35b²=41 has its pair of square residues in {(4,1),(6,8),(12,6)}. The required residue b²≡9 contradicts all three.

The earlier finite generalized Pell computation covered D′≤10⁶⁰. The descent above has no height cutoff. The third equation y₃²=1152n+297 is unnecessary for the contradiction.
