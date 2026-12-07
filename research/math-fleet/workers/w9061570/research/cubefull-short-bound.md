# A short exclusion of cube-full fixed points

This argument excludes every nontrivial fixed point whose prime exponents are all at least 3. It uses the same prefix ratio (C+1)/F as square-sharp-bound.md. Its complete original-function Lean verification remains pending.

For p>=2 and a>=r, with r in {3,4,5,6}, the decimal width obeys
D(a)<=10p^(a-r).
For a<10 this is immediate. For a>=10, use D(a)<=10a and a<=2^(a-r), whose strongest required starting case is 10<=2^(10-6).

The width/product contribution of an intermediate cube-full factor is at most
10D(p)/p^3.
This is at most 1 for every p>=5. At p=3 it is 100/27.

## Even integers

The initial factor is 2^a, a>=3. Its ratio satisfies
(2D(a)+a+1)/2^a <=3.
The a=3 case is equality, a=4 and a=5 are direct, and a>=6 gives at most 30/64.

If the only prime is 2, exponents 3 and 4 give unequal encodings directly, exponent 5 gives 25<32, and a>=6 has encoding less than 2^a.

Otherwise the largest prime q is odd. Evenness of the integer forces its terminal exponent to be even. It is at least 4. Exponent 4 would leave the encoding 2 modulo 4, contradicting divisibility of the integer by 4. Thus the terminal exponent is at least 6.

When q=3, the ratio is at most 3*100/3^6=100/243<1.
When q>=5, the entire prefix ratio is at most 3*(100/27)=100/9. The terminal ratio is at most 10D(q)/q^6<=100/q^5. Consequently the final ratio is at most
10000/(9*5^5)=16/45<1.

## Odd integers

If the first prime p is at least 5, its initial ratio is at most
10(p+1)/p^3 <=20/p^2 <=4/5<1.
Every later prime is at least 5 and contributes a ratio at most 1. This is impossible for a fixed point.

Hence the first prime is 3. If its exponent is at least 4, its initial ratio is at most
40/3^4=40/81<1.
Again all later factors have ratio at most 1. The initial factor must therefore be exactly 3^3, with ratio 34/27.

If 3 is the only prime, its encoding is 33 and its represented integer is 27.
Otherwise the largest prime q is at least 5.

For q>=13, the terminal exponent is at least 3 and gives the total bound
3400/(27*q^2) <=3400/(27*13^2)<1.
For q=7, the direct decimal width gives 3400/9261<1.
For q=11, the direct decimal width gives 34000/35937<1.
For q=5, the integer ends in 5. The terminal exponent therefore ends in 5 and is at least 5. The stronger terminal width bound gives
3400/(27*5^5)=136/3375<1.

Each case contradicts the ratio (C+1)/N>1 that equality C=N would require.

## Consequence for perfect powers

A square is covered by the separate sharp square argument. Every kth power with k>=3 is cube-full. Together these two arguments exclude every nontrivial perfect power as a fixed point, independently of any exhaustive large finite certificate.
