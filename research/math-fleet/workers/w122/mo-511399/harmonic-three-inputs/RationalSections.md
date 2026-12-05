# All rational-function sections of the n=4 Pell family

On the conic (12b+4)²−13z²=3 and the curve with coefficients (4,b,144b³+144b²+45b+4), consider a single rational-function section whose positive input x is integral at infinitely many positive integral pairs (b,z). Its input is identically one of

    2, 3, 6, 36b²+36b+11.

Thus any fifth positive input has to arise on individual fibers or after a further change of parameter. The statement applies to every rational-function section defined over the Pell conic. The independent point on the b=21 fiber illustrates the distinction. The following proof combines a general reduction for the constructed family and an exact specialization argument for n=4.

## Reduction at the two points at infinity

Use the notation of ChebyshevConstructions.md and write X=abcx, Y=abcy. The monic roots are −ab,−ac,−bc. Let P₀ have original x=0 and y=1, and write P_u,P_v,P_w for the three fixed positive marks with the displayed signs. On the b-line the minimal chart at infinity has X'=X/b⁴, Y'=Y/b⁶. The three roots have respective orders 3,1,0 and the special cubic is Y'²=X'²(X'+K²). Its smooth reduction has multiplicative parameter (Y'/X'+K)/(Y'/X'−K), up to inversion. For a fixed positive x this parameter is (√(1+ax)+1)/(√(1+ax)−1), or its inverse. The covering conic is unramified at b=infinity and gives two geometric points there.

At either point at infinity the end parameters are n/(n−2) and (n+2)/n, up to inversion. Their reduced numerators and denominators differ by one or two, so neither is a proper rational power: p^m−q^m≥3 for integers p>q≥1 and m≥2. They are unequal positive rationals greater than one. Their prime-valuation vectors are therefore primitive and not proportional. The middle parameter (√(n²−3)+1)/(√(n²−3)−1) has norm one and is greater than one, so no nonzero power belongs to Q. The three multiplicative reductions are independent. The nonsingular formula on the special cubic gives these values directly, regardless of which sign of the ordinate is chosen.

Doubling P₀ puts it in the formal group at infinity. Indeed its original doubled abscissa is ((a−b−c)²−4bc)/(4abc) and grows quadratically in b. In the X' chart it has a pole of order two. If a point P=mP₀+iP_u+jP_v+kP_w+T (T∈E[2]) has an original x with a pole at one infinity, then P reduces there to the identity, since abc/b⁴ tends to the nonzero constant aK². Twice P still reduces to the identity; the three independent multiplicative parameters give i=j=k=0. This also proves the four points have independent free directions, since P₀ has positive height below.

A rational function bounded at an infinity and taking integral values on an infinite sequence approaching that infinity must be constant. For a fixed positive rational constant x, its integral values force x to be an integer. A fourth fixed integral value alongside u,v,w is excluded by PolynomialConverse.md. Therefore any section giving a further input infinitely often must have a pole at an infinity where the sequence accumulates.

## Canonical height and the remaining multiples

For arbitrary n≥3 the differences of the three monic roots are a(c−b), b(c−a), c(b−a), up to sign. With T=n+Kb we have c−b=T(T−2)(T+2)/K and c−a=b(T²+nT+n²−3). The finite fibers consist of nine I₂ and one I₄ at b=0. The I₂ fibers occur at T=0,±2, the two simple roots of T²+nT+n²−3, the three simple zeros of c, and b=a. These loci are disjoint: simultaneous collisions would require b=c=a (excluded by c(a)>a), or a simultaneous zero inconsistent with a>0 and c(0)=a. The two quadratic roots are distinct since n²>4, and the cubic defining c=0 is unramified at n>2. The remaining fiber at infinity is I₂. The Euler number is 24, so χ=2. The conic base change ramifies only at T=±√3, where the curve is smooth. All stated singular fibers thus pull back unramified and keep their types.

The section P₀ meets a nonidentity component at each zero of c and at infinity, and meets the identity components of the other I₂ fibers. At b=0 both P₀ and its double specialize to the node in the minimal Weierstrass model: the doubled monic X is ((a−b−c)²−4bc)/4 and is zero at b=0,c=a. Thus its component in the I₄ group has odd index. Its height on the b-line is 4−3/4−3/2−1/2=5/4 by Shioda's formula; it has no intersection with the zero section. Pullback to the Pell conic doubles this to 5/2. Every section there has height in (1/4)Z since the correction terms for I₂ and I₄ have denominators dividing four. Consequently P₀ is primitive modulo torsion there: if P₀ represented k times a free-lattice point, k² would divide 10 and |k| must equal one. Height-pairing conventions and the I_m correction i(m−i)/m are in Schütt–Shioda, Elliptic Surfaces. https://arxiv.org/abs/0907.0298

For mP₀+T the original x is rational in b. If it is integral at infinitely many integral b, polynomial division over Q shows it is a polynomial: after clearing the fixed denominators of the polynomial quotient, the proper fraction tends to zero. A polynomial original x has monic X=abcx integral at all finite places. Thus it never meets the zero section there. Its intersection multiplicity at infinity is at most one: if it is in the formal group, its double is 2mP₀ and its formal parameter has valuation one, as does that of 2P₀. Multiplication by a nonzero integer preserves the formal valuation in residue characteristic zero. Shioda's formula gives m²(5/4)≤2χ+2=6 on the b-line, hence |m|≤2 when m≠0.

For m=0 all rational two-torsion roots are negative. For |m|=1 the possible original x are zero and the three cyclic values (a−b−c)/(bc), (b−a−c)/(ac), (c−a−b)/(ab); only the last is eventually positive, giving h. Plain doubling has a pole at every zero of c because b≠a there. At a root r_i, a torsion translate has abscissa r_i+(r_i−r_j)(r_i−r_k)/(x₂−r_i). The three identities x₂+1/a=(b+c−a)²/(4abc) and their permutations give genuine finite poles at nonzero roots of b+c−a, c+a−b, a+b−c respectively. The first is b times a quadratic with nonzero constant, the second is cubic with nonzero constant and the third is −abh. At such nonzero roots the relevant coefficient does not coincide with either other one. Nor is c zero: this would require b=a or b=−a, with c(a)>a and c(−a)<0 from T=n(5−n²). Thus |m|=2 gives no positive integral mark on infinitely many fibers.

## Exact generic rank for n=a=4

Parametrize the Pell conic by t=(z−1)/(12b). Set N=13t−4, M=6(1−13t²), F=144N³+144N²M+45NM²+4M³. Then b=N/M, c=F/M³. Scaling the monic X by M⁴ gives polynomial roots −4NM³, −4FM, −NF. The integer contents of their pairwise differences have prime support in {2,3,13}. The primitive irreducible factors, including repeated branch factors just once, have the following evaluations at t=3/2. The last column is an odd-valuation prime private to that factor.

| factor | value | private prime |
| --- | --- | --- |
| 13t²−1 | 113/4 | 113 |
| 13t²−13t+3 | 51/4 | 17 |
| 26t²−13t+2 | 41 | 41 |
| 39t²−13t+1 | 277/4 | 277 |
| 312t²+13t−28 | 1387/2 | 73 |
| 52728t⁶−98865t⁵+70980t⁴−26026t³+5304t²−585t+28 | 4237817/32 | 3329 |
| 13t−4 | 31/2 | 31 |
| 585t⁴−312t³+58t²−8t+1 | 32449/16 | 877 |

Every nonconstant squarefree divisor of any product of root differences thus specializes to a nonsquare, even after multiplication by an allowable squarefree integer content. This is the full-two-torsion injective-specialization criterion of Gusić and Tadić. Indeed a section specializing to O has trivial specialized Kummer square classes. Their nonconstant factors must divide the root differences, and the private primes force all these factors absent. The remaining constant classes are squares by evaluation. Therefore the section is a double over Q(t). Its half specializes to rational 2-torsion, which lifts from the three root points, so one can subtract a torsion point and repeat inside the specialization kernel. Finite generation (the curve is nonisotrivial) and injectivity on torsion in characteristic zero force the section to be O. https://web.math.pmf.unizg.hr/glasnik/vol_47/no2_03.html

After a rational translation and square scaling the specialized monic roots are 0, −405385357, −6283237536. Exhaustive local two-descent, grouping complete rational residue disks at all primes in the root-difference support, gives 2-Selmer dimension six, hence rank≤4. See specialization-descent.json and the script; GP/PARI independently reports rank interval [4,4]. The groups at good primes 5 and 7 have orders 8 and 12, so rational torsion is precisely the four rational 2-torsion points. The four known generic directions then prove generic rank exactly four and specialize torsion injectively.

Now any rational-function point Q has some nonzero multiple in the subgroup generated by the four known directions and E[2]. If its integrally specialized x is nonconstant, it has a pole at an infinity along an infinite subsequence, and so does every nonzero multiple: formal multiplication preserves nonzero valuation. The reduction argument forces this multiple into the span of P₀ modulo torsion. Primitivity of P₀ and the description of torsion imply Q=mP₀+T itself. The preceding height argument on the b-line yields exactly the one possible moving positive section h. Existence of all four sections and their integer values under the Pell condition are established separately in ChebyshevMarks.lean.