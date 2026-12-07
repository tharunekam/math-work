# The primitive tangent-mark tree and its rank-one first family

All primitive positive triples whose point (0,1) doubles to an integral positive input t lie in a single explicit Vieta tree for each t. Its root has repeated coefficients (1,1,4(t+1)). The first strict triple is (1,u+1,u²) with u=4t+3. Its geometric generic rank is exactly one. Across this family the only recurring positive rational polynomials of degree at most three of u are (u−3)/4 and u−2, and they also give all positive polynomial inputs with a generic rational ordinate.

## All primitive tangent marks

With coefficients a,b,c put S=a+b+c. The tangent at (0,1) is y=1+Sx/2. The third intersection has input t when

    a²+b²+c²−2ab−2bc−2ca=4abct.

The right target product then equals (1+St/2)². The other root of this quadratic equation in c is c′=4tab+2a+2b−c=(a−b)²/c. For ordered a<b≤c this is a positive integer strictly less than b. The replacement preserves the common gcd and is an involution. At a=b one has c=4a(1+at), so primitive descent stops at a=1. Conversely all mutations preserve the tangent mark t. The sorted tree grows by mutating either of the smaller entries, identifying the two choices at the repeated root. Holding a=1 gives b₀=1, b₁=4(t+1), bₙ₊₁=(4t+2)bₙ+2−bₙ₋₁. In particular b₂=(4t+3)².

For every t between 1 and 120 and every tree triple with 1<a<b<c≤10⁴⁵, there are 6837 rows. An exact sieve through positive input 175000 recovered only the tangent input in every row. Another construction used all 5224 marked coefficient pairs from b₁ through b₉ for t≤250 with indices of opposite parity or 1+t square. A sieve through 500000 and the regular input (c−b−1)/b when integral found 4224 rows with one input, 998 with two and two with three. The two three-input rows are (1,36,1225) at 4,8,33 and (1,148,21609) at 13,36,145. These are bounded search results.

## The full rational group on the first strict family

Put b=u+1,c=u². In split Weierstrass coordinates X=bc(1+x),Y=bcy, the roots are 0, p=u³ and q=(u+1)²(u−1). Their other difference is q−p=u²−u−1. At 0,−1,1 and the two zeros of u²−u−1 the fiber types are I₆,I₄,I₂,I₂,I₂. At infinity use the integral coordinates X/u⁴,Y/u⁶. The finite differences have total discriminant order 16, while the infinity roots have valuations 1,1,2 for their pairwise differences. The minimal infinity fiber is I₂*: the discriminant has order eight and c₄ has order two. The equation is minimal there since the transformed middle coefficient has valuation one. The surface is elliptic K3 with Euler characteristic two for its structure sheaf. Its trivial lattice has rank 2+5+3+1+1+1+6=19. Since its Picard number is at most 20, the geometric generic rank is at most one.

Let P be the section (bc,bc). The Weierstrass coordinate of 2P is u²(u+1)²/4, giving the target input (u−3)/4. The section 2P has no intersection with O, including at infinity where its minimal abscissa specializes to 1/4. Its contributions at the I₆ and I₄ fibers are 4/3 and 1, from distance valuations two at both colliding branches. There is no correction at the I₂ fibers. At c−b=0, equivalently q−p=0, the identity X(2P)−p=u²(u−1)²/4 verifies this last assertion. The reduction of 2P at infinity lies in the smooth identity component of the cuspidal cubic. Thus its Shioda height is 4−4/3−1=5/3 and that of P is 5/12. In particular the geometric rank is one. Every section height lies in (1/12)Z from the displayed component types. If P were divisible by n modulo torsion then n² would divide 5, proving primitivity.

The good fiber u=7 has roots 0,343,384. Its good reductions at 5 and 13 have group orders 8 and 12, giving rational torsion exactly the four branch points including infinity. Torsion injects in this good specialization over the characteristic-zero residue field, so P and these branches give the full rational group over Q(u).

The infinity identity component is additive in characteristic zero. The image of 2P there is a nonzero point, because its reduction has abscissa 1/4. Hence no nP plus a torsion branch with n≠0 can meet O at infinity: doubling would falsely send n(2P) to zero. If its target x is polynomial, the integral abscissa X=bc(1+x) also prevents meeting O at finite places. Shioda's height formula then bounds its height above by four, so 5n²/12≤4 and |n|≤3. Direct addition with the four branches gives the following complete polynomial abscissas.

| Absolute coefficient of P | Polynomial inputs |
|---:|---|
| 0 | −1 |
| 1 | 0, u−2 |
| 2 | (u−3)/4 |
| 3 | none |

## Arithmetic affine inputs

The same two positive affine inputs are exhaustive even when the ordinate is assumed rational only at infinitely many integral u. A positive constant x gives a squarefree cubic in u and hence only finitely many integral pairs by Siegel. A nonconstant affine input positive infinitely often has x=αu+β with α>0. Its target polynomial (1+x)A B has degree six, where A=1+(u+1)x and B=1+u²x. Its squarefree part must have degree at most two, since four or more odd-order zeros give positive genus.

If A and B share a root then u²=u+1 there and x must equal −1/u²=u−2. Its two irrational conjugate roots force the identity x=u−2. Otherwise two pair cancellations are needed among the six roots. The linear factor 1+x can meet A only at u=0, or B only at u=1 or −1, and cannot meet both. The quadratic A has a double root only if (α−β)²=4α. The cubic B can have a double root only if α=2d³, β=−3d² for rational d>0, in which case B=(du−1)²(2du+1).

If A and B both have a double root, d(2d+3)²=8, whose only positive root is 1/2. If A has a double root and 1+x meets B, then β=−1−α or β=α−1. Only the latter solves the quadratic condition, at α=1/4. If B has a double root and 1+x meets A, then β=−1 would require d²=1/3. Finally if 1+x meets the simple root of B, the argument is u=±1; the simple root −1/(2d) forces d=1/2. Meeting a double root of the same factor removes just one pair of odd multiplicities, insufficient by itself. In every admissible case the second function is x=(u−3)/4. Both displayed affine functions do attain positive integral squares for infinitely many u≡3 mod 4.

## No quadratic third input, and an absolute degree bound

In fact a quadratic X with positive leading coefficient cannot recur either. Write A=1+X, B=1+(u+1)X and C=1+u²X. Their product has degree nine and hence must have precisely one odd-order zero if it takes square values infinitely often. If B and C meet then X=α(u²−u−1)+u−2 with α>0. Removing their shared squared factor leaves

    [αu²+(1−α)u−(α+1)] [1+α(u+1)] [αu²+u−1].

The linear factor vanishes below −1, cannot meet the first factor (a common A,B zero requires u=0), and the last factor evaluates to α there. It is therefore the unique odd-order factor. The final quadratic has two simple roots because its discriminant is 1+4α>0, so the first quadratic would have to be proportional to it. They have the same leading coefficient but differ by −α(u+1), a contradiction.

If B and C are coprime, all odd-order zeros of B lie at zero (where A could also vanish) or at the unique odd-order zero of the target. The cubic B therefore has just one odd-order zero and can be written (1+λ(u+1))²(1+μ(u+1)), using B(−1)=1. Here λ,μ are rational, λ≠0 and μ>0 by the leading coefficient. The last root lies below −1, is unshared, and consumes the unique odd zero. Hence AC is a square up to a scalar. If A has two simple roots they must both belong to {−1,1}, where c=u² can equal one. Then A=α(u²−1) and C=(u²−1)(αu²−1), which fails the square condition. If A has a double root then C must be a square. Its constant and linear coefficients force C=(1+du²)². Thus X=2d+d²u² and A is a square only when d=−1/2. But B=u(u²+u−4)/4 then has three distinct roots. This excludes every positive quadratic.

For arbitrary rational X(u) integral at infinitely many unbounded integral u, division with remainder first makes X polynomial. Let d=deg X>0. Write Δ for the squarefree part of the target polynomial; Siegel bounds deg Δ≤2. Set

    f=[2(u+1)X+u+2]/u,     f²−1=4(u+1)AB/u²=D t²

with monic squarefree D. Every odd zero of AB outside Δ must be canceled by C, forcing u=±1 or u²−u−1=0. Hence D is supported on (u²−1)(u²−u−1)Δ, and has even degree 2e≤6. The leading coefficient of f²−1 is a square. Its possible simple pole for f at zero does not affect the square class. Both f and t have no poles elsewhere in the affine line, and S=uf′/t is polynomial of degree e by differentiating the norm identity. Regularity at zero follows from the extra factor u whether f has a simple pole there or is regular.

At a zero of C of order a, f agrees to order at least a with R=(u³+2u²−2u−2)/u³ by u³(f−R)=2(u+1)C. Such a zero is nonzero. The identity D(uf′)²=S²(f²−1) gives divisibility of

    J=D(−2u²+4u+6)²−4S²(u²−u−1)(u+1)²(u−1)

by gcd(C,C′). Its second term has degree 2e+5, strictly above 2e+4 for the first, so deg J≤11. The odd-order zeros of C lie among the four roots of (u²−1)(u²−u−1) and the at most two zeros of Δ. Thus deg gcd(C,C′)≥(d−4)/2. At this stage the remaining arithmetic candidates satisfy 3≤d≤26.

## Cubic arithmetic inputs

There are no recurring positive cubics either. For X cubic with positive leading coefficient the target degree is 12. A squarefree part of degree at most two requires at least five pairs of zeros counted with multiplicity. A repeated root in a factor contributes intrinsic pairs. A common root can additionally pair the two remaining odd multiplicities.

If B,C meet, write X=(au+b)(u²−u−1)+u−2 with a>0. Divide out the common square. The three remaining factors are 1+X, (u+1)(au+b)+1 and u²(au+b)+u−1, of degrees 3,2,3. Multiplying the third by u+1 and subtracting u² times the second gives −1, so they are coprime. Three pairs are required, and each factor can contribute at most one intrinsic pair. Possible shared roots are u=0,1,−1, imposing respectively b=−1, b=−a, b=a+2. At least three of these endpoint conditions and the three discriminant vanishings must hold. Exact Gröbner elimination of all twenty triples leaves only (a,b)=(1,−1) with a>0. Its squarefree part has degree four.

Suppose B and C do not meet. The only possible shared roots are u=−1,0,1 at which 1+X vanishes.

* If B is a square, use B=(1+at+bt²)² with t=u+1, b≠0 and X=(B−1)/t. When C contributes at most one intrinsic pair, three further pairings require three of disc(1+X)=0, disc(C)=0, X(−1)=−1, X(1)=−1.
* If C contributes two intrinsic pairs, C=(1−2au)(1+au+bu²)² by its constant and linear coefficients, with b≠0, a<0 and X=(C−1)/u². When B is not a square, three further pairings require three of disc(1+X)=0, disc(B)=0, X(0)=−1, 2a=−1. The unpaired linear factor of C can meet 1+X only at u=−1. If B is also a square, its cubic and quartic coefficients in t=u+1 must match the unique (1+lt+jt²)² having its first two coefficients. The remaining factor (1+X)(1−2au) requires disc(1+X)=0 or 2a=−1.
* Otherwise each of 1+X,B,C contributes at most one intrinsic pair. At least two of −1,0,1 must be zeros of 1+X. For each choice i,j set X=(u−i)(u−j)(au+b)−1. Three of the remaining endpoint condition and the three discriminant vanishings are necessary.

Each of these cases now has two rational unknowns subject to three polynomial vanishings. The verifier takes the gcd in a of the pairwise resultants eliminating b, enumerates every rational root of that nonzero gcd, and enumerates every rational root of the corresponding nonzero specialized gcd in b. No positive-leading cubic remains. The replay asserts that no elimination leaves an unconstrained parameter. All further arithmetic candidates have degrees from four to 26.

Run `python verify-cubic-inputs.py` for the rational elimination and `python verify-first-surface.py` for the section arithmetic and point counts. Run `python verify-tree-search.py` for the two bounded numerical scans.
