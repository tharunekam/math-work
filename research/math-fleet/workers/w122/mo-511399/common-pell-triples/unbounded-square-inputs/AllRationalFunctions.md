# All recurring rational functions in the integer parameter

For every prescribed square L in the fixed-(1,2) Pell construction, the complete list of functions X(h)∈Q(h) which give positive integral inputs at infinitely many accepted indices is

    L,   h,   H=m(h+1)−1,   (c−3)/2.

The result covers all degrees, all rational denominators and all prescribed L simultaneously. It concerns rational functions of the integer parameter h. The full conic field Q(v,w) also contains square roots of 1+2h and 1+2H. Individual coefficients can have isolated inputs. [Construction, all four identities and the classification through degree two](SquareInputs.md)

## Degree bound 28

Fix one of the permissible (z,s), so L=s², k=2+2z/s, m=k/(k−4), c=k²h²+(k²+2k)h+2k+1. Write V=1+2h and W=1+2H. An X∈Q(h) integral along an unbounded sequence of integer h is a polynomial. On division with remainder, the proper fraction tends to zero, while its values belong to (1/N)Z for a single denominator N of the polynomial part. The remainder therefore vanishes identically.

Suppose X is nonconstant of degree d. As proved by the conic integral-point argument, F=(1+X)(1+2X)(1+cX) has all its finite odd-order zeros among the two zeros of V and W. In fact F is a polynomial square times one of 1,V,W,VW. Its squarefree factorization gives this up to a rational scalar, and the scalar must be a rational square upon evaluation at any of the infinitely many nonzero square values, since V and W specialize to squares. [Conic argument](SquareInputs.md)

Put f=4X+3, so f²−1=8(1+X)(1+2X)=D t² with D monic and squarefree. The polynomials 1+X and 1+2X have no common zero. An odd zero of the first outside the two conic branches forces c=1, and an odd zero of the second forces c=2. Hence D divides (c−1)(c−2)VW and deg D≤6. Its degree is even and positive: if D were constant then (f−t)(f+t)=1 would force f constant. Since f²−1 has square leading coefficient, t is rational and its sign can be chosen to match the leading coefficient of f.

Differentiation shows t divides f′, since 2ff′=D′t²+2Dtt′ and gcd(f,t)=1. Put S=f′/t, so deg S=deg D/2−1 and D(f′)²=S²(f²−1). Write G=1+cX=(cf−3c+4)/4. At every zero of G the polynomial c is nonzero. At a zero of multiplicity e, f−(3−4/c) vanishes to order e and f′−4c′/c² to order at least e−1. Substituting these two congruences into the differential identity gives divisibility of

    J=2D(c′)²−S²c²(c−1)(c−2)

by gcd(G,G′). Indeed (3−4/c)²−1=8(c−1)(c−2)/c². The second term of J has degree deg D+6 and the first has degree deg D+2, so J is nonzero and deg J≤12. Each odd-order zero of G also lies among the roots of (c−1)(c−2)VW, since it must meet one of the first two factors or be a conic branch. Its squarefree part therefore has degree at most six. From deg G=d+2, the number of distinct zeros is at most (d+2+6)/2. It follows that (d−4)/2≤deg gcd(G,G′)≤12, hence d≤28.

## Good reduction at 17 preserves this degree

Consecutive allowed Pell parameters (z,s) in (3+2√2)^(2j+1) transform by (z,s)↦(17z+24s,12z+17s). Modulo 17 the complete orbit is (3,2),(14,2),(14,15),(3,15). In particular the parameter k=2+2z/s reduces to 5 or 16. All four rational roots −1,−2/k,−1/2,−1/2−2/k are distinct and disjoint from the two simple roots of c−2 in both reductions. The replay checks this by a polynomial gcd. In characteristic zero c−2 is irreducible because 3s²+1≡13 mod 16, so D is the product of a subset of these four monic linear factors and the monic quadratic c−2. There are exactly 15 nonempty choices of even degree and each reduces to a nonconstant squarefree polynomial. All these monic coefficients are integral at 17.

Every coefficient of f and t is integral at 17. Otherwise multiply both by the same power of 17 to obtain integral polynomials, at least one with nonzero reduction. Reducing the scaled norm equation gives f̄²=D̄t̄², impossible for nonconstant squarefree D̄. Next expand the monic square root of D at infinity. All its Laurent coefficients are 17-integral because 2 is a unit. The leading coefficients of f and t agree, so

    (f−t√D)(f+t√D)=1,     deg∞(f−t√D)=−d.

After reduction the first factor still vanishes to order at least d and their product remains one. The second factor consequently has pole order at least d. Its degree cannot exceed d; if deg f dropped, the reduced norm equation would force the degree of t to drop as well, contradicting this pole order. Thus deg f̄=deg f=d. Since 4 is a unit, the positive degree of X is preserved. Reduction of F being a square times a sheet likewise preserves that property: the sheet coefficients are integral units in leading degree, and a polynomial square with integral coefficients has integral square root by the coefficient valuation of a product.

## The finite calculation

Over F₁₇[h] every norm-one solution with this D occurs among continued fractions of √D. To see this, write n=deg t, choose the convergent U/B with deg B≤n below the first denominator B′ of degree greater than n, and use deg(B√D−U)=−deg B′. The polynomial fB−tU has negative degree from the identity

    fB−tU=B(f−t√D)+t(B√D−U).

It vanishes, so coprimality gives f,t as common scalar multiples of the convergent pair. The standard degree formula follows at once from the determinant ±1 of consecutive convergents and the next complete quotient, of positive degree. The recurrence used by the replay starts at P=0,Q=1, a=floor(√D). It sets P′=aQ−P, Q′=(D−P′²)/Q, a′=floor((floor(√D)+P′)/Q′), where floor means polynomial part. Numerator degrees increase, so the first degree exceeding 28 is an exact stopping rule. For a constant square norm both possible normalizations are tested. Finally exact polynomial division and square testing cover each of the four sheets.

| k mod 17 | Convergents | Signed candidates | All surviving nonconstant X mod 17 |
|---:|---:|---:|---|
| 5 | 316 | 582 | h, 5h+4, 4h²+9h+4 |
| 16 | 316 | 582 | h, 7h+6, 9h²+8h+15 |

The reductions admit no candidate of degree greater than two. The characteristic-zero classification through degree two and the four explicit constructions now prove the theorem. Run `node verify-all-rational-functions.mjs` or `python verify-all-rational-functions.py` (SymPy) in this directory. The first uses direct coefficient-array arithmetic; the second uses symbolic polynomial rings and checks the same two lists independently.
