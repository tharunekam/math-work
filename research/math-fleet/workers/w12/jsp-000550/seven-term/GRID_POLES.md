# C37: a sharp grid-pole approximation obstruction at length seven

This is a scoped theorem about rational functions, not a solution to JSP-000550. It replaces the monomial restriction of C36 by arbitrary rational functions with simple poles supported on the zero grid, and gives a bounded-degree reduction for higher pole orders.

## Setup and theorem

Let (F(X)=X(X^2-1)(X^2-4)(X^2-9)). For any of the 22 ratios (r) in LOCAL_FEASIBILITY.md, let (S_r) be the smooth projective septic (F(y)=rF(x)), with rational affine grid (G={(i,j):-3\le i,j\le3}). Smoothness of these specializations, the genus 15 and the genus-six simultaneous-sign quotient were established in the earlier packet. Put `alpha=r^(1/7)` (positive real root). All seven infinity points are conjugate: choose a prime whose valuation of r is not divisible by 7 (possible for every listed ratio); if alpha has degree d, the norm equation `Norm(alpha)^7=r^d` forces 7|d. Infinity is unramified for the parameter t=1/x, since the leading equation is z^7=r for z=y/x and its z derivative is nonzero. Simultaneous sign fixes all seven infinity points and sends t to -t.

For any fixed nonconstant rational function f defined over Q on S_r, whose poles are supported on G, write D for the total degree of its pole divisor and h for the order at the real infinity of f-f(I_alpha). The *grid-pole approximation exponent* is E=7h/D. This measures the ratio of logarithmic error decay to logarithmic reduced denominator growth along hypothetical large original LCM collisions, not an assertion that an unbounded sequence of such collisions exists.

**Theorem.**
1. Every such f with rational infinity value has E<=1. Every f with E>2 is simultaneous-sign invariant.
2. If all poles are simple, E<=14/5, with equality exactly for nonconstant rational affine transformations of `(y^2-4)/(x^2-4)` or its reciprocal. This holds for all 22 specializations, not only a generic pencil or monomials.
3. Any grid-supported rational function strictly improving 14/5 must have a repeated pole, be sign invariant, have D<=34 and h<=14.

These statements constrain a possible effective irrationality argument. They eliminate no new coefficient equation at all heights.

## 1. Exact denominator exponent from the original LCM condition

Write x=n+4 and y=m+4. Let W_ij be the product of maximal prime powers p^e>7 of the common LCM whose unique owners in the two blocks are x-i and y-j, respectively. Uniqueness follows because distinct terms of each block differ by at most 6. These are the C35 coprime transport packets with the indices relabelled. C35 and C36 give, for fixed r,k=7 and sufficiently large hypothetical disjoint collisions, T=log m,
`log W_ij = T/7 + O(sqrt(T))`.
Also x,y are comparable to m for fixed r.

Write d_ij for the signed pole order of f at (i,j), so a zero has negative d_ij. Choose l at least the largest pole order. Then F(x)^l f is regular on the entire affine curve because F(x) has simple zeros precisely at G. Here x-i is a uniformizer at (i,j), since F'(j) is nonzero. A regular function on the affine curve belongs to its coordinate ring. Reduce its polynomial representative P by the monic y-degree-seven curve relation, obtaining y-degree <=6. If the total degree were greater than 7l, its top homogeneous part evaluated at (1,alpha) would be nonzero by degree-seven irreducibility and would give a pole at infinity of that total degree, contradicting the pole bound 7l. Thus f=P/F(x)^l with total degree P<=7l. A fixed rational denominator in P can be cleared without changing the estimates below.

For each grid point, the function (x-i)^d_ij f is regular and nonzero there, and can be written as a quotient of two affine polynomial functions nonzero there. Outside a fixed finite set of primes (including denominators of these expressions and primes dividing their values or F'(i)F'(j)), its evaluation at any integer point reducing to that grid point is a unit. Hence for an owner pair with e>0, the denominator valuation is exactly max(d_ij,0)e. Away from F(x)=0 modulo such a prime there is no denominator contribution, by the representation P/F(x)^l. For each of the finitely many exceptional primes, when e is sufficiently large, both coordinates tend p-adically to their owner grid point, so the valuation of the same regular nonzero local quotient is bounded (indeed eventually its value at the grid point). When e is bounded, v_p(F(x)) is bounded and so is the denominator valuation by P/F(x)^l. The cases p^e<=7 are likewise bounded. Taking the sum over the finitely many exceptional primes therefore gives a uniform O_{r,f}(1) error, independently of the collision height.

Consequently, if q is the positive reduced denominator of f(x,y),
`log q = sum_ij max(d_ij,0) log W_ij + O_{r,f}(1)
        = (D/7) T + O_{r,f}(sqrt(T))`.
All poles are rational, so D is exactly the sum in this formula. The real expansion at infinity gives
`log |f(x,y)-f(I_alpha)| = -h T + O_{r,f}(1)`.
The nonzero leading coefficient ensures this estimate at all sufficiently large points on the specified branch. Both estimates are effective for a fixed rational function from its local data and C35. Their limiting ratio, if such points have unbounded height, is E. No irrationality lower bound of the requisite strength is supplied here.

If the infinity value is rational, the function f-f(I_alpha) has a zero of order h at each of the seven conjugate infinities, so 7h<=D. For any f, its difference from its simultaneous-sign translate has zero order at least h at all seven infinities (each infinity is fixed by the involution). Its poles have total degree at most 2D. If 7h>2D the difference must be identically zero. This proves both claims of part 1.

## 2. Reduction of the strict-improvement search to bounded-degree maps

When f is sign invariant it descends to the genus-six quotient C_r. Its degree as a map from C_r to P^1 is s=D/2, since the quotient has degree two. Its contact order on C_r at each of the seven distinct images of infinity is e=h/2 (the involution is t -> -t). By Riemann-Hurwitz in characteristic zero the total ramification degree is 10+2s; the seven specified points already contribute 7(e-1). Thus 7e<=17+2s.

For a strict improvement over 14/5, E=7e/s>14/5, so s<5e/2. Together these inequalities force e<=8. At e=8 one would need s>=20 and s<20, impossible. Therefore e<=7 and s<=17, yielding h<=14 and D<=34. This is a bound on the degree and contact of an auxiliary function, not a bound on the height of original collisions. It applies even when the grid poles have arbitrary multiplicity.

## 3. Exhaustion of all simple-grid-pole functions

Only E>=14/5 needs consideration; such an f is invariant by part 1. If the poles are simple, the preceding coordinate-ring argument with l=1 gives f=P/F(x), degree P<=7, y-degree<=6. Invariance makes P odd under simultaneous sign, by uniqueness of the y-reduced representative. Subtract a rational constant from f to eliminate the x^7 coefficient. The resulting P has the 18 monomials in grid-poles-check.js, and is nonzero. Neither subtraction of a constant nor nonzero rational scaling affects poles or contact. On the grid F(x) has simple zeros, so the pole divisor consists precisely of points where P(i,j) is nonzero. The origin is not a pole by oddness. The other 48 points are 24 sign pairs, and if the evaluation support on representatives has size s then D=2s.

Write w=t^2, z=y/x. At infinity the formal identity is
`z^7-14*w*z^5+49*w^2*z^3-36*w^3*z=r*(1-14*w+49*w^2-36*w^3)`.
Its unique expansion begins
`z=alpha + (-2*alpha+2/alpha)w
 +(-5*alpha+4/alpha+1/alpha^3)w^2
 +(-176*alpha/7+18/alpha+6/alpha^3+8/(7*alpha^5))w^3+O(w^4)`.
Each monomial contributes `w^((7-i-j)/2)*z^j/(1-14*w+49*w^2-36*w^3)` to f. Thus contact >=h (even h) gives a homogeneous rational linear system on the 18 coefficients: the seven basis coefficients in Q[alpha] of each positive w-power less than h/2 must vanish. The evaluation matrix on the 24 grid representatives is another rational linear system.

For each ratio, reduce both systems modulo 1009 or independently 1013. All denominators of the expansion are units since r has no such prime in numerator or denominator. Work in the free seven-dimensional algebra F_p[A]/(A^7-r); irreducibility modulo p is not required, because these are coefficient identities before reduction. If a rational nonzero solution exists with a given support, scale the 18 coefficients to a primitive integer vector, then reduce. The vector remains nonzero, and zero evaluations outside the support stay zero. Modular rank lower bounds are therefore certificates over Q, not heuristic evidence or a height scan.

The contact kernel dimensions modulo each of the two primes are 18,11,4,0 for h=2,4,6,8 respectively, in every specialization. In particular no nonconstant normalized P has contact >=8. The evaluation map on each of the nonzero kernels is injective. Write E_mat for its 24 by d matrix and H for a basis of the left nullspace transposed into rows; its kernel is precisely the evaluation code. A vector supported on S lies in this kernel exactly when the columns indexed by S have a nonzero linear dependency. For h=2 the complete size-two column enumeration excludes all supports <=2. For h=4 the complete size-five column enumeration finds exactly two dependent supports, each with nullspace dimension one. They are the representative points of
- x=+/-2, y not +/-2;
- y=+/-2, x not +/-2.
No support of size <=4 can occur, since it would produce at least 20 dependent size-five supersets. For h=6, enumerate every independent triple of evaluation rows, find its one-dimensional nullspace, and count the nonzero evaluations. This computes the minimum nonzero code weight: the zero rows of any nonzero codeword span dimension <=3, and can be extended to three independent rows using full evaluation rank; the corresponding nullvector has at least as many zero rows. At both primes the minima are 19 for ratios 3/2,2,3,5, and 20 for the other 18 ratios.

For h=2, E>=14/5 would require s<=2. For h=6 it would require s<=7. Both are impossible. The only possibility is h=4,s=5, giving E=14/5. Its two supports are realized by R=(y^2-4)/(x^2-4) and R^(-1): each has exactly ten simple grid poles, no others, is invariant, and has order four at infinity by the displayed expansion (the first w coefficient cancels and the second is nonzero for r>1). The two supports have one-dimensional normalized contact kernels even modulo p, so their rational kernel dimensions are at most one. Since these two explicit functions realize them, each rational function attaining equality differs from one of them only by a nonzero rational scale and an added rational constant. This proves part 2 and, combined with section 2, completes part 3.

## 4. Exact replay and limitations

Run `node grid-poles-check.js > result.json` and compare against grid-poles-check.json. The independent Python replay uses a formal implicit-series recurrence rather than the JS closed coefficients and cross-multiplied rank routines. Its original source and complete raw outputs are preserved in the C37 archive. These are two internally checked finite linear algebra implementations; there is no claim of independent external referee review or new Lean kernel checks. Neither the rational-function theorem nor its degree reduction decides any of the 22 primitive coefficient equations. The next nonredundant auxiliary-function task is to study the finite possibilities with repeated grid poles of total degree <=34 (contact <=14), or functions with poles outside the grid with a separately certified denominator estimate. An effective specialized global rank/index theorem or stronger irrationality bound remains needed.
