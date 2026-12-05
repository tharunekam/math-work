# All polynomial sections of the first Vieta branch

Let x be an indeterminate. For the primitive triples (1,t,(t−1)²), consider the curve in the coefficient t given by

    Y² = (1+x)(1+xt)(1+x(t−1)²).

**Theorem.** Over Q[x] the complete list of abscissas t is 0, 1, x+3, 4x+4. This also classifies the rational-function sections of this equation for which t takes integral values at infinitely many positive integer inputs.

## The two squareclasses

Write A=1+xt, B=1+x(t−1)² and q=x²+3x+1. If t is constant, the product has odd degree three except for t=0 or t=1, each of which works. If t is nonconstant of degree d, the product has degree 3d+3. Thus d is odd and A has even degree. A common factor of A and B divides q by the identity

    xB − A(xt−2x−1) = q.

The polynomial q is irreducible over Q (its discriminant is 5) and q(−1)=−1. At every irreducible factor other than x+1 or q, the valuation of A is even since (x+1)AB is a square. The parity of deg A now excludes x+1 from its squarefree part. Thus

    A = h u²,       B = (x+1) h v²,       h ∈ {1,q}.

Here u,v belong to Q[x]. Indeed the parity of the valuations gives both formulas up to nonzero rational constants, and evaluation at zero makes these constants rational squares. The same argument applies if the ordinate is only assumed rational, because a polynomial square in Q(x) is already a square in Q[x].

## Polynomial Pell descent

Put x=−s², F=s(t(−s²)−1), and G=v(−s²). Choose H=s for h=1 and H=s(2−s²) for h=q. In either case

    F² − (H²−1) G² = 1,

using H²−1=(s²−1)(s⁴−3s²+1) in the second case.

For any nonconstant H in Q[s], all the polynomial solutions of this Pell equation have F=±T_m(H) for m≥0, where T_m is the Chebyshev polynomial of the first kind. Here are details of descent. Write D=H²−1 and use the ring obtained by adjoining w with w²=D. Each solution F+wG is a unit of norm one. If G≠0, put n=deg F, d=deg H. Then n=d+deg G. After replacing the unit by its conjugate if needed, the leading coefficients of F and HG agree. The product

    (F−HG)(F+HG) = 1−G²

implies that either F−HG=0 or deg(F−HG)≤n−2d. Multiplication of the chosen unit by H−w gives F'=H(F−HG)+G and G'=HG−F. Consequently deg F'≤n−d (the zero polynomial is allowed in this bound). This unit still has norm one. When G vanishes, F=±1. Induction therefore shows that every original unit is ±(H+w)^k with integer k, since conjugation inverts norm-one units. Its scalar part is ±T_|k|(H), by the recurrence T_0=1, T_1=z, T_(n+1)=2zT_n−T_(n−1).

Here F and H are odd and F(0)=0. Since T_m(0)=±1 for even m, the index m is odd and positive.

## Excluding every higher index

At s=1 the Pell equation gives F(1)=±1. Thus t(−1) is 0 or 2. The sign of A(−1)=1−t(−1)=h(−1)u(−1)² selects t(−1)=0 if h=1, and t(−1)=2 if h=q. Both choices of H satisfy H(1)=1.

* For h=1 we have F=−T_m(s). If m≥5, take s=cos(π/m)≥cos(π/5)>√2/2. Now F=1, giving A(−s²)=1−s²−s<0, contrary to A=u². The remaining indices 1 and 3 give t=0 and t=4x+4.
* For h=q we have F=T_m(s(2−s²)). If m≥3, continuity between s=1 and s=√2 gives 1<s<√2 with H=cos(π/m), since H takes endpoint values 1 and 0. Hence F=−1. This gives A(−s²)=1−s²+s>0, since s²<2 and s>1. But q(−s²)=s⁴−3s²+1=(s²−1)(s²−2)−1<0 in that interval, contrary to A=q u². The remaining index 1 gives t=x+3.

The four ordinates, up to sign, are x+1 for t in {0,1}, (x+1)(x²+3x+1) for t=x+3, and (x+1)(2x+1)(4x+1) for t=4x+4.

Finally, if a rational function t is not polynomial, write Lt=Q+R/D with a positive integer L, Q,R,D in Z[x], 0≤deg R<deg D and R nonzero. At every sufficiently large positive integer n, 0<|R(n)|<|D(n)|. Thus Lt(n) cannot be an integer, proving the corollary. This assertion concerns sections with a rational-function ordinate. It leaves open the existence of a fixed positive triple with six individual integral inputs.

The proof above is a mathematical proof. The companion Lean file checks the ring identities used in the argument. The complete polynomial classification has not been formalized in Lean.
