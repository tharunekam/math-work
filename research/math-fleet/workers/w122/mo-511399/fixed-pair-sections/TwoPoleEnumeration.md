# Complete two-pole section tests on the exceptional neighborhoods

Fix positive integers a<b and u<v. The two archived cohorts comprise 138 neighborhoods from the four-mark search and 330 neighborhoods from the eleven published five-mark examples. The rank calculation in ProductRanks.md and the polynomial calculation in PoleBounds.md leave respectively six and nine cases. In every remaining case the two prescribed squareclasses are trivial, and δ=uv is nonsquare. On the product quotient use a parameter t with D=t²−δ, C=u+v−2t and c=C/D. The product square root is ±(t−u)(t−v)/D. The two poles of c are conjugate.

**Result.** In each remaining case the only nonconstant positive rational section attaining integral values on infinitely many admissible integral fibers is the regular input (c−a−b)/(ab). Combined with the quotient descent and constant-section classification, the only possible persistent heights on each of the neighborhoods in either entire cohort are u, v and the regular input. The result concerns rational sections with infinitely many integral specializations. Individual fibers may have additional integral inputs.

## Exact reconstruction

From PoleBounds.md an eligible nonconstant x is N(t)/D^h for a polynomial N of degree at most 2h, coprime to D, with 1≤h≤12. Near either real pole the order of the square (1+ax)(1+bx)(1+cx) is −(3h+1), so h is odd. Write the squarefree part of D^h+aN over Q as a scalar times monic F. A zero outside D can have odd multiplicity only where c=a, because 1+bx never vanishes there simultaneously with 1+ax. At t=∞, c=0, the zero of 1+ax, if present, has even order. Thus the degree of F is even. The quadratic C−aD has two distinct roots, with discriminant 4(1+au)(1+av)>0. Even if both roots are rational, the only possibilities for F are 1 and the monic associate of C−aD. The analogous choices for G, using b, give

    D^h+aN = α F A²,       D^h+bN = β G B².

Here α, β are nonzero rational scalars, A,B are polynomials, deg A≤h−deg F/2 and deg B≤h−deg G/2. Elimination gives

    F A²−ρ G B² = κ D^h,    ρ=aβ/(bα),    ακ=(b−a)/b.

When F=G=1 the original square condition implies 1+cx is αβ times a square in Q(t). Evaluating at t=∞, where x is finite and c=0, proves αβ is a rational square. At a pole of c the norm equation implies ρ is a square in Q(√δ). Its rational squareclass is [ab]. Therefore either ab or abδ must be a rational square. The receipt checks that neither is a square for any of the fifteen cases.

For the other three choices reduce R=G/F modulo D. Existence requires that ρR is a square in Q(√δ), so its norm forces Norm(R)=z² in Q. Choose the sign of z so that s=2(Re R+z) is nonzero. The identity (R+z)²=sR gives all rational choices of the squareclass of ρ, namely [s] and [δs]. Indeed a rational number becomes a square in a quadratic field precisely in squareclass 1 or δ. Both signs of each initial square root lift uniquely modulo every D^h, since the roots are units in characteristic zero.

For each lift w, solve the linear system A=wB modulo D^h at the stated degree bounds. For any two solutions the cross determinant has degree strictly less than 2h, since at least one of F,G has degree two. As it vanishes modulo D^h it vanishes identically. Every nonzero solution therefore determines the same primitive ratio after removing common factors. A genuine A,B must already have constant gcd because any common root would force D to vanish, where both numerators are units. Recover κ,α,β,N by exact arithmetic; reject a zero norm constant or a cancelled pole. The final square test is precisely that αβFG(D^{h+1}+CN) is a square polynomial, since 3h+1 is even.

Each of the 15 rows produced five distinct candidates at each h=1,3,5,7,9,11. Exactly one of those 30 candidates survives per row, always at h=1 and always with N=(C−(a+b)D)/(ab). All 450 final tests and all fifteen exact numerator identities are reproducible with Python and python-flint 0.8.0.

    python two_pole_pade.py product-twist-ledger.jsonl.gz published-product-ledger.jsonl.gz > two-pole-results.jsonl
    python verify_two_pole_results.py product-twist-ledger.jsonl.gz published-product-ledger.jsonl.gz two-pole-results.jsonl

The first ledger is at commit 630d7750d6befc9fabb3983cd946ce742d39d3c6 and the second at 0c9dce4c1b97beaa9c266442cb68fd0474ecc230, both in this directory. The original six-input problem remains open.
