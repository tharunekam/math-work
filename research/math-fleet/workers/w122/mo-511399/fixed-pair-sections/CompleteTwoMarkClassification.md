# Complete classification of persistent rational sections on every two-mark Pell family

Fix 0<a<b and 0<u<v in the integers. Work on a genuine two-mark Pell family with infinitely many integral specializations as in TwoMarkedDescent.md. The only possible positive constant sections are u and v. Every nonconstant rational section with infinitely many positive integral specializations is the regular input (c−a−b)/(ab), or else has simple poles and is one of the symmetric-pair sections described in LaurentUnits.md. No other pole order can occur. Existence of a symmetric integer pair and an admissible integral seed are separate questions. The original problem asks about inputs on individual curves; this theorem allows sporadic marks on a given fiber.

By BranchedDescent.md the only case left to consider is a polynomial P(c) with positive leading coefficient k and positive odd degree h. A square in Q(c,s), with s²=d(1+uc)(1+vc), that belongs to Q(c) is either a square in Q(c) or d(1+uc)(1+vc) times a square there. The first possibility gives only the regular input by FixedPairSections.md. We prove the second is impossible, for every h and every positive integer choice.

Set A=1+aP, B=1+bP and C=1+cP. The polynomials A and B never share a zero. An odd root of A outside −1/u and −1/v must be shared with C, hence must equal a. Similarly the only other possible odd root of B is b. The odd degrees of A and B force their monic squarefree parts to have degree one or three. They have disjoint support. They cannot both have degree three, as they would both contain the two negative twist roots.

If both squarefree parts are linear and one of their roots is positive, say b, write B=bk(c−b)V² for monic V. For every real c<0 one has P(c)<0, hence C(c)>0. The two negative simple twist roots must then occur in A, contrary to its linear squarefree part. The same argument applies if the positive root is a.

If both squarefree parts are linear with negative roots, they use exactly the two twist roots. Thus C has even divisor and is a constant times a polynomial square. The identity C(0)=1 makes the constant a rational square. At the negative root of A, say −1/r with r one of u,v, P(−1/r)=−1/a, giving the rational square 1+1/(ar). This is impossible. For every positive integer n, n and n+1 are coprime, so if n(n+1) were square they would be consecutive positive squares. Equivalently n²<n(n+1)<(n+1)².

It remains to consider degree three and degree one. Write the coefficient on the first factor as a and on the second as b, swapping their names if needed; the argument does not require their relative order. The odd support of A is exactly {a,−1/u,−1/v}; that of B must be {b}. Consequently C has squarefree part (c−a)(c−b). With m=(h−1)/2 and monic V,Z in Q[c], this gives

    1+bP=bk(c−b)V²,        1+cP=k(c−a)(c−b)Z²,
    deg V=deg Z=m.

Subtracting the identities gives the polynomial Pell equation

    c V²−(c−a)Z²=1/(bk).

All zeros of Z lie strictly in (0,a). To see this, set w=√c+√(c−a), so √c=(w+a/w)/2 and √(c−a)=(w−a/w)/2. The Laurent polynomials √c V±√(c−a)Z have constant nonzero product. They are monomials, exchanged by w↔a/w. The first is αw^(2m+1) because V,Z are monic. Putting w=√a·exp(iπj/(2m+1)), 1≤j≤m, makes their difference vanish while √(c−a)≠0. This produces the m distinct zeros c=a cos²(πj/(2m+1)) of Z satisfying 0<c<a. The assertion is vacuous for m=0.

Since Z is monic, it follows that (b−c)Z(c)²>b Z(0)² for every real c<0. The value of C at zero gives abk Z(0)²=1. The identity

    1+aP=(c−a)[1+ak(c−b)Z(c)²]/c

then shows that 1+aP never vanishes at a negative value. This contradicts its two specified negative roots and completes the proof.

There is also a real polynomial proof of the same inequality that avoids locating the zeros. Expanding the odd Laurent power shows that Z(c), up to a nonzero scalar, equals the sum over 0≤j≤m of binomial(2m+1,2j+1) c^(m−j)(c−a)^j. At c=−t<0 every summand has the same sign. The last has absolute value (a+t)^m and coefficient one, so |Z(−t)|≥|Z(0)|. The strict factor b+t>b gives the required inequality even if m=0. TwoMarkPolynomial.lean formalizes the nonnegative binomial-tail bound for arbitrary natural weights and the consecutive-square obstruction used in the linear/linear case. Both compile with pinned Lean 4.33.1, using propext and Quot.sound only.

Combining this exclusion with the four-infinity descent and the Laurent-unit analysis gives the classification above. The finite Padé studies in TwoPoleEnumeration.md are independent exact numerical instances of this all-parameter theorem.
