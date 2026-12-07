# A bad-prime condition on Boyer’s full Mordell–Weil lattice

Write the prospective middle row as (a,b,c), with b³−a³=A=240597 and c³−b³=D=1147627. On the short curve Y²=X³−432D² the lower root is b=(Y−36D)/(6X). The basis P1,P2,P3,P4 is the ordered basis in the parent Boyer search.cpp. Its coefficients n1,n2,n3,n4 may be arbitrarily large or negative.

## Coefficient condition

Let I=n2+5n3+n4 and J=n1+2n3. Reduce I modulo 9 and J modulo 3 to get (i,j). All rational completions avoid

    (2,2), (4,0), (5,2), (7,0), (8,2).

In the class (1,0) impose the additional condition

    k = (I−1)/9 + 8(J/3) + 7n3 + 7n4  (mod 9)
    k belongs to {0,1,8}.

These two finite tests exclude a fraction 17/81 of coefficient vectors by congruences alone. The original near-row P3 fails the first condition. Both known full rows P1 and P2 pass.

## Affine local test

Write v=v3. If v(b)<0 or v(b)=0, the factor 1−A/b³ is 1 modulo 9, hence a cube in Q3. Every integral unit congruent to 1 or −1 modulo 9 is a cube. Indeed (1+3z)³=1+9(z+3z²+3z³), and the parenthesized polynomial is a bijection of Z3 by Hensel lifting.

For b divisible by 3 put u=b/3. The relevant quantity is u³−8911. If 3 divides u this is −1 modulo 9 and is a cube. If u is 2 modulo 3 it is −2 modulo 9 and fails. If u is 1 modulo 3, then u³−8911 is divisible by 9 and must be divisible by 27, requiring u=1 modulo 9 since 8911=1 modulo 27. The only remaining class is b=3 modulo 27. There is a unique α in Z3 with α³=8911, and α=55 modulo 81. Write s=(u−α)/9. Then

    u³−8911 = 27s (α²+9αs+27s²).

The factor in parentheses is 1 modulo 9. Consequently the exact remaining local requirement is that s itself be a cube in Z3.

## Formal neighborhoods and the finite certificate

Let E_h denote the points near the identity with formal parameter t=−X/Y of valuation at least h, together with the identity. For a point with 3 dividing b, c is a unit because D=1 modulo 9. Hence X=12D/(c−b) and Y=36D(c+b)/(c−b) satisfy v(X)=1 and v(Y)=2. Conversely a bad missing cube must be in such an integral b-neighborhood.

For translation by T in E_n, n≥2, the standard integral expansion on the short Weierstrass equation gives

    X' = X+2Yt+3X²t²+O(t³)
    Y' = Y+3X²t+6XYt²+O(t³).

For example, to obtain the expansions by ordinary chord addition write X(T)=U/t², Y(T)=−U/t³. Then U²(1−U)=−432D²t⁶ and U=1+O(t⁶) in Z3[[t]]. Substitution in the slope formula gives the displayed Taylor coefficients and integral remainders. We have v(X')=1. In the numerator of b'−b the linear term is (3X²−12bY)t=36Xc²t, the quadratic coefficient 6XY−18bX² has valuation at least 4, and the remaining terms have valuation at least 3v(t). The denominator 6X' has valuation 2. Thus v(b'−b)=v(t)+1 for nonidentity T. In particular E_2 leaves b modulo 27 constant on every divisible-b neighborhood, and E_4 leaves b modulo 243 constant there. This also shows a class represented outside those neighborhoods cannot become a bad one by E_2 translation.

Exact rational additions in verify-local.cjs give the following parameters of T1=3P1, T2=9P2, T3=P3−5P2−2P1 and T4=P4−P2. Each t has valuation 2, and the four residues modulo 81 are respectively 9,72,18,18. Thus every coefficient vector is congruent modulo E_2 to iP2+jP1. The 27 exact representatives are in the receipt. The rejected representatives have b=15,12,24,21,6 modulo 27 in the displayed order. Twenty-one classes automatically pass the local condition at affine points. The identity itself has no affine row. Its E_2 translates away from the identity have a pole in b and satisfy the cube condition. One class remains undecided, represented by P2.

In that class the difference from P2 is ((I−1)/9)T2+(J/3)T1+n3T3+n4T4. Within E_2 the integral formal group law is addition in t modulo 81, as its higher terms contain both input parameters. Since t(T2)/9=8 modulo 9 is invertible, that difference equals kT2 modulo E_4. For k=0 through 8 exact representatives (1+9k)P2, with k replaced by a congruent signed integer for smaller arithmetic, have b equal to 165+27k modulo 243. Since 3α=165 modulo 243 this k is s modulo 9. The only cube residues modulo 9 are 0,1,8. The 27 primary classes are uniformly occupied because n1 and n2 vary independently, and k is uniform on the undecided class because n2 can vary by 9. The combined rejected fraction is (5+6/9)/27.

## Exact local density

The point 9P2 has v(t)=2. The formal law gives v(t(m·9P2))=2+v3(m) for nonzero integers m: multiplication by a 3-adic unit preserves parameter valuation, and multiplication by 3 raises it by exactly one, since all higher terms have valuation at least twice the input valuation. The map sending m to s on P2+m·9P2 therefore preserves 3-adic distances by the translation computation above. It induces a permutation at each finite residue level and extends to an isometry of Z3 onto Z3. The same holds with the other coefficients fixed in the undecided class. The normalized measure of cubes in Z3 is (2/9)/(1−1/27)=3/13. Hence the full bad-prime condition retains (21+3/13)/27=92/117 of the coefficient lattice in the natural 3-adic density sense and excludes 25/117. A finite-index congruence condition cannot discard the entire surviving residue disk.

Run `node verify-local.cjs` and compare stdout to `verification-local.json`. The verifier also checks the predicted 243-periodic divisible-b condition directly against cubes modulo 6561. This result concerns only the local missing-cube test at 3.
