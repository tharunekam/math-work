# Binary degree-Krylov obstruction and mod-four diagonal lifting (G26)

This is a finite necessary condition on actual simple graphs, independent of the nearest-band asymptotic estimates. It is a new direction relative to the recorded G26 cubic-singleton square-window work. No claim of universal forbidden orders or of external novelty is made.

## 1. Squared degree-Krylov divisibility

Let A be a symmetric hollow integer adjacency matrix, B its reduction over F_2, and 1 the all-ones vector. Let K be the monic generator of the ideal of polynomials p in F_2[X] satisfying p(B)1=0. Its degree r is the dimension of span{1,B1,B^2 1,...}: the first dependence expresses the next vector in the earlier span, and multiplying by B keeps this span invariant.

For every j >= 0, entrywise in F_2,

    diag(B^(2j)) = B^j 1,
    diag(B^(2j+1)) = 0.

Indeed B^j is symmetric; the first identity is a sum of squares of binary entries and the second is the quadratic form (B^j e_v)^T B (B^j e_v). The diagonal of B is zero and the off-diagonal terms pair and cancel.

Let f be ANY monic integer polynomial annihilating A, and F its reduction. In characteristic two write uniquely

    F(X) = E(X)^2 + X O(X)^2

by extracting even and odd coefficients. Applying the diagonal identities to F(B)=0 and to B F(B)=0 gives E(B)1=0 and B O(B)1=0. Therefore K divides E and X O. Since

    X F = X E^2 + (X O)^2,

we obtain the exact divisibility

    K^2 divides X F.                                  (1)

In particular, if K(0)=1 then K^2 divides F. Equivalently, if F=S^2 R with R squarefree monic, write R=U^2+X V^2. The polynomials U,V are coprime (otherwise a common irreducible factor squared divides R); gcd(U,X V) is X when X divides R, and 1 otherwise. Thus gcd(E,X O)=S times X if X divides R, and S otherwise. This also handles R=X (U=0,V=1). The exact possible multiplicity of every irreducible in K follows from (1), including the extra one-half rounding at the zero root.

The rational minimal polynomial m of A is integral monic, because the symmetric real matrix is diagonalizable and m is the product of the distinct monic irreducible factors of its integral characteristic polynomial. Its degree s is the number of distinct adjacency eigenvalues. Taking f=m in (1),

    s >= 2r-1, and s >= 2r when K(0)=1.

These bounds involve no numerical eigenvalue computation. They apply to every C4-free minimum-degree witness at every order, and also to graphs outside the Ramsey setting.

## 2. Consequences at six distinct eigenvalues

If r=3 and s=6, the quotient X F/K^2 is monic linear, either X or X+1. Hence the only possible binary minimal-polynomial residues are

    F=K^2, or F=(K^2/X)(X+1) with X|K.

If K is either irreducible cubic X^3+X+1 or X^3+X^2+1, the second option is impossible. Then s=6, F=K^2, and every nonconstant rational irreducible factor of m has degree divisible by three: its monic reduction has the same degree and factors only into copies of K. In particular a quadratic principal irreducible factor is impossible. This is a finite exclusion of the surviving quadratic-principal six-eigenvalue family **under the indicated binary degree-Krylov condition**. If r>=4, all s<=6 are impossible without any assumption on the rational factor pattern.

More generally, for r=3 and s=6, every irreducible factor of F other than X and X+1 has even multiplicity. Thus a rational quadratic plus two singleton nonprincipal pattern cannot have exactly one of its two quadratic factors reduce to X^2+X+1. This conclusion is about the minimal polynomial, not the characteristic polynomial. For the separate characteristic polynomial over F_2, symmetry and zero diagonal imply only powers with the parity of the order occur: in the determinant expansion, permutations with a cycle of length >=3 cancel against reversing their first such cycle (choose the cycle by its least vertex), leaving only fixed points and transpositions. In particular if the only nonlinear factor is a multiplicity-one quadratic principal factor, it cannot reduce to X^2+X+1.

## 3. Mod-four lift: stronger than even the full binary matrix test

For a vertex v let S_j(v) be the positions of odd entries in row v of A^j, e_j(v)=|S_j(v)|, and t_j(v) the number of original unordered edges inside S_j(v). We have e_0=1 and t_0=0. By symmetry,

    (A^(2j))_vv = sum_w (A^j_vw)^2 = e_j(v) mod 4,
    (A^(2j+1))_vv = 2 sum_{wz in E} A^j_vw A^j_vz = 2 t_j(v) mod 4.

The second equality is a congruence for the edge count, not an assertion that the walks have multiplicity one. Both statements follow by reducing each integer square or product modulo four. For C4-free graphs S_2 is particularly accessible: off the diagonal its support is exactly the pairs with a common neighbor, and the diagonal is degree parity. t_1 is the number of triangles at v.

Suppose an integral monic sextic f=X^6+sum_{i=0}^5 c_i X^i annihilates A. Write c_i=a_i+2z_i, with a_i in {0,1}. Let a be any of the binary sextic residues satisfying F(B)=0 (an even stronger prerequisite than (1)). For each vertex set

    B0 = e3 + a4 e2 + a2 e1 + a0 + 2(a5 t2 + a3 t1),
    B1 = 2t3 + a5 e3 + a3 e2 + a1 e1 + 2(a4 t2 + a2 t1).

Both B0 and B1 are even because F(B)=0. The diagonals of f(A) and A f(A), reduced modulo four, imply

    B0/2 + z0 + z2 e1 + z4 e2 = 0 mod 2,
    B1/2 + z1 e1 + z3 e2 + z5 e3 = 0 mod 2.           (2)

Conversely, for a fixed binary residue, these two equations are sufficient for the existence of a coefficient lift making just those two diagonals vanish modulo four: the even and odd coefficient-lift variables are disjoint. They are NOT sufficient for an actual annihilator. Thus (2) is an inexpensive two-span obstruction on actual graph data: B0/2 must lie in the binary span of 1,e1,e2, and B1/2 in that of e1,e2,e3. If no binary residue survives, there is no monic integral sextic annihilator and hence s>=7 (a smaller monic annihilator could be multiplied by a power of X to degree six).

## 4. Genuine strict nearest-band control

Use the Afzaly--McKay catalogue graph already present in the G24 leaf-star audit, sparse6:
:R__@_bbC`CaD`EdFG_BgHIeFIaCJcE_HMaFMbGOkLNP

Its graph6 code (same labels 0..18) is R{CYPHA@[_?F?qI@@OC?`GOGO_G?Eg. It has N=19=4^2+floor(4/2)+1 and every degree is 4 or 5. Exact integer multiplication verifies C4-free. Exactly two of the 64 monic binary sextics annihilate its full adjacency matrix:
F1=X^6+X^5+X^4 and F2=X^6+X^3.

The even-row mod-four ledger rejects both. The relevant counts (e1,e2,e3,t1,t2) are:

    vertex  1: (4,16, 4,2,30)
    vertex 10: (4,14,10,1,25)
    vertex 12: (4,14,10,0,24)

For F1, B0/2 has parity 0 at vertex 1 and 1 at vertex 10. For F2, it has parity 0 at vertex 1 and 1 at vertex 12. Each pair has identical parity of e1,e2, so any z0,z2,z4 gives the same correction at both vertices. This is an explicit contradiction to (2) for each residue. The graph has nine distinct eigenvalues (integer characteristic factorization: (X-2)^4(X+2)^4(X^2+X-3)^3(X^5-3X^4-11X^3+16X^2+20X-16)). Hence it is a genuine strict separation from the full binary annihilator test, not a graph realizing the forbidden six-eigenvalue hypothesis. It is not a separation from arbitrary other spectral or incidence obstructions.

Three independently generated C4-free consecutive-degree controls at (d,N)=(3,11),(4,18),(4,19), graph6 codes J?QIc_qYTH?, QIQ?_LLh@?_Ha?s?@OO_[_@Oa?g, RPg?_@@A[CH?BcCPGPCAQTG?CD@G@G, have binary degree-Krylov ranks 6,9,10 and exact distinct adjacency eigenvalue counts 11,18,19. Formula (1) gives bounds 11,17,19, respectively. In two genuine six-vertex atlas controls the irreducible cubic K yields exactly six distinct eigenvalues, confirming the sharpness of the cubic degree budget.

## 5. Limits

This work neither assumes nor proves that all large near-band witnesses have high binary Krylov rank or fail mod-four lifting. Regular graphs have r<=1, and there are many actual small graphs passing both lifts. It excludes a finite graph-dependent subclass, not unrestricted existence, a universal forbidden order, or the Erdős 552(ii) root. The algebraic extraction above is a mathematical proof; the matrix diagonal identities and scalar divisibility/row obstructions are formalized separately. The catalogue graph is attributed to its existing source, not presented as a new extremal construction. No publication to the prize intake is warranted for this auxiliary result.
