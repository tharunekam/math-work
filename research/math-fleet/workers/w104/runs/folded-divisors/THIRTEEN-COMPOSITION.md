# Which binary power derivatives factor through the derivative of x¹³?

For H_d(X)=(X+1)ᵈ+Xᵈ over GF(2), the exact answer for every positive integer d is

    H_d ∈ GF(2)[H_13]  ⇔  d = 2^h · (4·16^j+1)/5   for h,j≥0.

The odd members start with 1, 13, 205, 3277. The same criterion applies to the folded maps P_d defined by H_d(X)=P_d(X²+X), since substituting X²+X is injective. This result classifies polynomial composition over the rational function field; it is independent of the hypotheses in the [five-mod-eight monodromy theorem](../negative-powers/ALL-FIVE-MOD-EIGHT.md). The [ramified-fibre argument](../negative-powers/KASAMI-THIRTEEN-RESIDUAL.md) treats the resulting infinite family of indices.

## Reduction to polynomial divisibility

For any nonconstant monic polynomial A, A(X)+A(Y) divides H(X)+H(Y) exactly when H is a polynomial in A. Indeed polynomial division writes H(X) uniquely as Σ_{i<deg A} Xⁱ h_i(A(X)). On setting A(X)=A(Y), the remainder in X has degree less than deg A. Its nonconstant coefficients h_i(A(Y)) must vanish for all i>0; algebraic independence of A(Y) forces h_i=0. The converse is the difference-of-powers identity in characteristic two.

Use A=H_13, of degree 12, and R=GF(2)[X,Y]. The complete divisor F=H_13(X)+H_13(Y) is squarefree: over the generic value H_13(Y) the derivative of H_13(X) is nonzero and the map is separable. There is no factor depending on Y alone, since F is monic in X. The two lines X=Y and X=Y+1 divide H_d(X)+H_d(Y) for every d. Thus one may use either F itself or the degree-ten divisor B=F/((X+Y)(X+Y+1)). Both are monic in X. Two computations below use these alternatives.

## Exact recursion on one binary digit

Put (a₁,a₂,a₃,a₄)=(X,X+1,Y,Y+1). A coefficient row c imposes the condition B divides Σ_i c_i a_i^d. For a digit ε∈{0,1}, determining this condition at 2d+ε is equivalent to determining four such conditions at d, as follows. Multiply the numerator by B and test divisibility by B². Every polynomial G has a unique expansion

    G = Σ_{u,v∈{0,1}} X^u Y^v Λ_uv(G)².

The section Λ_uv retains exponent pairs congruent to (u,v) modulo two and halves them after subtracting their parities. Therefore B² divides G if and only if B divides all four Λ_uv(G). Applying the sections to B Σ_i c_i a_i^ε (a_i^d)² gives precisely the coefficient rows

    c'_i = Λ_uv(B c_i a_i^ε) mod B.

Reduce modulo B by ordinary monic division in X after every step. The row constraints are linear over GF(2), so imposing a row space is equivalent to imposing any basis of it. The initial space is spanned by (1,1,1,1). At exponent zero a row passes exactly when Σ_i c_i=0 modulo B. Thus its row space accepts if all basis rows pass. With total degree of B equal to T, coefficient representatives have total degree at most T+1 by induction: (T+(T+1)+1)/2=T+1, and division by monic B does not raise total degree. Their X degrees are less than T. The algorithm therefore operates in a finite, explicitly known binary vector space. No group classification or inferred numerical periodicity enters this calculation.

## Finite certificate and its language

Using B of degree ten gives a coefficient space of dimension 300 and 517 reachable row spaces. Retaining the complete degree-twelve divisor gives dimension 408 and 508 reachable row spaces. Minimization yields the same seven-state automaton in both computations. Digits are read from least to most significant, starting at state 0.

| State | Read 0 | Read 1 | Accept if finished |
|---:|---:|---:|---|
| 0 | 0 | 1 | yes |
| 1 | 2 | 3 | yes |
| 2 | 4 | 5 | yes |
| 3 | 3 | 3 | no |
| 4 | 4 | 3 | yes |
| 5 | 3 | 6 | no |
| 6 | 1 | 3 | yes |

Initial zero digits give the powers of two. For an odd input the single high bit 1 is accepted. Any longer accepted representation with a high bit must then begin with the low-to-high digits 1011, reaching state 6. Each further block ending in a new high bit must be 0011, returning to state 6. Consequently the other odd inputs have hexadecimal representation D, CD, CCD, and so forth. This gives the closed form (4·16^j+1)/5, with j=0 accounting for 1.

The script discloses every transition and performs exact binary row reduction. The two transition tables are included, along with a reachable-product check comparing all binary words against the displayed automaton. A separate univariate division, using no section maps or automata, corroborates the result through 6,000.

    python3 cartier.py 13 > residual.json
    python3 cartier.py 13 --full > whole.json
    python3 verify-language.py residual.json
    python3 verify-language.py whole.json
    python3 direct-composition.py
