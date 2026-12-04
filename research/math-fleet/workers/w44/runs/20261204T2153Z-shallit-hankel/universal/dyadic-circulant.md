# Nonvanishing at all dyadic orders along doubled letters

Let σ send the letters 1,2,3,4 respectively to 12,23,14,32, and let a be the one-sided fixed point starting in 1. Write H(n,k) for the determinant of (a[k+i+j]) for 0≤i,j<n.

**Theorem.** If a[s]=a[s+1]=2, then H(2^m,2^m s) and H(2^m,2^m s+1) are nonzero for every m≥0. In particular one can use s=1 for all m. This establishes two explicit unbounded families in the original integer problem.

**Proof.** Write N=2^m and U=σ^m(2). At position Ns the fixed word contains UU. For offset δ=0 or 1 the matrix entries are U[(δ+i+j) mod N]. Reversing the cyclic column index, j↦−j mod N, makes this circulant. Thus its determinant is nonzero if P(X)=Σ_{j=0}^{N−1}U[j]X^j has no common root with X^N−1. The shift δ only changes the Fourier factors by roots of unity. The root 1 is harmless, since P(1)>0.

Index parent letters from 1 to 4, put f=(1,2,3,4)^T, and write L,R for the two pullback matrices acting on a column coding by (Lg)_i=g_{left(i)}, (Rg)_i=g_{right(i)}. Concretely left=(1,2,1,3), right=(2,3,4,2). Hence S=L+R counts letter occurrences in each substituted block. At depth h, write c_{h,j} for the four-vector whose i-th entry is σ^h(i)[j]. Its complete set of columns is C₀={f}, C_{h+1}=LC_h∪RC_h. Every depth h≥2 has span Q^4. Indeed the four depth-two blocks are 1223,2314,1232,1423. The matrix with these four rows has determinant 10. If C_h spans Q^4, then C_{h+1} spans im L+im R. This sum is Q^4 because det(L+t R)=t(t−1)(t+1), for instance at t=2.

Let ζ have exact order 2^ℓ, 1≤ℓ≤m, and put D=2^{ℓ−1}. The polynomial P folds into blocks of length 2D. Since ζ^{2D}=1, the relevant weighted count of depth-ℓ parent types is the row vector v=e₂^T S^{m−ℓ}. Since ζ^D=−1, the difference of the two half-blocks gives

P(ζ)=Σ_{j=0}^{D−1} [v(L−R)c_{ℓ−1,j}] ζ^j.

The rational polynomial on the right has degree <D. The minimal polynomial of ζ is X^D+1, of degree D. It therefore suffices to show that some coefficient v(L−R)c_{ℓ−1,j} is nonzero.

Up to a positive scalar, all possibilities for v are in this table. Each successive row is obtained by multiplying the previous v by S, and the last row times S is twice itself.

| m−ℓ | v | w=v(L−R) | wf | wLf |
|---:|---|---|---:|---:|
| 0 | (0,1,0,0) | (0,1,−1,0) | −1 | 1 |
| 1 | (0,1,1,0) | (1,1,−1,−1) | −4 | −1 |
| 2 | (1,1,1,1) | (2,−1,0,−1) | −4 | −3 |
| ≥3 | (2,3,2,1) | (4,0,−2,−2) | −10 | −4 |

For ℓ=1 use wf. For ℓ=2 use wLf. For ℓ≥3 the complete columns at depth ℓ−1 span Q^4, so the nonzero row w cannot annihilate all of them. This settles every root of unity. ∎

With the convention Res(X^N−1,P)=∏_{ζ^N=1}P(ζ), the exact determinant is (−1)^{⌊(N−1)/2⌋+δ(N−1)}Res(X^N−1,P). The column permutation j↦−j mod N has ⌊(N−1)/2⌋ transpositions. A cyclic unit shift of rows has sign (−1)^{N−1}. The source check compares this formula with separately implemented exact integer elimination on matrices from the original fixed word.

The argument uses the actually occurring equal pair 22. General shifts can cross two different supertiles, for which the resulting matrix need not be circulant. Such shifts and arbitrary orders remain open.
