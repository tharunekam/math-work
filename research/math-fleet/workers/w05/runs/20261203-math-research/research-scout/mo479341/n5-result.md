# The order-five refined meander determinant

For the 42 noncrossing perfect matchings on ten points, Stanley's refined meander determinant has four distinct rational irreducible factors. Their weighted degrees and multiplicities are \(20^1,30^1,30^2,50^2\), where the superscript is the multiplicity. Each factor, normalized to have coefficient one on its pure power of \(p_1\), is Schur-positive. This settles the determinant-factor test at \(n=5\). The registered theorem quantifies over every \(n\), which remains open. [Original question](https://mathoverflow.net/questions/479341)

## Blocks over the rationals

Let \(R\) rotate the ten boundary labels by one, \(S\) reflect index \(i\) to \(-i\bmod10\), \(C=R^5\), and \(L=R^2\). These act by permuting the matching basis. Use the simultaneous \(c,s\in\{+1,-1\}\) eigenspaces of \(C,S\). Split each space further by the projection \(P=(I+L+L^2+L^3+L^4)/5\) and its complement. The projections commute. The meander matrix \(H\) commutes with them since conjugating both matchings by a dihedral permutation preserves cycle type.

| \(c\) | \(s\) | space for \(P\) | dimension | multiplicity of its determinant |
|---|---|---|---:|---:|
| − | − | image | 4 | 1 |
| + | + | image | 6 | 1 |
| − | + | kernel | 6 | 2 |
| + | + | kernel | 10 | 2 |

In each kernel row, the space with opposite reflection sign has the same determinant. The intertwiner \(L-L^{-1}\) anticommutes with \(S\), commutes with \(C,H\), and is invertible on \(\ker P\) because a fifth root of unity equal to its inverse must be one. All unlisted image spaces are zero. The script constructs each basis over \(\mathbb Q\) and checks, separately for every cycle-type coefficient matrix \(A\), the exact equality \(AB=BA_{\mathrm{small}}\). The block dimensions with multiplicities sum to 42. [Block construction](n5_blocks.py)

## Irreducibility certificates

Give \(p_i\) weight \(i\). Each entry of \(H\) has weight five. A dimension-\(d\) block determinant has weight \(5d\), with leading term in \(p_5\) equal to a nonzero rational constant times \(p_5^d\). Thus a primitive integral factorization would have constant leading coefficients in \(p_5\), and every nonconstant factor would have positive \(p_5\)-degree. Specialize \((p_1,p_2,p_3,p_4)=(1,0,0,1)\) and retain \(w=p_5\). In each row the specialization has the same degree and, after division by its leading coefficient, is irreducible over the indicated finite field.

| Dimension and block | leading coefficient | prime | monic coefficients, highest degree first |
|---|---:|---:|---|
| 4, \((-,-,\mathrm{image})\) | 4 | 7 | 1, 0, 6, 0, 3 |
| 6, \((+,+,\mathrm{image})\) | 48 | 13 | 1, 11, 6, 9, 12, 8, 7 |
| 6, \((-,+,\mathrm{kernel})\) | 16 | 73 | 1, 39, 69, 53, 41, 1, 1 |
| 10, \((+,+,\mathrm{kernel})\) | 64 | 3 | 1, 1, 0, 0, 1, 0, 1, 0, 2, 1, 1 |

For each reduced polynomial \(f\) of degree \(d\), the verifier checks \(w^{p^d}=w\bmod f\) and \(\gcd(f,w^{p^{d/q}}-w)=1\) for every prime \(q\mid d\). None of the chosen primes divides the leading coefficient. Gauss's lemma and specialization therefore give irreducibility over the rational power-sum ring. Adding unused independent variables preserves irreducibility. The two dimension-six polynomials are distinct since both have pure \(p_1^{30}\) coefficient one and their \(p_5^6\) coefficients differ. All four have pure \(p_1^{5d}\) coefficient one because \(H\) becomes the identity at \(p_1=1, p_{i>1}=0\). The specialized polynomial for each of the six nonzero blocks was also reproduced directly from its three contributing matrices, without using the expanded determinants. [Finite-field data](irreducible-certificates.json) · [Verifier](n5_certify.py) · [Exact polynomial computation](n5_factors.py)

## Positivity of each restricted determinant

Every chord of a noncrossing matching connects opposite parities, since the points strictly inside it are paired internally. Each matching \(u\) is thus a bijection \(\sigma_u\) from the five odd labels to the five even labels, which we identify with a permutation on five letters. The two parity restrictions of \(uv\) have the same cycle type as \(\sigma_u^{-1}\sigma_v\). The registered product with each cycle multiplicity divided by two therefore equals \(p_{\operatorname{type}(\sigma_u^{-1}\sigma_v)}\).

By the Frobenius character formula for the Jacobi–Trudi Schur functions, write \(H=\sum_{\lambda\vdash5}s_\lambda K_\lambda\). Here \((K_\lambda)_{uv}=\chi_\lambda(\sigma_u^{-1}\sigma_v)\) is the Hilbert–Schmidt inner product of the two matrices \(\rho_\lambda(\sigma_u),\rho_\lambda(\sigma_v)\) in a unitary representation. Thus **each coefficient matrix** is positive semidefinite. It is also a linear combination of the cycle-type coefficient matrices above, so it preserves every listed block. This coefficientwise Gram observation for the noncrossing matching set had already been recorded by SantaDemolisher on the problem board.

Fix an orthonormal column basis \(U\) for one block and write \(U^*K_\lambda U=B_\lambda^*B_\lambda\). Stack the rectangular matrices \(B_\lambda\) into one matrix \(B\) and put \(s_\lambda\) on the diagonal of a matrix \(D\) at rows belonging to \(B_\lambda\). The restricted matrix is \(B^*DB\). Cauchy–Binet expresses its determinant as a sum over row subsets of squared absolute determinants of minors of \(B\), each times a product of Schur functions. Littlewood–Richardson multiplication gives nonnegative Schur coefficients for every such product. These coefficients are rational because the same determinant was computed in a rational basis, and the Schur basis is a rational basis. Hence the normalized whole block determinant is Schur-positive. Its proved irreducibility makes this the required statement about individual factors at order five.
