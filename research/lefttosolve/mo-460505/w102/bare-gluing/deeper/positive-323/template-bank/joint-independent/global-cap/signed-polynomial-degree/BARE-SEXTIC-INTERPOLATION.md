# Specimen 323 requires degree six on its original signed data

Let \(D(d)\) be the signed displacement on a nonzero difference of the regular ternary model. The relation \(D(-d)=D(d)\) is part of its definition. For a nonzero linear functional \(\lambda:\mathbb F_3^7\to\mathbb F_3\), consider polynomials \(p\) whose evaluations at the 218 observed differences equal \(\lambda(D(d))\).

**The minimum interpolation degree is six for every one of the 2,186 nonzero \(\lambda\).** The lower bound uses the original signed directions of bare specimen 323. It applies also to any completion, even if the value at zero is chosen freely. A single explicit degree-six vector polynomial meets all 218 original signed values and vanishes at zero. Its unassigned values have been used solely for interpolation.

## The lower bound

Suppose \(p\) has degree at most five. Its even part \(q(x)=(p(x)+p(-x))/2\) still agrees with every observed value. It contains only monomials of even degree and has degree at most four. Reducing individual exponents by \(X^3=X\) preserves parity and never increases degree.

Split a difference into its vertical coordinate \(u\in\mathbb F_3\) and its six horizontal coordinates \(h\). The trace \(G(h)=\sum_{u\in\mathbb F_3}q(u,h)\) belongs to the 22-dimensional span of the constant function and the 21 quadratic monomials \(h_i h_j\) with \(i\le j\). For a reduced monomial, summing over \(u\) kills exponents zero and one. Exponent two contributes \(0^2+1^2+2^2=2\), leaving an even horizontal monomial of degree at most two.

The Bose data give 36 complete vertical fibres up to simultaneous negation. Let \(Y_h\) be the vector sum of the three observed displacements on that fibre. Then \(G(h)=\lambda(Y_h)\). The certificate contains seven lists of weighted fibre starts. The \(j\)-th list has coefficients \(w_{j,h}\in\{1,2\}\) and satisfies
\[
 \sum_h w_{j,h}=0,\qquad
 \sum_h w_{j,h}h_a h_b=0\quad(1\le a\le b\le6),\qquad
 \sum_h w_{j,h}Y_h=e_j.
\]
Consequently \(0=\sum_h w_{j,h}G(h)=\lambda(e_j)\) for every standard basis vector. This contradicts the choice of \(\lambda\).

The verifier checks these 203 identities directly. Equivalently, the 36 by 22 feature matrix has rank 22 and its augmentation by the seven signed columns has rank 29.

## An explicit upper witness

The certificate lists 107 nonzero terms of a vector-valued reduced polynomial. A term is \([e,c]\), where the seven least-significant-first ternary digits of \(e\) are its exponents and those of \(c\) are its vector coefficient. Direct evaluation gives \(D(d)\) at all 218 observed differences and zero at the origin. All terms have even degree at most six. Projecting this vector polynomial along any \(\lambda\) gives an upper witness for the original interpolation problem.

| Maximum even degree | Monomials | Evaluation rank on the 109 directions | Rank with seven observed output columns |
|---|---:|---:|---:|
| 0 | 1 | 1 | 8 |
| 2 | 29 | 29 | 36 |
| 4 | 190 | 94 | 101 |
| 6 | 547 | 109 | 109 |

When the origin is included, the first three pairs of ranks are unchanged. Both degree-six ranks become 110. Polynomial equality on the observed differences places no condition on the Steiner joins outside them.

## Reproduction

The two programs reconstruct the 109 projective labels from the nine original rows and 36 Bose triples of survivor 323 at catalogue commit `b64214ec2bc8459016e98b38bdd3a4be5cb333ce`. The Python program independently builds the finite-field matrices, solves for the seven dual witnesses and solves for a sextic vector interpolant. The Node program replays the witnessed identities directly from the physical coordinates and evaluates each monomial. The receipt has SHA-256 `d995fa2f3e3ca4489cd0384b7dc917c177e02a3e25a0f5eaa6823ff14ff304e5`.

~~~sh
python3 certify-bare-sextic.py > /tmp/w102-bare-sextic.json
cmp /tmp/w102-bare-sextic.json bare-sextic-certificates.json
node verify-bare-sextic.mjs
~~~

The eight-fibre cubic certificate and the exact degree-four classification on individual three-dimensional vector hosts remain separate finite results.
