# Three additional complete families and 109 exact order subcells

Use the coefficient-eight receiving-both pattern, complete-face bit order and mathematical premises from FIVE_ACTIVE_QUADRATIC_EXCLUSIONS.md. The active face bits are \(acb,acd,abd,cbd,ade,cbe\) in increasing powers of two. The first order label selects the largest of \(A,D,E\), and the second selects the largest of \(C,B,E\).

This extension excludes three further complete active missing-face families,

\[
27,\qquad39,\qquad51.
\]

Together with the first packet, the seven excluded complete masks are

\[
15,\ 27,\ 31,\ 39,\ 47,\ 51,\ 63.
\]

The family with mask \(27\) consists of \(acb,acd,cbd,ade\). Its simultaneous vertex renaming \(a\leftrightarrow c,\ b\leftrightarrow d\) gives mask \(39\). Mask \(51\) consists of \(acb,acd,ade,cbe\) and is invariant under this renaming.

## Order-subcell coverage

Fifty-seven explicit integer certificates, together with the indicated symmetry, cover 109 distinct order subcells across eighteen complete families. Every family has nine possible pairs of maximum choices.

| Complete mask | Covered order subcells |
| --- | --- |
| 7, 11 | 6 each |
| 13, 14 | 5 each |
| 19, 23 | 6 each |
| 27 | 9 |
| 28 | 4 |
| 29, 30, 35 | 6 each |
| 39 | 9 |
| 43 | 6 |
| 44 | 4 |
| 45, 46 | 6 each |
| 51 | 9 |
| 60 | 4 |

The data and verification output identify every individual order subcell. The symmetry exchanges the two order labels while simultaneously permuting the face bits.

## Exact verification

Each certificate is a nonnegative integer combination of the quadratic semantic inequalities defined in the first packet. The independent verifier reconstructs each row polynomial from its mathematical formula and recovers its coefficients by exact interpolation at the origin, the ten unit vectors, their doubles, and the forty-five pairwise unit sums.

The 2,151 selected rows yielded 141,966 integer coefficients. Each independently reconstructed coefficient matched the corresponding entry of the separately generated discovery array. BigInt accumulation then verified a strict unit-box contradiction in all fifty-seven explicit charts. The smallest strict integer gap is \(1{,}233{,}714\).

The standalone driver reads the adjacent sparse data,

\[
\texttt{node verify\_five\_active\_moment\_extension.mjs}.
\]

Its semantic verifier was replayed in the isolated JavaScript runtime while the native workspace was offline. The receipt records exact source and data provenance and the resulting chart coverage. Kernel verification of the numerical chart combinations remains pending.

The receiving-both pattern still has fifty-three complete families requiring further work. This count retains every partially covered family. The duplicate-neighbourhood pattern and the unrestricted square-cover inequality also remain open.
