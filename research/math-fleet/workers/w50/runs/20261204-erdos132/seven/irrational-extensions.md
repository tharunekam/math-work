# Small four-anchor tables at the irrational ratios

The remaining three irrational anchor orbits admit a direct test on four-letter codes. For the golden-ratio orbit, no possible third squared distance allows three different codes in the first place. For either orbit at 2+√3, it suffices to test subsets of three among four codes at just one value of the diameter.

The code alphabet 0,1,2 denotes squared lengths 1,x,y respectively. Translate anchor 0 to the origin and use anchors 1 and 2 as a basis. The nonzero Gram determinant is checked for each representative. The code's first three letters determine the prospective point through the coordinates in [the seven-site proof](seven-certificate.md). They give one norm equation in y. The fourth letter gives a second such equation, using the known coordinates of anchor 3. The [program](four_anchor_codes.py) takes the gcd of these two polynomials over ℚ(x). A code can occur only when the gcd vanishes. Codes with two identically zero equations must be retained for all parameter values.

| Anchor ratio and mask | Candidate codes when y is the diameter |
| --- | --- |
| 2+√3, mask 000011 | y=2x, codes 1012, 1102, 1121, 1211 |
| 2+√3, mask 001111 | y=2x, codes 0012, 0102, 1021, 1201 |
| (3+√5)/2, mask 001101 | Code 1100 is always allowed by the four individual anchor equations. At any fixed y it can coexist with at most one further code. |

For the first two rows the only other algebraic candidate is y=2, which is less than x and thus cannot be the diameter. The program tests all four triples per row at y=2x using exact pairwise squared distances. Each violates at least one required length. In the final row the five possible values or conjugate pairs for the extra code have distinct irreducible polynomials over ℚ(x). They cannot share a real root. Thus the third row needs no pairwise checks.

The [complete output](four-anchor-codes.txt) includes both admissible and inadmissible algebraic parameters. These three tables and the [single-edge ratio-three calculation](rhombus-extensions.md) are ordinary exact computations. The individual four-code equations, the gcd identities and the exhaustion of the branches still need to be linked in Lean.

The [certificate generator](code_certificates.py) turns the 243 code tests into rational polynomial identities. The [machine-readable witnesses](code-certificates.jsonl) use tuples [i,j,n,d] for the term (n/d)xⁱyʲ. For a record with kind bezout, let F and G be the two determinant-cleared norm residuals from the generator and let M=x²−mx+1. The record proves UF+VG=H+QM as an identity in ℚ[x,y]. Therefore a realization with M=F=G=0 must satisfy H=0. For the sole free record it instead supplies quotients proving F and G both divisible by M. All 243 identities were checked over the rational polynomial ring without evaluating at floating-point samples. [Reproduction receipt and SHA-256](code-certificates.txt).

The witnesses are ready to translate into Lean polynomial equalities. Their rational-identity check is separate from the Lean kernel checks. After the code restrictions are certified, it remains to show the possible nonfree golden-ratio polynomials have disjoint roots, to eliminate the four triples in each √3 mask, and to connect the code calculations to the upstream finite sets.
