# Finite subcertificate for the positive torsion census

For each of the 187 admissible triples (a,b,x), this certificate checks the four univariate integer equations in the last coefficient c. The equations come from substituting the abscissa of the double into the 3-division equation or one of the three half-root equations. The statement is about every natural c>b. Its only zeros are (a,b,c,x)=(1,4,9,1) in the order-six equation and (3,8,35,1) in the order-eight equation above the root −1/c.

Write A=abc, B=ab+ac+bc, C=a+b+c, F=Ax³+Bx²+Cx+1, N=A²x⁴−2ACx²−8Ax+C²−4B, and D=4AF. The polynomial for order six is

    3A²N⁴+4ABN³D+6ACN²D²+12AND³+(4B−C²)D⁴.

For each i in {a,b,c}, with remaining slopes j,k, the order-eight polynomial is AN²+2jkND+(j+k−i)D². Cert.lean builds these four integer polynomials from the formulas. The pruning condition uses h=abx−b−2a and keeps h≤0 or h²<16ab; the other input bound is b<100.

The arithmetic in Cert.lean independently constructs all 748 polynomials from the displayed formulas in the torsion census. The sixteen Chunk files give exact factorizations in the monomial basis. A nonlinear factor is accompanied by a modulus m, with the evaluations at all residues 0,...,m−1 nonzero modulo m. There are 1,286 such factor entries, and their moduli require 11,459 residue evaluations in all. The largest modulus is 47. Any root at an integer would give a root modulo m. Constant factors are nonzero. A linear factor is checked by divisibility, its sign above b, or its explicit exceptional root.

The certificate checks the entire product against the constructed polynomial by integer coefficient equality. Its proof of Horner evaluation modulo m, the linear-factor argument, and the root-of-a-product argument applies to every natural c. Cutoff.lean also derives a≤6 and x≤4 directly from the integer pruning inequality. The final theorem checks that the data cover exactly the 187 × 4 admissible cases.

The calculation uses no axiom relating external code to the Lean kernel. SymPy found the factors used as witnesses. Every equality, nonvanishing residue, and coverage claim is independently checked by ordinary Lean computation. The dimensional bound on a,b,x and the interpretation in the elliptic curve group belong to the preceding mathematical argument. The finite subcertificate does not formalize Mazur's classification or the rank-zero descent.

With Lean 4.33.1, run the following from this directory.

```sh
export LEAN_PATH=.
lean -o Cert.olean Cert.lean
lean -o Cutoff.olean Cutoff.lean
for f in Chunk??.lean; do lean -o "${f%.lean}.olean" "$f" || exit 1; done
lean Census.lean
```
