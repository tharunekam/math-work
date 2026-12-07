# Fixed off-diagonal entries of Paley(17)

The adjacency indicator, including its exact value 1 on an edge, is prescribed at every off-diagonal entry. The diagonal entries are arbitrary elements of the chosen field.

* For every omitted vertex the remaining graph contains the translated integral 8-by-8 cross-minor with determinant −1. Every diagonal completion therefore has rank at least eight.
* Any completion of rank at most eight is determined off that minor by Schur interpolation. At the omitted vertex the product of its border row, the explicit integer inverse and its border column is four. Translation forces every diagonal entry of that completion to equal four in the field.
* With diagonal four, the interpolation for row 8 and column 5 at puncture 10 predicts four, whereas the actual off-diagonal entry is zero. The corresponding 9-by-9 minor has determinant 4. Thus in any field with 2 ≠ 0 every fixed-off-diagonal completion has rank at least nine.
* Let z satisfy z²=z+4. RamseyPaleyQuadraticCertificate.lean contains an explicit 17-by-9 and 9-by-17 factorization of 8(A+zI), with arithmetic in ℤ[z]/(z²−z−4). All 289 coefficient pairs were checked directly. Whenever 2 ≠ 0, division by eight proves that the constant-diagonal completion has rank at most nine. Over the reals take z=(1+√17)/2, giving an exact minimum of nine.
* Over the binary field the ordinary zero-diagonal adjacency matrix has rank eight. Schur interpolation forces zero on its diagonal, so this minimum completion is unique. A separate exhaustive binary calculation tested all 131,072 diagonal choices on 17 vertices and all 65,536 on the 16-vertex representative obtained by deleting vertex 10. Both have unique minimum eight at the zero diagonal.

The source files state the integral identities, matrix interpolation, scalar characteristic distinction and real sharpness. Their strict stock Lean gate is pending. The integral census and quadratic factorization have been independently evaluated arithmetically. Paley spectra and Smith forms have a classical literature, including Chandler, Sin and Xiang, *The Smith and critical groups of Paley graphs*. This packet concerns the fixed 0/1 off-diagonal matrix completion problem. It makes no originality claim.

https://people.clas.ufl.edu/sin/files/paley4.pdf
