# Sharp high-pair codegrees for ordinary integer \(B_3\) sets

Take four disjoint finite colour classes in a \(B_3\) subset of the integers. Let \(d\ne0\) be the difference of two labels in the mixed old pair-sum set, and let \(Q=H_1+H_2\) for the other colours. If the high class sizes are \(m\le M\), the largest possible value of \(R=|Q\cap(Q+d)|\) is zero for \(m=1\), exactly \(m-1\) for \(2\le m=M\), and exactly \(m\) for \(2\le m<M\).

Each match uses one distinct site from each high class in each of its two positions by *TwoOldRankFourSumExpansion.md*. No matching representation has a site shared on its two sides. This proves the assertions for \(m=1\) and gives \(R\le m\) in general. Summing the displacements of all \(R\) matches, and subtracting each complete high class from itself, gives
\[
 R|d| \le (|H_1|-R)\operatorname{diam}(H_1)
             + (|H_2|-R)\operatorname{diam}(H_2).
\]
In particular two complete classes cannot attain \(R=m=M\). A more detailed bound replaces each diameter term by the sum of the largest \(\min(R,|H_i|-R)\) sites minus the sum of the smallest equally many sites of that class.

## Actual \(B_3\) examples

Fix \(m\ge2\). In a free abelian group start with independent vertices \(O_1,O_2,O_3,O_4\), a marker \(S\), and independent symbols \(X_0,\ldots,X_{m-1}\). Put \(d=O_1+O_2-O_3-O_4\). Give \(O_1,O_3\) the first old colour and \(O_2,O_4\) the second. The positive high sites are
\[
            A_i=X_i,\qquad B_j=S+jd-X_{j\bmod m}.
\]
Here \(0\le i<m\), and use either \(0\le j<m\) for equal high sizes or \(0\le j\le m\) for sizes \(m,m+1\). Enlarging the larger class further is achieved by adding independent symbols.

To check triple uniqueness, consider the signed differences of multiplicities in two equal triples. Projecting to the marker gives net total zero among \(B\)-sites. For each index \(i\bmod m\), the signed change \(t_i\) of \(A_i\) equals the combined signed change of its \(B\)-sites, by the \(X_i\)-coordinate. Thus \(\sum t_i=0\). If some \(t_i\ne0\), then the total positive part of \(t\) is exactly one: the positive high terms already occupy at least twice that many slots in a triple. Likewise the negative part is one, at a different index \(i'\). The residual high displacement is \(z d\) with \(z\equiv i-i'\pmod m\); it is nonzero. After the required pairs of high sites there is at most one old vertex per side. A nonzero multiple of \(d\) has total positive old-coordinate multiplicity at least two, so these old vertices cannot cancel it.

If every \(t_i=0\), the only possible high change is an exchange between \(B_0\) and \(B_m\) at the repeated residue, and hence a displacement \(zm d\). For \(z\ne0\) there is a high vertex on each side, so at most two old vertices on each side; they cannot cancel a vector with positive old-coordinate multiplicity \(2m|z|\ge4\). Thus \(z=0\); all high multiplicities and then all independent old multiplicities agree. Additional independent high symbols cancel separately. This proves \(B_3\), allowing repeated vertices within triples.

Since \(A_{j\bmod m}+B_j=S+jd\), the high pair cloud contains a progression with \(m\) labels in the equal-size case and \(m+1\) in the unequal-size case. The progression supplies all the matches required for sharpness.

For any fixed row, replace independent basis vectors by distinct integer powers of a sufficiently large base. Equality of two triple sums lifts back to exact equality in the free group: a nonzero coefficient in the lowest differing base position cannot be divisible by the base when all coefficients have smaller absolute value. A common translation then makes every site nonnegative without changing triple uniqueness or displacement multiplicity. The script *verify_sharp_rainbow_codegree.py* checks 116 of these nonnegative integer rows exhaustively, through \(m=30\). This realizes the finite codegree obstruction without any critical-growth assumption.
