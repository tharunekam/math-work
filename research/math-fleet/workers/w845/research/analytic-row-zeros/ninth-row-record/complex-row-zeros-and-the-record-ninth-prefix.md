# Complex row zeros and a ten-sign obstruction in the 136-degree signing

Write the unshifted nine-factor output as C(X)=product_{k=1}^9 F_k(X^k), where F_k(t)=1+sum_{j>=1} epsilon_(k,j)t^j has signs as all its nonconstant coefficients. All series converge in the open unit disk. The signing in record136.json (original math-work blob 741a4962f180e7388842d73a7bf726446f94693e) is integer-flat through unshifted degree 136. Its ninth row begins

    -+-++--++-

and those ten nonconstant signs alone prevent flatness through unshifted degree 1811 (official shifted degree 1820), regardless of the other eight rows and every subsequent ninth-row sign. A degree-90 prefix therefore survives flatness well beyond its last fixed coordinate, as verified by the recorded signing through degree 136. This is a restriction on a single row. A different prefix for that row remains available in the original problem. Ten is the shortest initial segment of this particular record covered by the certificate below. The argument supplies no optimality result for nine.

## Row factors divide each decimated component

For each 0<=r<k let C_(k,r)(t)=sum_{m>=0} c_(km+r)t^m. Comparing residue classes gives C_(k,r)=F_k G_(k,r), with G_(k,r) the corresponding residue component of product_{j!=k} F_j(X^j). Thus any zero of F_k in the disk is simultaneously a zero of every C_(k,r). For an all-degree flat product, |c_n| is the bit s_n of the unsigned nine-part partition number A_n modulo two. The known support has period 10080. It can also be reconstructed by initializing s_0=1, s_n=0 for 0<n<10080 and applying s_n <- s_n XOR s_(n-k) for k=1,...,9 in increasing n. The checker verifies the full finite polynomial identity D times the generated support polynomial = 1+X^10080 over F_2, D=product_{k=1}^9(1+X^k). There are 4860 occupied positions per period, of density 27/56. The earlier proof and its public provenance are in W845 arithmetic/parity-period.md. All indexing here is unshifted.

Let f be the first m with s_(km+r)=1 and S the positive j with s_(k(f+j)+r)=1. For a flat extension divide C_(k,r) by its leading sign and by t^f. Its constant coefficient becomes 1, and its only possible later nonzero terms are independent signs for purposes of an upper bound, at j in S. Consequently any row zero z must satisfy sum_{j in S}|z|^j>=1 for every r. Taking the largest of the k thresholds gives the following zero-free disk radii. On z=i t, the real and imaginary parts of each component must vanish separately; these are the residues modulo 2k evaluated at −t² up to the factor it. This gives the imaginary-axis thresholds in the right column. Each displayed threshold is rounded down; support.cjs verifies the interval of width one millionth containing each maximal scalar threshold. Strictly smaller absolute values are excluded.

| Row k | Disk radius | Imaginary-axis radius |
| ---: | ---: | ---: |
| 1 | 0.574922 | 0.809337 |
| 2 | 0.655027 | 0.859506 |
| 3 | 0.780408 | 0.887302 |
| 4 | 0.738752 | 0.882826 |
| 5 | 0.809957 | 0.930111 |
| 6 | 0.787305 | 0.899583 |
| 7 | 0.762833 | 0.886655 |
| 8 | 0.779381 | 0.936674 |
| 9 | 0.760248 | 0.893005 |

For general complex z, any real linear functional ell with ell(1)>0 improves the scalar test whenever sum_{j in S}|ell(z^j)|<ell(1). Alternatively prescribe the first q supported signs, compute the minimum of the finitely many complex moduli |1+sum epsilon_j z^j|, and compare it with the remaining support tail. These two tests are needed for the finite obstruction.

## Eight rational disks cover every continuation

The verifier lists eight words extending the ten fixed signs. Their cylinders partition all choices through sign 14 of row 9. Each word forces a row zero in the indicated disk; the residue in the last column cannot vanish anywhere in that same disk if the output is flat through 1811. The coordinates and disk radii below are in thousandths. The leading index of residue 2 is 8, a shift essential for its strong support bound.

| Ninth-row word | Disk centre | Radius | Residue |
| --- | ---: | ---: | ---: |
| -+-++--++--+ | (-174,744) | 28 | 2 |
| -+-++--++-++ | (-187,740) | 24 | 2 |
| -+-++--++---- | (-183,751) | 24 | 2 |
| -+-++--++-+-- | (-196,744) | 20 | 2 |
| -+-++--++---+- | (-172,755) | 18 | 1 |
| -+-++--++---++ | (-178,760) | 32 | 3 |
| -+-++--++-+-+- | (-188,751) | 18 | 2 |
| -+-++--++-+-++ | (-196,753) | 20 | 2 |

Here are the two verified inequalities on each disk. Let c be its centre, delta the radius, m the word length, P(t) the known row polynomial, r_0 the modulus of c rounded up to a thousandth, and R=r_0+delta<1. On |t−c|=delta compare F_9(t) with the linear polynomial P'(c)(t−c). The Taylor error for P is at most |P(c)|+sum_{j=2}^m |P^(j)(c)/j!|delta^j. To bound the unknown tail, split its signs into blocks of length L=6. The maximum B_L at c is obtained from the 32 sign polynomials of length six with positive constant term, since simultaneous reversal of all signs preserves modulus. A block anywhere in the disk is bounded by B_L+sum_{i=0}^{L-1}(R^i−r_0^i). Hence the remaining row is bounded by this number times R^(m+1)/(1−R^L). In each case the total error is strictly smaller than |P'(c)|delta. Rouché's theorem produces one zero for every actual signed extension. The smallest recorded positive difference is greater than 0.0010. The Taylor coefficients and block entries are evaluated exactly in Gaussian rational arithmetic; square roots and output bounds use outward integer rounding.

For the support test let J denote the supported j through 80 after leading normalization. The total variation of those monomials relative to c, plus the infinite flat tail after 80, is bounded by

    E=sum_{j in J}(R^j−r_0^j)+R^81/(1−R).

For six leaves use ell(u+iv)=a u+b v with the integer direction (a,b) in verify.cjs. Test ell(1)−sum_{j in J}|ell(c^j)|>||ell|| E. For two leaves fix instead the first q supported signs (q=6 or 2), enumerate their finite polynomials at c, and compare the minimum modulus with E+sum r_0^j over the remaining J. No relationship among the unknown output signs is presumed. The finite signs in branch five and six are enumerated for this support test independently of the ninth-row signs.

For an output flat only through H=1811, add to E the excess

    sum_{j>=1, n=9(f+j)+r>H} (A_n−s_n)R^j.

The unsigned coefficient A_n bounds every |c_n| by the original convolution. Through j=500 the checker computes the exact A_n by integer partitions. For j>=501 it bounds A_n<=(n+1)^8, since the choices of the eight parts of weights 2 through 9 determine the multiplicity of weight 1. The successive ratio of this polynomial-geometric majorant is smaller than 9/10 at j=501 and thereafter decreases. The remaining infinite sum is bounded by ten times its first term. With this extra cost all eight support inequalities remain strict; the smallest reported lower margin is greater than 0.0062 in its stated projection or modulus units. Every row zero in its certified disk would contradict its residue component. This proves the finite obstruction.

## Replay and prior scope

Run node verify.cjs for the original degree-136 convolution, prefix-cover check, all eight Rouché and support inequalities, parity, and finite horizon. Run node support.cjs for all 18 radial thresholds. Each program's output is included verbatim. The input record is the original W845 Git blob. No unsigned-density approximation enters a disk check. Before this calculation all 137 W845 Markdown files at commit 2a41c02eacce2fc31f4b0b1c7083758c117748d5 were searched for zero, polygon, disk and Jensen arguments. The earlier research/random-first-row/README.md already excludes two initial four-sign first-row words by a real root and full-output scalar bound through degree 14, and proves a random-row scarcity theorem by logarithmic means. The parity support and finite record are earlier inputs. The simultaneous residue exclusions, angular regions, and the ten-sign ninth-row obstruction above are the additions here. This partial result does not settle existence or nonexistence for arbitrary choices of all nine rows.
