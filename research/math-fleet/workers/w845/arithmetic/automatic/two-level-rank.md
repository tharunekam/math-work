# Separating the first and second digit levels

This refines short-translate-minors.md. Write T=10080, let p be partition parity, and suppose g=gcd(b,T) is 4, 6 or 8. For b²≥T the second-level b-kernel already spans all sequences of period L=T/gcd(b²,T). Indeed gcd(b²,T) is respectively 16, 36, 32, and the projected Fourier support sizes at these dilations are the full periods L=630,280,315 by the exact order calculation in automatic-fourier-rank.json.

The first-level kernel rows are p(bn+j) for j<b. Rescaling the column indices by b/g is a permutation modulo T/g and preserves the subspace of L-periodic sequences. Thus we can work with rows p(gn+j) and compute the rank contributed modulo that subspace by applying the difference x(n)↦x(n)−x(n+L). The original p itself is independent of both levels because its least period is T, whereas all positive-level kernel elements have period dividing T/g.

The integer difference matrices have the following independently checked minors modulo 11. The listed rank gives the number of additional rational dimensions.

| g | L | j below | minor dimension | determinant mod 11 |
|---|---:|---:|---:|---:|
| 4 | 630 | 405 | 405 | 6 |
| 6 | 280 | 1423 | 755 | 4 |
| 8 | 315 | 1020 | 720 | 6 |

In each row, 1+L+minor dimension is exactly 1036. If b reaches the displayed j bound, then b²≥T and rank_b(p)≥1036. The symmetric-square bound rules out any flat signed product whose b-kernel has dimension at most 45. In particular it rules out stationary independent digits in all these bases. For g=4 with b²≥T, 1+630+b is also an upper bound, since there are b first-level rows and all further levels belong to the 630-periodic space. Thus no dimension argument of this specific kind can cross 1035 for b≤404 in that class.

The supplied creator constructs the selected minors by packed modular arithmetic, and the checker independently forms their entries from p and performs ordinary scalar Gaussian elimination. The rank lower bounds only need their nonsingularity.
