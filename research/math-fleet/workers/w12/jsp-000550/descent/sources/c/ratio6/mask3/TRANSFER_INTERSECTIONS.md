# Which of the four constructed classes transfer

Use the cohomology coordinates and proved unramified twist equalities in CLASS3_UNRAMIFIED.md. Inside the explicitly independent four-dimensional space
\(U=\langle b,h_0,h_{40},h_{43}\rangle\), the exact intersections are
\[
U\cap\mathrm{Sel}_2(E_0)=U\cap\mathrm{Sel}_2(E_3)=\langle b,h_0\rangle,\qquad
U\cap\mathrm{Sel}_2(E_{40})=U\cap\mathrm{Sel}_2(E_{43})=\langle b,h_{40},h_{43}\rangle .
\]
These identities concern the constructed subspace. Further Selmer classes in the ambient cohomology remain possible.

For a point \(H=(u,v)\) on a model \(E:Y^2=X^3+AX^2+DX+F\), the line of slope \(s\) through \(-H\) cuts out residual abscissas whose quadratic discriminant is
\[
d_H(s)=s^4-2(A+3u)s^2-8vs+(A+u)^2-4(D+Au+u^2).
\]
The compactification of \(\chi w^2=d_H(s)\) parametrizes unordered pairs \(R,\sigma R\) of sum \(H\) over the quadratic character \(\chi\). Descent on the untwisted curve is \(R\mapsto H-R\); the map \(R\mapsto 2R-H\) to the quadratic twist has covering class \(\kappa_E(H)\) under the common 2-torsion identification. The fiber at infinity is included below. Thus local membership in the target Kummer image is equivalent to local solubility of this projective quartic. At seven, class 3 splits everywhere, so the same local character representative ch6[3] switches between either member of the 0/3 pair and either member of the 40/43 pair.

| Source class | Place above seven (PARI order) | Quartic point | Disks visited |
|---|---:|---|---:|
| \(h_0\) | 2 | No | 16 |
| \(h_{40}\) | 2 | No | 16 |
| \(h_{43}\) | 2 | Yes | 3 |
| \(h_{43}\) | 4 | No | 100 |

For each native completion the program chooses a uniformizer and enumerates the full residue field by the integral basis. It covers the projective line by the two integral affine charts. The initial change of scale and the chart switch multiply the quartic value by fourth powers. On a residue disk the square test on the constant term gives a point when it succeeds. If its valuation is strictly less than the valuation of each nonconstant coefficient, all values differ from it by a principal unit, which is a square at seven. A nonsquare constant then excludes the entire disk. Otherwise the algorithm subdivides into every residue class, tracking an unresolved state separately. Every displayed assertion requires a resolved answer.

Membership is linear. At place 2 the two source classes \(h_{40}, h_{43}\) have different membership, so any coefficient of \(h_{40}\) must vanish for transfer to the 0/3 pair. At place 4 the remaining class \(h_{43}\) fails. In the opposite direction the known three independent members leave at most the one candidate \(h_0\), which fails at place 2.

Replay from this directory using PARI/GP 2.17.2. Require zero exit status, empty stderr and exact stdout agreement.

    sha256sum -c TRANSFER_SHA256SUMS
    gp -fq -s 512M ../../next-ratio/fields.gp ../pair.gp anchor_basis.gp mask3sel.gp transfer7.gp > /tmp/c6-transfer7.txt
    cmp /tmp/c6-transfer7.txt transfer7.txt
