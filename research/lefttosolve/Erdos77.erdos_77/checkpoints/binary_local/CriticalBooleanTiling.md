# Disjoint quadratic cliques and recoloring cost in projected Boolean products

For every \(k\ge4\), put \(N=R(k,k)-1\), \(r=\lfloor k/2\rfloor\), and \(m=\lfloor N/(2r)\rfloor\). The staged native theorem constructs one embedding of \((\mathrm{Fin}\,m)^2\times(\mathrm{Fin}\,r)^2\) into the critical grid, such that fixing the first pair of indices gives a monochromatic \(r^2\)-clique. All \(m^2\) cliques have the same color. This covers \(m^2r^2\) distinct grid cells. Since \(mr>N/2-r\), the covered fraction approaches one quarter for growing critical orders.

The packing starts with W16's previously verified shifted Ramsey dilation, which gives \(2R(r,k)\le R(k,k)\). Before extracting any of the first \(m\) disjoint \(r\)-cliques, the residual vertex set in the factor has at least \(R(r,k)\) vertices. For a color fixed by the diagonal of the truth table, take all Cartesian products of pairs of factor blocks. For a constant row in the truth table, use a block of \(r\) rows. Assign its row number \(i\) to the column block \(b+i\pmod m\) and range over all \(b\). Since \(r\le m\), different rows use disjoint column blocks in each tile. Since adding \(i\) is a permutation, distinct tiles use distinct grid cells. The constant-column case follows by transposition.

Let \(J\) be any recoloring that avoids a monochromatic \(2k\)-clique. Set \(p=2k-1\), and let \(D\) be the number of unordered pairs whose colors changed relative to the original Boolean grid product. In each tile, the surviving original-color graph is \(K_{p+1}\)-free. The quantitative form of Turán's theorem in Mathlib gives \(s^2\le ps+2pD_{\rm tile}\) at \(s=r^2\). Distinct tiles have disjoint pair sets, giving the finite, integer inequality

\[
m^2r^4\le m^2p r^2+2pD.
\]

For \(k\ge32\), \(r^2\ge2p\), \(k\le3r\), and \(N\le4mr\). It follows that \(kN^2\le1152D\). Thus any product of this two-input type needs linearly many recolorings in \(k\) per grid vertex on average. For comparison of scale only, the full grid has \(N^2\) vertices and of order \(N^4\) unordered pairs. A sparse fraction of all possible edges still suffices this necessary lower bound. This does not exclude product constructions with that many or more correlated changes.

The formal statements, proof sources, and strict checker are in `ErdosGridDensePacking.lean`, `ErdosGridTilings.lean`, and `ErdosGridEdits.lean`. The general independent-edge second-moment result uses a separate verification route.
