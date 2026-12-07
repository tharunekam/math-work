# Balanced physical Mellin arc out to frequency .03870

On the balanced natural circle, let \(\sigma=(1-u)/(u-1/2)\). For all sufficiently large matching ranks the physical transform is nonzero on the arc \(.01004\le |\sigma|\le .03870\) and a common open neighborhood. Together with dense_right_capgrid_bridge.md and the all-angle first-pole cap this yields the connected punctured circular portion up to frequency .03870. The normalization, reflected pressure, analytic branch selection, scalar tilt and finite-rank transfer are those in the former bridge proof (immutable 589fb3bf13a01e491fd501b88ff03438380b3836).

For the enlarged arc, the exact lower conditional wedge is \(Y\ge2,\ |\Im y|\le Y-1.5,\ |\sigma|\le.04\), with physical conditional factor, holomorphic pressure and locally uniform finite-rank convergence. At \(Y\ge24\) in this wedge, \(|S(y)|\le1.04|y|+5.4\). These facts are proved in blob 0885e033eac25f09167533ce8c28251c70898c2a. Use the same parameter \(\rho=(h-1.3)e^{-h}\), now on \(4.375\le h\le6.1875\). The endpoint frequencies are between .0387085 and .0387086, and between .0100436 and .0100437, respectively, so the compact arc at the lower endpoint overlaps the preceding bridge. The checker uses the relaxed slope bound \(1.1|y|+8\). Its straight rays lie inside the new wedge since \(|\Im y|=Y-L\) after meeting the real line at \(L>2\). The central disk of radius .18 is separately tested to be in the wedge.

Here use \(a=1/8,\ r=.035,\ g=1-i,\ n=\sigma/\rho,\ b=\sigma e^{y_c}\). The root computation only needs \(S'\) on \(|w|\le r\), where \(w=y-y_c\). For curvature, each segment from \(y_k\) to \(y_c\pm ga\) can be parameterized by
\[
 w=\pm ga\theta+(1-\theta)(y_k-y_c),\qquad 0\le\theta\le1.
\]
For each of four equal closed bins \(j/4\le\theta\le(j+1)/4\) and each sign, expand the disk for the first term by \((1-j/4)r\), obtaining eight tubes overall. On each the physical branch and its derivative directly enclose \(H=e^{-w}(S-S')/b\), the normalized limiting curvature. The verified lower bound for any chord orientation is
\[
 \tfrac12\Re(g^2nH)-\frac{2r}{|g|a}|H|>0 .
\]
All the remaining root, initial-action, directional-sign and tail checks are exactly those in the previous bridge. Compactness and strictness transfer the descent to the finite physical integrals and neighboring parameters. Conjugation supplies the opposite sign.

Compile dense_right_capgrid_lower.cpp with the same three dependencies and flags as dense_right_capgrid_saddle.cpp. Six commands checked 116 closed spectral cells and every scalar ray within each cell.

~~~
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_capgrid_lower.cpp -o dense_right_capgrid_lower
./dense_right_capgrid_lower 512 4.375 4.5 8
./dense_right_capgrid_lower 512 4.5 4.6875 12
./dense_right_capgrid_lower 512 4.6875 5 20
./dense_right_capgrid_lower 512 5 5.375 24
./dense_right_capgrid_lower 512 5.375 5.75 24
./dense_right_capgrid_lower 512 5.75 6.1875 28
~~~

Each command exited zero. Minimum margins for the Rouché comparison, rotated Hessian, finite rays, initial action and infinite ray exceeded .0188191, .1530512, .00080016, 2.45544 and .9702650, respectively.
