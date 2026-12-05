# Dense balanced pressure in a right-hand rectangle and along the natural circle

For the size-k matching on the 2k-by-2k board, put v=2u. The limiting pressure germ has a single-valued analytic continuation to a neighborhood of the rectangle
\[
            0\leq\Re v\leq5/8,\qquad |\Im v|\leq2.
\]
At every point of that rectangle the pressure profile is the unique solution with normalized supremum norm at most four. This uniqueness also identifies any fixed point returned by the older preconditioned enclosure with norm below four. In addition, the pressure germ continues along the upper natural circle from 2i to \((2176+1470i)/1313\), and along the conjugate arc. The circular arc assertion concerns continuation along the path. These pressure assertions alone do not control zeros of the finite-board transform.

## A fixed-point map with the true denominator

Use the fixed-interval equation of DENSE_LIMIT_INTEGRAL_EQUATION.md. Put \(x\in[0,1/2],\ s=1/2-x,\ X=1-x,\ a=1/2+x,\ w=xs,\ y=x+wq,\ Y=a+wq\). Write \(R\) for averaging a function on \([x,1/2]\) and \(L\) for averaging on \([0,x]\). Define
\[
 A=R(1/Y),\qquad B=L(1/X-wq/X^2),\qquad d=1-vsA/X .
\]
Then the two functions in that equation are \(f=sA\) and \(g=x(B+sq/X)\). On the nonvanishing domain of \(Y,d\), the equation \(y=x+vfg\) is equivalent to
\[
      q=\mathcal T_v(q)=vAB/d.                                      \tag{1}
\]
In particular the new denominator is \(d=E/X\), where \(E=X-vf\) is the pressure field. The derivative applied to \(h\) is
\[
 -\frac{vB}{d^2}\,R(wh/Y^2)
 -\frac{vA}{d}\,L(wh/X^2).                                         \tag{2}
\]
This identity accounts for the derivative of the denominator. Both \(R,L\) act on bounded measurable functions. Values at individual spatial endpoints can be defined by limits for a fixed point. Its \(y=x+wq\) extends continuously there, and (1) makes \(q\) continuous in the interior.

Partition the spatial interval into equal dyadic cells. On cell i use an arbitrary trial constant \(Q_i\) and an arbitrary positive weight \(b_i\). The trial norm is \(\|h\|_b=\sup_{i,x\in i}|h(x)|/b_i\), understood essentially if bounded measurable profiles are identified almost everywhere. For a ball of trial radius \(r\), enclosure of every quantity in (2) gives the bound
\[
 \lambda=\max_i\frac1{b_i}\sup_{x\in i}\left\{
 \frac{|vB|}{|d|^2}R(wb/|Y|^2)+\frac{|vA|}{|d|}L(wb/X^2)\right\}.
\]
The checker first bounds the normalized residual \(\epsilon=\|\mathcal T_v(Q)-Q\|_b\) at the trial, then encloses the derivative on the ball. If \(\lambda<1\) and \(\delta=\epsilon/(1-\lambda)<r\), the ball is invariant and its unique solution satisfies \(\|q_*-Q\|_b\le\delta\). The sharper inequality \(1.5\delta<r\) is used in the certificate. The uniform contraction yields holomorphic dependence on v throughout each parameter disk, including a small neighborhood of its closed boundary by the strict bounds. This is an analytic contraction in a complex Banach space.

## Global uniqueness and local existence on the rectangle

Use the top half, partitioned into 20 by 64 closed squares of side 1/32. For each square take the disk with the same center and radius 1/32, which strictly contains the square. Use 256 spatial cells. On this spectral disk, (2) on the single global ball \(Q=0,b=1,r=4\) has norm strictly below 0.815, uniformly over all squares. The enclosure excludes zero from both denominators throughout that global ball. The mean-value inequality on this convex profile ball therefore gives uniqueness among its fixed points, whether or not the full ball maps into itself.

On each spectral disk the local residual and derivative check gives existence; every solution so obtained has \(\max_i(|Q_i|+\delta b_i)<3.299\). Thus all local branches agree on overlaps, and agree with the older pressure branch on the imaginary diameter wherever both are defined. Indeed the fixed-interval equation is algebraically equivalent to the older preconditioned equation there, whose reference denominator does not vanish on the imaginary axis. The older solution has norm below four, and the new denominator is nonzero on that entire ball. Conjugation gives the lower half. The union provides an open neighborhood of the rectangle. On the rectangle \(|E|>0.49729\) and \(|Y|>0.49785\); in particular both \(1/(2YE)\) and the pressure derivative \(2\int f/E\) are holomorphic. Integrating the latter on a convex small thickening, and matching the known germ at zero, proves the pressure assertion. The supremum of the local contraction bounds is below 0.341.

## Continuation along the circle

Use the rational parametrization
\[
      v(t)=\frac{4t+2i(1-t^2)}{1+t^2},\qquad 0\le t\le17/32.
\]
It has \(|v'(t)|=4/(1+t^2)\). Partition this interval into 1088 intervals of width 1/2048. The whole arc of each cell is enclosed by the disk of radius 2/2048 about the midpoint image, with a rounding guard on the center. Use 2048 spatial cells. Apply the local test above for every disk. The first solution at \(t=0\) has norm below four and is thereby identified with the old branch at 2i. For each subsequent cell, the solution in the preceding disk at the common parameter endpoint lies strictly inside the new uniqueness ball, by the directed check
\[
 \max_i (|Q_i^{\rm old}-Q_i^{\rm new}|+\delta_{\rm old} b_i^{\rm old})/b_i^{\rm new}<r_{\rm new}.
\]
Therefore the local branches agree in a neighborhood of that endpoint, since the old solution stays inside the new uniqueness ball there. Nonvanishing of \(Y,E\) permits continuation of the derivative and its local primitive along the arc. This statement does not infer a single-valued branch on the enclosed circular sector from arc data alone.

## Reproduction and enclosures

Build and run the single accompanying source.

~~~sh
g++ -std=c++17 -O3 -ffp-contract=off -fno-fast-math dense_right_pressure_cert.cpp -o dense_right_pressure_cert
./dense_right_pressure_cert rect 256 32 20
./dense_right_pressure_cert 2048 2048 1088
~~~

All integral enclosures apply to continuous spatial cells, including partial endpoint cells. For either directional average, add full-cell disks and divide by the number of full cells; then take the disk containing the convex hull of the preceding and following full-cell average disks. To verify this on a partially integrated cell, fix its partial-cell average (which belongs to the same integrand enclosure as the full cell) and continuously vary the included length from zero to the cell length. The resulting average is a convex combination of those two endpoint enclosures. For the first directional cell the integrand disk suffices. For a nonnegative derivative majorant use the larger endpoint upper bound in this convex-hull rule.

The certificate uses the guarded binary64 addition, multiplication, division, square root, complex disk operations and continuous-cell averages of the physical left certificate (immutable source b6219bdb858f3e78f1e15a0834672c62f004ec8e). No transcendental bound is used. The normalized derivative and residual estimates use only positive operations on outward bounds, explicit lower bounds on the squared denominators, and the same guard of \(4\cdot10^{-14}(1+|z|)\); each evaluation between guards has fewer than 30 operations. The computation checks nearest rounding, binary64, absence of invalid operations, overflow and division by zero, and finiteness of the output bounds. The midpoint iteration producing trial profiles and weights merely selects numerical constants; its estimates never enter the proof. The selected weights are explicitly checked finite and at least one.
