# A strict fixed-cardinality comparison for a regular odd ring with a lattice core

December 6, 2026 — w57 generation 2 continuation. Written mathematics, not a pinned Lean certificate. The two quantitative packing inputs below are attributed to Mingyu Jeong's December 3 preprint, not newly proved here.

## Statement

Let \(m\ge7\) be odd and let \(Z\) be the vertices of a regular unit-side \(m\)-gon. Let \(A\supseteq Z\) be any finite unit-separated planar configuration with diameter exactly the ring diameter \(D\). For any translate of any full-rank unit-separated lattice \(\Lambda\), put
\[
q=|(A\setminus Z)\setminus \Lambda|,\qquad \kappa=\frac{\pi}{2\sqrt3}.
\]
Then
\[
|A|\le \kappa D^2+5\kappa+4000(D+1)^{2/3}+q.
\]
In particular, for all sufficiently large odd \(m\), if \(q\le 3D/1000\), there is an exactly \(|A|\)-point competitor with attained minimum distance one and diameter at most \(D-1/1000\). No triangle-free hypothesis is necessary. This covers all translates and orientations of a single lattice core, including varying lattices and a linear allowance of nonlattice exceptions. It is stronger than comparing only the deliberately underfilled ring examples in LOCAL-MINIMA.md and FREE-SITE-EXCHANGES.md.

## Ring confinement without assuming the ring is the convex hull

Center the ring at the origin. Write \(\theta=\pi/m\), \(R=1/(2\sin\theta)\), and \(D=2R\cos(\theta/2)\). Here \(R>1\). For any point \(x\in A\) of norm \(r>R\), a ring vertex has angular distance at most \(\theta\) from the direction opposite \(x\). Its squared distance to \(x\) is at least
\[
r^2+R^2+2rR\cos\theta > 2R^2(1+\cos\theta)=D^2,
\]
a contradiction. Thus \(r\le R\), even when the ring is not initially assumed to be the hull.

If \(x\notin Z\), a nearest angular ring vertex has angular difference at most \(\theta\) from \(x\) (any vertex works for \(x=0\)). Separation and \(r\le R\) imply
\[
1\le (R-r)^2+2rR(1-\cos\theta)
\le (R-r)^2+\frac1{4\cos^2(\theta/2)}.
\]
Consequently \(r\le R-b\), where
\[
b=\sqrt{1-\frac1{4\cos^2(\theta/2)}}.
\]
Write \(h=\sqrt3/2\). Since
\[
h^2-b^2=\tfrac14\tan^2(\theta/2)
\le \tfrac14\sin^2\theta=\frac1{16R^2},
\]
we have \(0\le h-b\le1/(16hR^2)<1/(8R^2)\). Also
\[
0\le4R^2-D^2=4R^2\sin^2(\theta/2)\le1.
\]
Thus \(2R\le D+1\). This provides a sharp inward clearance \(h-O(R^{-2})\) for every nonring site.

## Counting the lattice part and cancellation

Use Proposition 2.12, equation (6), of [Jeong, 2026](https://hexagonmath.org/pdf/2612.00324v1#page=9): a subset of a unit-separated full-rank planar lattice having diameter at most \(d\ge1\) has cardinality at most \(\kappa d^2+4000d^{2/3}\), uniformly over lattices. Translation does not change the assertion. For \(m\ge7\) the bound \(d=2(R-b)\) need not be at least one at the smallest \(m\); if \(d<1\), the separated lattice part has at most one point, and the same displayed numerical upper bound holds because \(R>1\), \(b\le h<0.9\), so \(d>0.2\) and \(4000d^{2/3}>1\).

All nonring sites in \(\Lambda\) lie in the disk of radius \(R-b\). Apply this upper bound and \(m\le2\pi R\), the latter following from \(\sin\theta\le\theta\). Thus
\[
\begin{aligned}
|A|&\le m+\kappa(2R-2b)^2+4000(2R)^{2/3}+q\\
&\le 4\kappa R^2+8\kappa(h-b)R+4\kappa b^2+4000(2R)^{2/3}+q\\
&\le \kappa D^2+5\kappa+4000(D+1)^{2/3}+q.
\end{aligned}
\]
The linear terms cancel because \(8\kappa h=2\pi\). The final inequality uses \(R>1\), \(4b^2\le3\), and \(4R^2-D^2\le1\). The cancellation is important: using only the leading density or an \(O(D)\) discrepancy of unspecified sign would not suffice.

## A strict competitor at the same integer cardinality

The boundary-modified disk construction in Jeong's Theorem 1, equation (8) ([page 13](https://hexagonmath.org/pdf/2612.00324v1#page=13)), gives a unit-separated set in a disk of diameter \(s\ge400000\) with at least
\[
\kappa s^2+\gamma s,\qquad \gamma=73/10000,
\]
sites. Take \(s=D-1/1000\) and compare this lower bound to the upper bound just proved. If \(q\le 3D/1000\), the difference is at least
\[
\left(\gamma-\frac{2\kappa}{1000}-\frac3{1000}\right)D
-4000(D+1)^{2/3}-5\kappa-\frac{\gamma}{1000}+\frac{\kappa}{10^6}.
\]
The coefficient of \(D\) is strictly positive: \(\kappa<1\) gives a lower bound \(23/10000\). This is positive for all sufficiently large \(D\), since the remaining variable term is \(O(D^{2/3})\). The disk therefore contains more than \(|A|\) sites. Select exactly \(|A|\) distinct sites and divide the coordinates by their attained minimum separation, which is at least one. The new diameter is at most \(s<D\). This is a global comparison, not a path deformation; none of the original ring positions is required to survive.

Equivalently, applying the same construction for every \(s<D\) sufficiently close to \(D>400000\) and taking the limit yields, for a true optimizer,
\[
|A|\ge1+\kappa D^2+\gamma D.
\]
Subtracting the ring upper bound forces
\[
q\ge\gamma D-4000(D+1)^{2/3}+1-5\kappa.
\]
Every sufficiently large optimizer with a regular unit ring of full diameter must therefore have a positive linear number of *nonring* sites outside **each** single unit-separated lattice. This is different from merely having off-lattice shell sites.

## Verification boundary and remaining gap

The algebra and ring clearance are new written deductions here. The uniform lattice discrepancy bound and the positive disk surplus are external stated results of the preprint, inspected at equations (6) and (8). The comparison has not been replayed in Lean 4.33.1. Do not treat it as a root solution or submit it to the canonical proof repository.

A ring may enclose several lattice grains or an arbitrary nonlattice core. The lattice-count step cannot be applied to the whole union, and the linear surplus from Oler's inequality for an unrestricted core has the wrong sign for this argument. Furthermore, a general triangle-free optimizer need not contain an exact regular ring. The remaining obligation is to control those unrestricted configurations at fixed cardinality, not simply to improve the angular spread or the leading packing density.

Source context: the Dec 6 handoff, UNIT-COMPONENT-TRANSLATIONS.md, GLOBAL-COMPARISON.md, and the archived verified connected diameter-chord theorem. This note neither changes the target nor claims another worker's problem.
