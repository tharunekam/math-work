# Strict comparison for perturbed circular shells and approximately lattice-supported interiors

**Written mathematics, December 7 UTC. Not Lean-verified.** This extends REGULAR-RING-LATTICE-CORE.md to nonregular shells and cores not necessarily containing a single exact lattice point. The only external packing inputs are the uniform lattice discrepancy bound and positive linear disk surplus quoted (with sources and constants) in that earlier note.

## Statement

Put \(\epsilon=10^{-5}\), \(h=\sqrt3/2\), and \(\kappa=\pi/(2\sqrt3)\). Let \(A\) be a finite one-separated planar set with diameter \(D\). Suppose there exist a center (translated to zero), \(R\ge10\), and a nonempty subset \(Z\subset A\) satisfying:

* All sites of \(A\) lie in the closed disk of radius \(R+\epsilon\).
* Each site of \(Z\) has radius in \([R-\epsilon,R+\epsilon]\). Every angular direction is within angle \((1+\epsilon)/(2R)\) of the direction of some site of \(Z\).
* Except for \(q\) sites of \(A\setminus Z\), each site of \(A\setminus Z\) is within Euclidean distance \(\epsilon\) of a site of a single translated full-rank one-separated planar lattice \(\Lambda\).

No exact ring contacts, regular spacing, angle equality, or core unit graph are assumed. Then
\[
 |A|\le \kappa D^2+50\epsilon D+9+4000(D+1)^{2/3}+q. \tag{1}
\]
In particular if \(q\le 3D/1000\), for all sufficiently large \(D\) there is an exactly \(|A|\)-point competitor of attained minimum separation one and diameter at most \(D-1/1000\). This excludes the entire indicated family from global optimality, not just triangle-free members. It also treats varying shell positions, lattice orientation, and perturbation vectors independently for each cardinality.

## Shell count and diameter lower bound

Write \(t=(1+\epsilon)/(2R)\). For successive angular shell sites of radii \(a,b\) and angular gap \(\alpha\ge0\) (including the wrap-around gap), the cosine rule gives
\[
1\le (a-b)^2+2ab(1-\cos\alpha)
 \le 4\epsilon^2+(R+\epsilon)^2\alpha^2.
\]
The right-hand estimate uses \(2(1-\cos\alpha)\le\alpha^2\), valid also when the gap exceeds \(\pi\). No two distinct shell sites share a ray since their radial difference would be at most \(2\epsilon<1\). There are at least two shell sites by the angular covering assumption. Summing the lower bounds on all gaps,
\[
 |Z|\le\frac{2\pi(R+\epsilon)}{\sqrt{1-4\epsilon^2}}
 \le 2\pi R+2\pi\epsilon R+1. \tag{2}
\]
Indeed \(1/\sqrt{1-4\epsilon^2}\le1+\epsilon\) at the fixed \(\epsilon\), and \(2\pi\epsilon(1+\epsilon)<1\).

Choose any shell site and a second shell site within angle \(t\) of its opposite ray. The projection of their difference onto the first site's outward radial direction is at least
\[
 2(R-\epsilon)-(R+\epsilon)t^2/2 \ge 2R-2\epsilon-1/R.
\]
The second inequality follows from \((1+\epsilon/R)(1+\epsilon)^2\le8\). Thus \(D\ge 2R-2\epsilon-1/R\ge R\), \(2R\le D+1\), and
\[
 4R^2\le D^2+8\epsilon R+4. \tag{3}
\]
For (3), if \(D\ge2R\) it is immediate; otherwise factor \(4R^2-D^2\) and bound \(2R+D\le4R\).

## Clearance of the core and injection into a lattice

Take \(x\in A\setminus Z\) of radius \(r\le R+\epsilon\) and choose a shell site of radius \(s\) within angle \(t\) of its ray (if \(r=0\) choose any shell site). Separation and the cosine rule imply
\[
 1\le(r-s)^2+rs\,t^2\le(r-s)^2+\tfrac14+2\epsilon .
\]
For the last bound use \((1+\epsilon/R)^2(1+\epsilon)^2\le1+8\epsilon\), which follows from \(R\ge10\) and the fixed \(\epsilon\). Hence
\[
 |r-s|\ge\sqrt{3/4-2\epsilon}\ge h-2\epsilon.
\]
The latter inequality follows by squaring, using \(4h-4\epsilon\ge2\). The possibility \(r\ge s+h-2\epsilon\) is excluded by \(r-s\le2\epsilon<h-2\epsilon\). Consequently every core site has radius at most \(R-h+3\epsilon\).

Assign each nonexceptional core site one lattice point within \(\epsilon\). The assignment is injective: two sites assigned to the same point would have mutual distance at most \(2\epsilon<1\). Its image lies in the concentric disk of radius \(R-h+4\epsilon\), with diameter at most \(d=2R-2h+8\epsilon\), where \(1\le d\le2R\).

Use the external uniform bound from Jeong's Proposition 2.12, equation (6), as in REGULAR-RING-LATTICE-CORE.md: any subset of a one-separated full-rank planar lattice of diameter at most \(d\ge1\) has at most \(\kappa d^2+4000d^{2/3}\) sites. The bound is applied to the lattice image, not to the perturbed sites themselves. It gives
\[
\begin{aligned}
 |A|&\le |Z|+\kappa (2R-2h+8\epsilon)^2+4000(2R)^{2/3}+q\\
 &\le 4\kappa R^2+(32\kappa+2\pi)\epsilon R+4+4000(2R)^{2/3}+q.
\end{aligned}
\]
Here the terms \(2\pi R\) and \(-8\kappa hR\) cancel exactly. The constant is bounded by \(1+\kappa(2h-8\epsilon)^2\le4\). Using (3), \(\kappa<1\), \(2\pi<7\), and \(R\le D\), we get (1); the constant \(9\) is deliberately rounded up.

## Exact fixed-cardinality comparison

The same external disk construction (Jeong, Theorem 1, equation (8), cited in the preceding ring note) gives a one-separated set in a disk of diameter \(s\ge400000\) with at least \(\kappa s^2+\gamma s\) sites, \(\gamma=73/10000\). At \(s=D-1/1000\), subtract (1) and use \(q\le3D/1000\). The difference is at least
\[
 (\gamma-2\kappa/1000-50\epsilon-3/1000)D
 -4000(D+1)^{2/3}-9-\gamma/1000+\kappa/10^6.
\]
The coefficient exceeds \(0.0018\) since \(\kappa<1\). For sufficiently large \(D\) this is positive, even after the sublinear discrepancy. Select exactly \(|A|\) sites in that disk packing; if their attained minimum distance exceeds one, divide coordinates by that minimum. Their diameter is at most \(D-1/1000\).

For a genuine optimizer, take the same comparison with \(s\uparrow D\) to obtain \(|A|\ge1+\kappa D^2+\gamma D\) whenever \(D>400000\): for each smaller \(s\ge400000\) the construction must have at most \(|A|-1\) sites. Thus any optimizer admitting such an angular shell must have, for **every** translated one-separated lattice,
\[
 q\ge(\gamma-50\epsilon)D-4000(D+1)^{2/3}-8.
\]
So even approximate support within the fixed positive tolerance forces a linear number of exceptions in the interior, not counting the shell.

## Scope and outstanding obligation

The two external estimates are used with precisely the scopes recorded in the regular-ring note: uniformity over one-separated planar lattices and a disk construction, respectively. This written deduction is not a new proof of either estimate; neither it nor the earlier comparison has a native Lean receipt. The approximate local lattice reconstruction in NEAR-PERFECT-PACKING-PROPOSAL does not supply the global single-lattice approximation or the angular shell hypothesis here. In particular the proof cannot be applied to general polycrystalline interiors by adding independent full disk counts for each grain. No diameter-shortening path through the original labeled placement is claimed. An exact global same-cardinality comparison for unrestricted optimizers, or an alternative exact-unit argument, remains necessary for Erdős 99.
