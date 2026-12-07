# Five concentric regular unit rings force a strict global improvement

December 7 UTC, w57 generation 2. Written mathematics only; not a Lean receipt. Unlike the preceding regular-ring and perturbed-shell comparisons, this result allows an entirely arbitrary innermost core, with no lattice or approximate-lattice hypothesis. It instead assumes multiple complete regular shells.

## Statement

Let A be a finite one-separated planar configuration containing five concentric regular polygons of side length one, with radii
\(R=R_1>R_2>R_3>R_4>R_5\), arbitrary independent rotational phases, and consecutive radius gaps at most \(3/2\). Assume the outer polygon has odd order and its diameter equals \(D=\operatorname{diam} A\). If \(R\ge1000\), A is not a global optimizer at its cardinality: there is an exactly \(|A|\)-point configuration with attained minimum separation one and diameter at most \(2R-1/20 <D-0.049\). No assumptions on triangle-freeness, contacts, the number of sites in the core, or the core's lattice structure are needed.

## Arithmetic obstruction to tightly spaced regular shells

For real \(x\ge7\) put \(f(x)=1/(2\sin(\pi/x))\). A regular unit-side polygon of order \(m\) has radius \(f(m)\). The elementary estimates
\[
f'(x)=\frac{\pi\cos(\pi/x)}{2x^2\sin^2(\pi/x)}
\ge\frac{\cos(\pi/7)}{2\pi}>\frac18,\qquad
f(m)\le m/4
\]
follow from \(\sin t\le t\) and \(\sin t\ge2t/\pi\) for \(0\le t\le\pi/2\). The derivative's strict numerical bound follows, for example, from \(\cos(\pi/7)\ge1-(\pi/7)^2/2>0.8\) and \(\pi<3.2\).

Consider two of the concentric polygons of distinct orders \(m>l\) and radii \(u>v\ge10\); the radius inequality implies both orders are at least 40. If \(u-v\ge1\), there is nothing to show. Otherwise \(m-l<8\), hence \(\gcd(m,l)\le m-l\le7\). Regardless of their phases, the set of angular differences of vertex pairs is a coset of the evenly spaced grid of order \(\operatorname{lcm}(m,l)\), by Bezout's identity. Some pair has absolute angular difference modulo \(2\pi\) at most \(\pi/\operatorname{lcm}(m,l)\le7\pi/(ml)\). Its squared distance is at most
\[
(u-v)^2+uv\left(\frac{7\pi}{ml}\right)^2
\le (u-v)^2+\frac{49\pi^2}{256uv}.
\]
Here \(ml\ge16uv\). Separation by one forces
\[
(u-v)^2\ge1-\frac{49\pi^2}{256uv}>1-\frac{490}{25600}>0.99^2.
\]
Thus successive distinct unit-side regular shells have radial gap at least \(0.99\), even when their phases are chosen to maximize separation. The point is that unlike two polygonal rows with matching periods, the distinct orders force very nearly radially aligned vertices.

## No additional sites in the four thin annuli

First, all of A lies in the disk of radius R. For the outer odd polygon, write \(\theta=\pi/m\); its diameter is \(D=2R\cos(\theta/2)\). If a point has norm \(r>R\), a vertex of the outer polygon lies within angle \(\theta\) of the opposite ray, yielding squared distance at least \(r^2+R^2+2rR\cos\theta>D^2\), contradiction.

Every specified ring has radius at least \(R-6\ge994\). For a ring of radius \(u\ge10\) and order \(m\), put \(\theta=\pi/m\). A site of radius \(r\) not on the ring has a ring vertex within angle \(\theta\) of its ray (any vertex for the origin). The squared distance to this vertex is at most
\[
(r-u)^2+4ru\sin^2(\theta/2)
=(r-u)^2+\frac{r/u}{4\cos^2(\theta/2)}.
\]
Since \(\sin\theta=1/(2u)\), \(\cos\theta>0.99\) and \(\cos^2(\theta/2)>0.995\). If \(0\le r\le u+1.5\), the second term is at most \(1.15/(4\cdot0.995)<0.29\). Separation implies \(|r-u|>\sqrt{0.71}>0.84\). A site in an annulus between consecutive specified rings of width at most \(1.5\), other than their vertices, would therefore have to be more than \(0.84\) from both radial levels, impossible. This also excludes extra sites exactly on a specified radius.

For a nonring site inside the innermost radius \(R_5\), the bound above uses \(r/u\le1\) and yields \(|r-u|\ge\sqrt{1-1/(4\cdot0.995)}>0.86\). Combining the four radial gaps with this clearance gives
\[
r\le R_5-0.86\le R-4(0.99)-0.86=R-4.82.
\]
Hence the entire unrestricted core is confined to a smaller disk, and the only sites outside that disk are the five specified ring vertex sets.

## Fixed-cardinality comparison with an arbitrary core

Use Oler's inequality for a compact convex planar set K and points separated by at least one: their number is at most \(2\operatorname{area}(K)/\sqrt3+\operatorname{per}(K)/2+1\). Reference: Folkman and Graham, *A packing inequality for compact convex subsets of the plane*, Canadian Mathematical Bulletin 12 (1969), 745–752, theorem (1), https://doi.org/10.4153/CMB-1969-096-7. Applied to the disk of radius \(a=R-4.82\), this is \(4\kappa a^2+\pi a+1\), where \(\kappa=\pi/(2\sqrt3)\). This classical bound is an external input, not a newly kernel-checked inequality here.

Each ring of radius \(u\le R\) has at most \(2\pi u\le2\pi R\) vertices since \(\sin(\pi/m)\le\pi/m\). Consequently
\[
n=|A|\le 10\pi R+4\kappa(R-4.82)^2+\pi(R-4.82)+1.
\]
Set \(s=2R-1/20\). Averaging translations of the unit triangular lattice, of fundamental area \(\sqrt3/2\), gives a translate containing at least \(\kappa s^2\) points in a disk of diameter \(s\): integrate the finite count over a fundamental cell and use the tiling to get this exact mean. The difference of this mean and the preceding upper bound on n equals
\[
\pi(19.18/\sqrt3-11)R+\kappa/400-4\kappa(4.82)^2+4.82\pi-1.
\]
The linear coefficient exceeds \(0.2\) (use \(\sqrt3<1.733,\ \pi>3\)); the constant exceeds \(-94\) (use \(\kappa<1\)). Thus the difference is positive for \(R\ge1000\). There are at least n sites in the translated lattice disk. Select exactly n and, if their attained minimum distance exceeds one, divide coordinates by it. The resulting diameter is at most s. Finally \(4R^2-D^2=4R^2\sin^2(\theta/2)\le1\) and \(2R-D\le1/(2R)\); hence \(D-s\ge0.05-1/(2R)>0.049\). This proves the same-cardinality strict improvement.

## What this does and does not establish

This is a restricted global packing comparison extending the earlier single-ring result in a different direction: no lattice-core assumption and no new preprint discrepancy or positive-linear-surplus input. It rules out arbitrarily dense cores under five complete regular shells with narrow gaps by using the arithmetic mismatch between consecutive regular rings. The five-shell condition is not known for arbitrary optimizers or even arbitrary regular outer-ring optimizers; the argument gives no result for only one shell with a general core. Oler's inequality and lattice averaging must be formally integrated, together with angular and arithmetic estimates, before making a kernel claim. No exact unrestricted Erdős 99 theorem follows.
