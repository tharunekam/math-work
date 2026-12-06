# Rare distances on finitely many concentric circles

Let \(A\) have \(n\ge2\) distinct planar sites. Suppose its noncentral sites belong to \(L\ge1\) distinct positive-radius circles about one common center. Allow the center itself as one additional site. Write \(K\) for the number of distinct positive distances, \(R\) for the number of distances occurring on at most \(n\) unordered pairs, and \(\mu(d)\) for this unordered multiplicity. Then

\[
R\ \ge\ \frac n2-16000\,L^{15}n^{2/3}.
\]

The implied leading constant \(1/2\) is attained asymptotically by the regular polygons. No equispacing or angle restrictions are imposed on the input. The inequality permits the radii and all angular positions to vary with \(n\). In particular \(R\ge(1/2-o(1))n\) for fixed \(L\), and the same conclusion holds whenever \(L^{45}=o(n)\).

## Angular difference and sum bounds

The edge budget gives \(K-R\le\binom n2/(n+1)<n/2\). If \(K>n\), the asserted estimate follows. Hence take \(K\le n\). Use radians, with angles in \(G=\mathbb R/(2\pi\mathbb Z)\). Let \(U_i\) be the angles occupied on circle \(i\), let \(n_i=|U_i|\), and put \(U=\bigcup U_i\), \(N=|U|\). Thus \((n-1)/L\le N\le n\), in particular \(n/(2L)\le N\).

For a fixed ordered pair of positive radii \(r,s\), a squared distance has the form
\[
d^2=r^2+s^2-2rs\cos\theta.
\]
For each positive \(d\) there are at most two angular differences modulo \(2\pi\). The same-radius diagonal contributes at most the additional angle zero. Consequently \(|U_i-U_j|\le2K+1\) for every pair. Writing \(Q=6L^3\) gives
\[
|U-U|\le L^2(2K+1)\le3L^2 n\le QN,\qquad |2U-U|\le Q^3N.
\]
The last inequality is Plünnecke–Ruzsa for finite sets in an abelian group. For example, take the auxiliary summand \(-U\), use \(|(-U)+U|=|U-U|\), and take two positive and one negative copies of \(U\). The corresponding statement is already available in the pinned Mathlib module \(\mathtt{Mathlib.Combinatorics.Additive.PluenneckeRuzsa}\).

## Two unequal radius pairs

Take distinct **unordered** pairs of positive radii \(\{r,s\}\) and \(\{r',s'\}\), allowing repeats and interpreting the pairs as multisets. Each squared distance common to their spectra determines unique principal angles \(\alpha,\beta\in[0,\pi]\). They obey
\[
\cos\beta=a+b\cos\alpha,\qquad
a=\frac{r'^2+s'^2-r^2-s^2}{2r's'},\quad b=\frac{rs}{r's'}>0.
\]
The point \((a,b)=(0,1)\) would imply equality of the products and of the sums of squares. Positivity gives equality of the sums and hence the unordered pairs would agree. Both principal angles reduce modulo \(2\pi\) to members of \(U-U\) because this set is symmetric. Increasing \(\alpha\) strictly increases \(\beta\). Let \(t\) denote the number of common positive distances, equivalently the number of these angle pairs.

Suppose \(t\ge3\) and sort the pairs in increasing order. Each consecutive directed gap \((h,k)=(\alpha_{i+1}-\alpha_i,\beta_{i+1}-\beta_i)\) satisfies \(0<h,k<\pi\). A fixed such gap occurs at most twice. To see this, write \(\alpha=\alpha_i,\ \beta=\beta_i,\ u=\cos(\alpha+h/2),\ v=\beta+k/2\). Add and subtract the cosine laws at the two endpoints. This gives
\[
\cos v=A_0+B_0u,\qquad \sin v=C_0\sin(\alpha+h/2)
\]
with \(A_0=a/\cos(k/2)\), \(B_0=b\cos(h/2)/\cos(k/2)>0\), and \(C_0=b\sin(h/2)/\sin(k/2)>0\). The identity \(\cos^2v+\sin^2v=1\) produces the quadratic
\[
(B_0^2-C_0^2)u^2+2A_0B_0u+A_0^2+C_0^2-1=0.
\]
It is nonzero. If all coefficients were zero, then positivity would force \(A_0=0\) and \(B_0=C_0=1\). The equations for \(B_0,C_0\) would give \(b^2=1\), so \(a=0,b=1\). Thus at most two \(u\) are possible. On the interval in question \(u\) determines \(\alpha\) uniquely. This proves the gap multiplicity assertion, including cases where either principal angle equals 0 or \(\pi\) at one end of the list.

## Counting short rank jumps

Let \(V\subset[0,2\pi)\) be one real lift per element of \(U\), with \(|V|=N\). Write \(E\) and \(F\) for the lists of the \(t\) principal \(\alpha\) and \(\beta\) values. Each of \(E+V,F+V\) lies in an interval of length \(3\pi\); reduction modulo \(2\pi\) has at most two representatives. Their reductions lie in \(2U-U\), so each list of distinct sums has size at most \(M=2Q^3N\).

For each pair of translations \(v,w\in V\), draw the ordered chain of grid points \((\alpha_i+v,\beta_i+w)\). Both coordinates increase. Put \(g=t-1\). The sum of the consecutive positive rank jumps in either coordinate in its sorted sumset is at most \(M-1\). At least \(g/2\) edges have both jumps \(\le H=\lceil4M/g\rceil\). Indeed, in either coordinate fewer than \(g/4\) edges can exceed this cutoff. There are at most \(M^2H^2\) different grid edges with these rank restrictions. Each edge belongs to at most two translated chains when counted with its starting index: its displacement determines at most two starting indices by the gap bound, and the starting grid point then determines the two translations. Since \(g\le M\), we have \(H\le5M/g\). Therefore
\[
\frac{gN^2}{2}\le2 M^2\left(\frac{5M}{g}\right)^2,\qquad
g^3 N^2\le100 M^4.
\]
Substituting \(M=2Q^3N\) gives \(g\le1600^{1/3}Q^4N^{2/3}<12Q^4 n^{2/3}\). Thus, including \(t\le2\), any two distinct unordered positive radius pairs have at most
\[
1+15552\,L^{12}n^{2/3}
\]
common realized distances. This proof is independent of derivative bounds, separation between the radii, and angular multiplicities at the endpoints of \([0,\pi]\).

## Multiplicities on the plane

Circle \(i\) determines at least \((n_i-1)/2\) internal positive lengths. Indeed, fix any of its sites: each circle of positive radius about that site intersects its original circle in at most two points. Every internal length occurs on at most \(n_i\) unordered edges, by summing the degree bound two. From circle \(i\)'s internal spectrum remove lengths realized with the center (at most \(L\)) and all lengths that also occur for any other positive radius pair. There are \(\binom{L+1}{2}-1\) other unordered pairs including the repeated-radius pairs. Every surviving length is rare in the whole set, and surviving labels for distinct \(i\) are disjoint. Summing the lower bounds gives
\[
R\ge\frac{n-1-L}{2}-L^2
-L\left(\binom{L+1}{2}-1\right)
    \left(1+15552 L^{12} n^{2/3}\right).
\]
Using \(L\ge1\) gives the stated inequality with 16000. In particular no assumptions about the populations of the individual circles are needed.

## Any single extra point added to diameter endpoints

Let \(B\) be a finite planar set of \(m\ge2\) sites, every one of which has a mate attaining the diameter \(D_B\) **in \(B\)**. Add any \(x\notin B\) and put \(A=B\cup\{x\}\). The point \(x\) may increase the diameter. Write \(R=R(A)\).

Every distance in \(B\) has multiplicity at most \(m\), and each non-diameter length has degree at most two at every site of \(B\), by the elementary diameter-endpoint lemma in \(\mathtt{finite/DiametralSites.lean}\). Its proof appears in the companion note. The core realizes at least \((m-1)/2\) distinct lengths. Let \(P\) count the popular lengths of \(A\), and \(t_d=|\{b\in B:|x-b|=d\}|\). Every popular length is realized in \(B\), since an outside-only length has multiplicity at most \(m<m+2\). We have \(P\ge(m-1)/2-R\), and \(t_d\ge 2\) when \(d\) is popular. Thus
\[
 \sum_{d\ \mathrm{popular}}(t_d-2)\le m-2P\le2R+1.
\]
At most \(2R+1\) popular lengths have \(t_d>2\). When \(d\ne D_B\) is popular and \(t_d=2\), its internal multiplicity is exactly \(m\); hence its internal graph is two-regular on all \(m\) sites. There are at most \(3R+1\) other non-diameter internal lengths, since each of these is rare in \(A\) or has \(t_d>2\). This classification treats \(D_B\) separately regardless of its multiplicity in \(A\).

The degrees at a core site for these remaining non-diameter lengths form a vector in \(\{0,1,2\}^{3R+1}\). Each other non-diameter degree is already fixed at two, and the diameter degree is determined by the total \(m-1\). The vector therefore determines \(\sum_{b\in B}|p-b|^2\). For the centroid \(o\) of \(B\) this equals \(m|p-o|^2+\sum_{b\in B}|b-o|^2\). The sites of \(B\) consequently occupy at most \(3^{3R+1}\) centroid radii. Adding \(x\) leaves at most \(L=3^{3R+1}+1\le4\cdot3^{3R}\) positive-radius circles and the optional center.

Writing \(n=m+1\), if \(R<n/4\) the preceding theorem gives \(n\le64000^3 L^{45}\). If \(R\ge n/4\), the following loose bound is immediate as well. In every case
\[
 n\le64000^3\,4^{45}\,3^{135R}.
\]
Thus \(R\) grows at least logarithmically along any unbounded such family. The conclusion applies whether or not \(B\) admits a disjoint matching of its diameters.

## Sources and verification

The additive input is the standard Plünnecke–Ruzsa inequality; for the precise formulation used above see Ben Green, *Additive Combinatorics*, Theorem 3.7, https://people.maths.ox.ac.uk/greenbj/papers/C3.10-Oxford-2025.pdf. The incidence argument can alternatively be based on G. Elekes, M. B. Nathanson and I. Z. Ruzsa, *Convexity and Sumsets*, Journal of Number Theory 83, 194–201, Theorem 1 and Corollary 3.1, https://doi.org/10.1006/jnth.1999.2386. Indeed, the function \(\arccos(a+b\cos\alpha)\) is strictly convex or concave on a uniformly bounded number of subintervals: its second derivative has the sign of \((1-a^2-b^2)\cos\alpha-ab(1+\cos^2\alpha)\). The direct gap proof above also supplies explicit constants without using that theorem. Consecutive-difference counting is a standard additive technique; see I. Ruzsa, G. Shakan, J. Solymosi and E. Szemerédi, *On distinct consecutive differences*, https://arxiv.org/abs/1910.02159.

This is a mathematical proof note. Its finite sets, exact planar geometry, additive theorem and total constants are specified here. It does not constitute a Lean receipt for the concentric-circle theorem or a submission of the unrestricted Erdős problem.

## A circle of positive density with arbitrary other sites

Fix any circle containing \(m\ge\alpha n\) sites of \(A\), \(0<\alpha\le1\), and let \(S\) be their angles about its center. Assume \(K\le n\) as above. Then \(|S-S|\le 2K+1\le3n\), and writing \(Q=3/\alpha\) gives \(|S-S|\le Qm\) and \(|S+S|\le Q^2m\) by Plünnecke–Ruzsa.

Choose one anchor on each of any \(T\) different positive radii about the chosen center. Each has at least \((m-1)/2\) distinct positive distances to the \(m\) circle sites. For two anchors on radii \(s\ne s'\), their pair families have different unordered radius pairs \(\{r,s\}\ne\{r,s'\}\). The gap multiplicity proof applies verbatim to their common lengths. A principal angle in the first pinned family reduces to either \(\theta-\gamma\) or \(\gamma-\theta\), where \(\theta\in S\) and \(\gamma\) is the first anchor angle. The same holds with the second anchor. Translating by lifts of \(S\) now gives real sumsets of cardinality at most \(M=2(|S+S|+|S-S|)\le4Q^2m\) in both coordinates. Therefore each overlap has at most
\[
 1+100^{1/3}\,4^{4/3} Q^{8/3}m^{2/3}
 \ \le\ 1+600\,\alpha^{-8/3}n^{2/3}
\]
lengths. One can improve the last \(\alpha\) exponent to \(-2\) by using the actual density \(m/n\) as \(\alpha\) throughout this computation.

Take \(T=\lceil4/\alpha\rceil\le5/\alpha\). Using that refinement, if \(T\) distinct positive radii are present, inclusion–exclusion gives
\[
 K\ge T(m-1)/2-\tbinom{T}{2}(1+600\alpha^{-2}n^{2/3})
 \ge 2n-2.5\alpha^{-1}-12.5\alpha^{-2}-7500\alpha^{-4}n^{2/3}.
\]
For \(n>(8000)^3\alpha^{-12}\) the right side exceeds \(n\). Thus fewer than \(5/\alpha\) distinct radii occur for such \(n\). Inserting this bound into the concentric-circle theorem proves, for an absolute numerical constant, that
\[
 R\ge n/2-(16000\cdot5^{15})\,\alpha^{-15}n^{2/3}.
\]
For \(n\le8000^3\alpha^{-12}\) the same displayed inequality is automatic since its right side is nonpositive. When \(K>n\) the global pair budget applies. Consequently the estimate holds at every \(n\ge2\) with no restrictions on sites off the designated circle. In particular any sequence with \(R=o(n)\) has largest cocircular subset \(O(n^{44/45})\), using the explicit powers here.

Earlier W50 notes \(\mathtt{positive\textrm{-}circle\textrm{-}sharp.md}\) and \(\mathtt{concentric\textrm{-}axes.md}\) established qualitative sharp density and diameter-structure consequences using bounded-rank groups, Green–Ruzsa, unit equations and almost-symmetries. The bound above supplies an explicit error and density dependence using elementary angle counting and the Plünnecke–Ruzsa theorem alone. The earlier \(\mathtt{ChordSpectrum.lean}\) gives the fixed-gap obstruction when the two squared-radius sums differ; the quadratic argument here treats equal sums with unequal products as well.
