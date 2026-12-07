# A signed prime is bounded by line and circle occupancy

Let W be the greatest number of sites on any line or circle of a planar n-site set, n≥5. Assume it has just one rare distance and admits a nonconstant signed comparison map to a vector space in odd characteristic p. Then
\[
                            p^3 \le 32 n^2 W.
\]
In particular, combining this finite inequality with W50's prior line and circle estimates, for each ε>0 every such prime satisfies p=Oε(n^(49/52+ε)). This includes every odd ramified prime characteristic of the area field and every prime dividing the determinantal divisor of any signed comparison matrix. Along an unbounded sequence of one-rare sets these primes are uniformly o(n). The statement at fixed n is a necessary condition and need not improve the elementary bound p≤n/3 for small n.

Project to p occupied residues as in large-prime-signed-kernels.md. Let s_i be the sizes, M their maximum, t=n/p, and k_δ the count of abundant physical lengths in signed difference class {±δ}. The only rare length is internal. Write a for the number of abundant internal labels. Then k=a+Σk_δ satisfies 2k≤n−2. From six-pins-two-radii.md, t≥3, and also M≥3. Write L and H for the largest line and circle populations, so W=max(L,H).

## When a fiber contains at least ceil(2t) sites

Choose m=ceil(2t) pins in such a fiber. Fewer than p/4 signed classes can have k_δ≥m, since k≤(n−2)/2 and m≥2n/p. Thus at least (p−2)/4 signed classes have fewer colors than pins. In each one, both nonempty neighboring fibers consist of observers equidistant from a pair of chosen pins. These sites lie on at most binom(m,2) perpendicular bisectors, each carrying ≤L sites. Distinct signed classes use disjoint sites. Hence p≤2+m(m−1)L≤5t²L for t≥3, and n≤5t³L.

## When all fibers have size below ceil(2t)

Fix a fiber A of maximum size M≤2t. For a point x outside A, let q(x) be the number of different distances from x to A. If q(x)<M, its spoke multiplicities yield at least M−q(x) unordered pin pairs equidistant from x. Summing these deficits over outside sites costs at most B=binom(M,2)L. In particular ≤B outside sites have a repeated spoke. Let
\[
 T=\sum_\delta (M-k_\delta)_+,\qquad E=\sum_\delta(k_\delta-M)_+,\qquad P=Mp-n.
\]
Each signed residue class gives two neighboring nonempty fibers. Each site's q(x) is at most k_δ, giving 2T≤B. The identity Σk_δ=M(p−1)/2+E−T and 2k≤n−2 imply P≤M+2T and E≤M/2+T.

Remove A, all nonfull fibers (at most P of them), and all fibers in signed classes from A with k_δ>M (at most 2E fibers). These removals cost at most M+MP+2ME sites. In the remaining full fibers mark the sites with a repeated spoke as bad; there are at most B such sites. If a remaining fiber has fewer than three good sites, it contains at most twice as many good as bad sites, using M≥3. Hence after also removing these small collections of good points, at most a further 3B sites have been lost. In every surviving fiber B' there are at least three good sites. Each good point sees precisely the M distinct lengths of its signed class. The centroid identity
\[
  \sum_{z\in A} |x-z|^2=M |x-\operatorname{centroid}(A)|^2+
                  \sum_{z\in A}|z-\operatorname{centroid}(A)|^2
\]
therefore puts all good points of B' on a common positive-radius circle about the same fixed center. Three such distinct points determine its radius by their three mutual distances, which all belong to the internal palette. The size of this palette is a+1≤M: indeed a(n+1)+1≤Σ_i binom(s_i,2)≤(M−1)n/2. Thus at most M³ circumradii occur, covering at most M³H good sites in total. No converse spoke-permutation condition, similarity between the fibers, or common internal distance word is required.

Combining all the costs gives
\[
 n\le M+2M^2+(2M+3)\binom M2 L+M^3H \le 4 M^3 W.
\]
Here M≥3, W≥1. As M≤2t, this yields n≤32t³W. Together with the first case, multiply by p³/n to obtain the displayed finite inequality.

## Power consequence

The prior line bound in certificates/circle-palette-density/FOREIGN_EDGE_CHARGE.md and the circle bound in THREE_QUARTERS_CIRCLE.md imply L=Oε(n^(43/52+ε)) and H=Oε(n^(3/4+ε)) on one-rare sets. More explicitly a subsequence violating an occupancy threshold with a fixed positive margin would force a positive proportion of rare distances, contradicting uniqueness. The same statements are collected in BOUNDED_DEGREE_CURVES.md. Inserting these inequalities in the finite estimate gives exponent (2+43/52)/3=49/52. For a squarefree area class c over the rationals the bound applies to EACH divisor prime, irrespective of the number of such divisors. For an odd-degree real metric number field it also applies to the forced ramified prime of odd residue degree with characteristic 3 modulo 4. The finite incidence argument and the asymptotic corollaries are conventional. A stock Lean proof of the original unrestricted statement remains outstanding.
