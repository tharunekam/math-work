# Strict palette capacity and a bound involving lines alone

Let n≥5 sites have one rare distance. Under a nonconstant signed comparison model in odd prime characteristic p, let L be the maximum number of sites on an affine line and t=n/p. Then
\[
  p^2\le 22nL \quad\hbox{or}\quad p^3\le 37 n^2 .
\]
The constants leave slack. The previous line occupancy theorem now yields p=Oε(n^(95/104+ε)). Concyclic estimates are unnecessary for this refinement.

There is a separate statement with no prime-field assumption: given any compatible signed labeling in a finite abelian group of odd order, with fibers of maximum size M, if the diameter is collapsed then every site outside any maximum fiber lies on the perpendicular bisector of a pair of its sites. In fact the diameter is automatically collapsed: if it survives, choose a character of the finite abelian group which does not annihilate it, taking values on the complex circle. This weak map preserves original equal distances, so a collision would give a rare original maximum within the fibers and hence collapse the diameter, a contradiction. With an injective circle model all original lengths would be rare. Characters separate points by the standard decomposition of finite abelian groups into cyclic factors.

**Strict capacity.** Extend the fiber populations s_u by zero to the whole target group. In a nonzero difference class {±δ} the number of unordered pairs is exactly Σ_u s_u s_(u+δ) ≤ Mn. Odd order ensures δ≠−δ. The diameter is internal, so each of the k_δ labels in this class occurs at least n+1 times. Thus k_δ<M, including for classes whose step has composite order. From a site outside a maximum fiber, all M spokes lie in one signed class. A pair of spokes must have the same length. This proves the bisector cover and gives
\[
                   n\le M+\binom{M}{2} L\le M^2L/2
\]
since L≥2.

For the prime-field estimate use the established reduction to p occupied digits in F_p. We have t≥3. If M≤ceil(6t), then M≤6t+1≤(19/3)t and n≤(361/18)t²L<22t²L. In the remaining case M>ceil(6t), fix 3r pins with r=floor(2t), so 3r≤ceil(6t). A signed class with >r colors has at least floor(2t)+1>2t colors, and fewer than p/4 classes can do this by the total abundant-label budget. More than (p−2)/4 classes therefore have at most r colors. Each uses two nonempty neighbor fibers; every one of their sites is a center of at least r different chosen pin triples. Indeed distributing 3r pins among r shells minimizes Σ binom(s_j,3) at three pins in each. Each triple has at most one such center. Hence
\[
          (p-2)/2\le \binom{3r}{3}/r \le (9/2)r^2\le 18t^2.
\]
This yields p≤36t²+2≤37t² and in particular p³≤37n². When M≤ceil(6t) the previous half-square estimate yields p²≤22nL. This proves the displayed alternatives. The argument uses only real perpendicular bisectors, the uniqueness of the circumcenter of a noncollinear triple, and the signed difference population identities. Substituting L=Oε(n^(43/52+ε)) proves the asymptotic statement for each prime simultaneously.
