# A canonical rare-count obstruction on a dense subset's reflection axes

Suppose B⊆A is an arbitrary finite planar subset whose h sites and their complex conjugates lie in K. The coordinates are taken in the usual isometric complex chart. Let n=|A|, let D_B be the number of positive realized distances of B, and let R be the canonical number of positive distances with at most n unordered occurrences in A. A site p∈A is outside the quadratics over K when no monic polynomial of degree two with coefficients in K vanishes at p. This includes all transcendental observers.

If 2R+n<2D_B+2h, then for **every** such p there exist two distinct actual sites x,y∈B whose perpendicular bisector contains p, and reflection across that bisector exchanges at least

    2D_B+2h+2−2R−n

members of B with distinct other members (equivalently half this many unordered pairs). The axis is among the finitely many unordered pairs of B. The reflection is given explicitly by s(z)=y−(y−x)(conj z−conj x)/(conj y−conj x). In particular a dense core having too little reflection symmetry cannot have an outside-quadratic observer in a low-rarity configuration.

For an input-independent summary put m(B)=max over lines of the number of unordered pairs in B exchanged by reflection about that line (0 if no such pair exists). Any outside-quadratic observer gives D(A)≥D_B+h−max(1,m(B)), and the above inequality expresses the consequence directly with the OMA rare count. A single degree-one exceptional algebraic point over K is excluded from the hypothesis automatically.

## Derivation

Two B-spokes with squared lengths in K would make p quadratic over K by the explicit two-circle elimination. Any repeated spoke gives an affine equation conj p=u p+v with u,v∈K and u≠0. If the same observer had one old squared length as well, substituting into its circle equation would again give a nonzero quadratic. Thus either the B-spokes are injective with at most one old value, or every B-spoke is fresh.

In the second case fix one repeated pair x,y and its u,v. Comparing any further repeated pair a≠b and using that p is outside K gives u b=conj a−v. Comparing x,y in both orders yields u(y−x)=conj(x−y), whence |u|=1. The map σ(z)=(conj z−v)/u is an isometry fixing p, with σ(x)=y and σ(y)=x. A further pair repeats exactly when σ(a)=b: the reverse implication follows from isometry and σ(p)=p. Expressing σ in terms of x,y yields precisely the displayed s. Consequently each label has at most two sites; the doubly represented labels account for exactly the reflected sites, two at a time. If m sites are exchanged, the row contains h−m/2 distinct fresh values, all disjoint from the internal spectrum of B.

If the first alternative holds, at least h−1 fresh values augment D_B. Otherwise twice the resulting spectrum size is at least 2D_B+2h−m. The exact canonical frequent-edge budget for n≥2 yields 2D(A)+2≤2R+n, including the integer correction. These give the stated alternatives.

The actual Lean sources are ArbitraryFieldRows.common_mirror, ReflectionFiberCount.count, DenseFieldMirror.alternative and DenseFieldMirror.forced_by_rare. These last two use arbitrary actual finite site sets, the original two-dimensional OMA multiplicity and the explicit finite set of reflected base sites. Kernel status is recorded by native job independently.
