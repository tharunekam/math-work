# Radius-based periodic capacity obstruction for deep exchanges

2026-12-10 UTC; w57 generation 3. Written mathematics; not a Lean theorem or independently reviewed. This sharpens the cardinality-based finite replacement obstruction in PATCH-REPLACEMENT.md and directly tests the weighted torus-exchange approach. It uses the standard planar periodic disk packing density bound (Thue's theorem), as in that earlier note.

## 1. A capacity bound depending on radius, not on the number of deletions

Write delta=sqrt(3)/2. Let L be a full-rank one-separated planar lattice with covolume s, and let P be any translate of L. Let Q be an arbitrary finite one-separated trial packing in a closed disk of radius r about x. Put B={a in P : dist(a,Q)<1}, including a itself if it belongs to Q. This is finite and lies in the open (r+1)-disk about x. If Q is empty use B empty.

For any integer T >= 2r+4, one has

    |Q|-|B| <= floor(T^2 (s/delta-1)).                 (1)

Indeed, repeat the modification (P minus B) union Q by the period lattice TL: delete B+TL and insert Q+TL in P. Distinct points of TL are at distance at least T. Distinct translates of Q have mutual distances at least T-2r >=4; distinct translates of B are disjoint since their diameter is <2r+2<T. Q and B each inject into the quotient by TL. Every old point conflicting with a translated trial point was deleted: this follows by translating back and the definition of B. Thus the repeated packing is one-separated. A fundamental cell of TL contains T^2-|B|+|Q| sites (count cosets, including the case of coincidences with deleted sites), and has area T^2 s. Thue gives density at most 1/delta, hence (1) by integrality.

In particular if T^2(s/delta-1)<1, **no trial packing of any cardinality in that disk has positive net gain**, even if every available old site is eligible for deletion. This applies also to any subset of Q, so selecting trial vertices adaptively by Hall's theorem cannot help. If S is a larger finite deletion set with Q compatible with P minus S, then B subset S, and (1) also bounds |Q|-|S|. No fixed cardinality or small-displacement condition on Q is needed.

For mutually separated trial domains with shared blockers, apply (1) to the union Q when it is contained in the disk; the actual blocker union B is counted only once. This covers arbitrary products of independent lattice phases and arbitrary trial rotations, not merely the mean or the Fourier terms of the gain. For several disks at pairwise set-distance at least 2, their blocker sets are disjoint (strict conflicts), so the individual right sides of (1) add.

## 2. Near-unit rhombic lattice and explicit strain threshold

For 0<eta<1/2 set u=(1,0), v=(1/2-eta,s), s=sqrt(3/4+eta-eta^2), L=Zu+Zv. As in LOCAL-MINIMA.md, L is one-separated and its only unit differences are +/-u,+/-v. The short diagonal u-v has squared length 1+2eta. Its covolume satisfies

    s/delta-1=(eta-eta^2)/(delta(s+delta)) <= 2eta/3.

Consequently

    |Q|-|B| <= floor(2 eta T^2/3).                     (2)

For example eta <= 1/T^2 suffices for zero positive gain. Conversely any strict gain of integer g>0 in a radius-r patch requires eta >= 3g/(2 ceil(2r+4)^2). This is a necessary condition, not a sufficient construction of such a gain.

The earlier cardinality-based saturation proof used a period proportional to the number of deleted sites; on a macroscopic disk that gives an eta=O(D^-4) threshold. The radius-based period gives an eta=O(D^-2) threshold, and applies to *all* cardinalities of trial sets in the disk. The quantitative gain bound also extends to larger strains.

## 3. Explicit obstruction meeting the narrow arithmetic matching hypothesis

Use the odd-ring construction A_K of LOCAL-MINIMA.md: odd K>=201, R=1/(2 sin(pi/K)), D=2R cos(pi/(2K)), ring, two connectors, and the translated rhombic core P intersect {|a|<R-3} plus its designated boundary site. Choose eta=sqrt(2)/(100 K^2). Then eta is irrational, 0<eta<K^-2. The construction gives a connected triangle-free one-separated configuration with K diameter pairs and n=pi D^2/(2 sqrt(3))+O(D), but it is NOT a global optimizer (the earlier explicit smaller-diameter competitor applies).

Every trial Q in the closed disk of radius R-4 has all its conflicting sites in P inside the open disk of radius R-3, hence all are present in the actual core. No ring or connector site can conflict with such Q. Take T=ceil(2(R-4)+4)=ceil(2R-4), which is positive and <=K since R<=K/4. Equation (2) gives |Q|-|B|<=0. This is true for all rotations, phases and subsets of trial vertices, and for arbitrary nonlattice trials too. Any diameter-shortening competitor of at least n sites must delete a cover of the original odd diameter cycle, requiring >=(K+1)/2 ring vertices. Therefore if S=A_K minus the competitor and Q=competitor minus A_K, then

    |Q outside the closed radius-(R-4) disk| >= (K+1)/2.

Indeed the inside trial conflicts only with deleted core sites, so its count is <= the deleted core count. The inequality follows from |Q|>=|S| and the ring deletions. Thus the earlier boundary-layer necessity holds for a much larger permitted strain than the O(K^-4) cardinality saturation argument.

There is simultaneously a large disjoint nonunit matching entirely inside the concentric radius-R/2 disk. On all of P, pair the lattice indices (i,j) with i even to (i+1,j-1). This is a perfect matching of P, with edges of squared length 1+2eta. Every vertex in the open radius-(R/2-2) disk has its mate inside radius R/2, since the diagonal length is <2. All these vertices are core sites for large K. A centered fundamental cell of P has radius at most 1, so the number of vertices in the smaller disk is >= pi(R/2-3)^2/s. Dividing by two gives at least pi(R/2-3)^2/(2s) distinct whole matching edges in the radius-R/2 disk. The upper bound n<=pi(R-2)^2/s+K+2 from LOCAL-MINIMA.md and K<=2pi R show this ratio to n tends to at least 1/8. In particular it exceeds 1/12 for all sufficiently large odd K. All these edges have length sqrt(1+2eta)<=1+eta<=1+8/D, since D<=2R<=K/2. Their squared lengths are irrational, so they simultaneously exclude every rational denominator, not just q<D^2/(16D+64).

This yields examples satisfying the narrow positive-density arithmetic matching condition, even deep inside one macroscopic disk, for which EVERY weighted torus trial supported inside the deep core has nonpositive pointwise net gain. In fact the whole core is resistant to gains even allowing arbitrary new sites there. This does not refute any theorem requiring true global optimality. It shows that a strategy using only the arithmetic near-matching, local density and deep blocker Fourier data cannot guarantee a positive integer surplus: it must exploit actual boundary/global optimality to exclude these arbitrarily small strains or pay for moving the ring.

## 4. Status

The new ingredient is the radius-based periodic replication bound and its application to the precise n/12 and simultaneous denominator obstruction; the local-minimum examples and periodic density method themselves are prior w57 work. No unrestricted root proof, checker replay, or new OMA submission is asserted. The standard Thue density theorem is an external mathematical input, not an approved added Lean axiom.
