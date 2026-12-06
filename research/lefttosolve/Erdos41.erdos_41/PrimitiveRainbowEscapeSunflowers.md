# Unit escape signatures and one-vertex sunflowers

Let A be an ordinary infinite B_h set with h≥2. Suppose there are arbitrarily large ranks n with a_n≤D n^h at which h+1 fixed disjoint colors each have at least ηn sites among the first n. There need be no lower critical density at the other scales.

In each of these h+1 colors **all but finitely many vertices x** have the following property. There are infinitely many nontrivial rainbow (h+1)-sum equalities with x in the same prescribed position on one side. Apart from x all 2h+1 sites in each equality go to infinity, and the sets of these other vertices can be chosen disjoint across all equalities. Within each equality all 2h+2 sites are distinct. More precisely, one may choose distinct partners y_j→∞ in the color of x, and for each fixed pair (x,y_j) there is a positive multiple of N independent exact spectator matches in triple-sum labels for h=3 (in h-sum labels generally), on all sufficiently late scales of a single subsequence. A positive multiple of N^(1/h) of these matches may be selected with pairwise disjoint spectator vertices on each such scale. Constants depend on D,h,η.

Thus each signed unit vector is a genuine recurrent escape signature. IndependentRainbowEscapePatterns.md established the real span; here the generated lattice is exactly the full integer lattice. For a prescribed slot composition r₁+⋯+r_m=h+1, split each color into r_i round-robin subcolors in rank order, apply the rainbow result, and merge them again. It gives primitive unit signatures in all original colors and all-but-finite singleton centers there as well.

## A popular-difference graph on fixed vertices

Fix one color i for the anchors. At every sufficiently large good n, take the sites of each other color with ranks in (ηn/2,n]. Each class has at least ηn/2−1 sites. Let Σ_n be the sumset with one vertex from each of the h spectator colors. All its labels have unique representations by B_h and disjoint colors. Its size is at least c n^h and it lies in [0,N_n], N_n=ceil(hD n^h). Choose the good n with these rank shells pairwise disjoint. Extract one diagonal subsequence such that
```
p(t)=lim |Σ_n∩(Σ_n+t)|/N_n
```
exists for every integer t. Write ρ=p(0)>0. Join two different fixed anchor vertices x,y of color i if p(x−y)≥ρ²/2.

For any finite shift set X of size L, sum the indicator functions of x+Σ_n, x∈X. Their union lies in an interval of length N_n+O_X(1). Cauchy–Schwarz, followed by division by N_n and passage to the common subsequence, gives
```
L²ρ² ≤ Lρ + 2 Σ_{x<y in X} p(x−y).
```
Thus an independent set in this graph has size at most 2/ρ. Only finitely many vertices have finite degree: otherwise their infinite induced graph would be locally finite and a greedy choice would give an infinite independent set. No numerical bound on the total number of exceptional vertices is required here.

For an infinite-degree vertex x select infinitely many neighbors y_j→∞. For a fixed pair, every late shell gives at least (ρ²/4)N_n overlap labels. These identify pairs of uniquely represented spectator tuples. The equality x+Σ=y_j+Σ′ cannot have a shared spectator because cancellation would give two equal h-sums and B_h would identify x with the same-color y_j, contrary to their difference. No spectators belong to the anchor color. Any specified spectator vertex occurs in O(n^(h−1)) matches: choose its side, choose its other h−1 companions there, and the label determines the opposite tuple. Greedy removal therefore selects ≫n disjoint matches. To obtain the singleton-centered sunflower, choose successively larger y_j and one sufficiently late shell wholly beyond y_j and all previously used sites.

This one-vertex statement refines the recurrent shifts and Hilbert cube pattern in OldGapHilbertCubes.md in a different direction. The latter permits a fixed nontrivial finite pattern of several shifts, while here one prescribes a single surviving low vertex and all other sites escape.

## Which earlier conclusions need only a limsup

The infinite results in InfiniteMixedFourDeformations.md, RainbowHigherSumRigidity.md, BoundedDefectRainbowEscape.md and MixedFourUniformStability.md also hold under a common cofinal sequence of these upper-critical, color-balanced ranks. Their finite progression bound is needed on just such a cofinal sequence to bound any fixed list in a horizontal fibre. The physical pure h-sumset of one color has positive upper density on that same sequence. This suffices to make S−S syndetic: count each fixed finite disjoint family of translates on the sequence where S is dense. The rest of the proof is unchanged. In particular these global rigidity conclusions also apply to genuine known examples of positive upper critical density; the unrestricted lower-density question remains open. The bounded-rank statement on every individual prefix requires its finite size hypotheses at that prefix.
