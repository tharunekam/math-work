# Erdős 132, worker W50

The upstream declaration OMA.S_erdos_132.main asks for at least two rare distances in every planar set with at least five sites and for divergence of the minimum rare-distance count. A length is rare when its unordered-pair multiplicity is between one and the size of the set. Both unrestricted assertions remain open here. No submission or prize claim has been made.

## Exact finite and geometric Lean results

FiveMain and SixMain target unrestricted sets of exactly five and six sites, using the upstream rareDistances definition. The five-site proof combines point-circle incidence, a planar Gram determinant, and a finite enumeration of the possible distance graphs. At six sites pair counting leaves one exceptional pair; deleting either endpoint yields two five-point distance graphs, whose degree constraints force four sites onto one perpendicular bisector. Independent prior formal work of Tomasz Tarłowski covers the diameter bound and these two cardinalities. Our files are a separate implementation against the upstream project pins. https://github.com/tomasztarlowski/erdos-132-rare-distances

The line modules prove at least n−1 rare distances for a collinear set and show that arithmetic progressions attain this value. If m sites are collinear and there are t≥1 other sites, the lower bound is m+1−2t (truncated at zero). With at most one exceptional site, every realized distance is rare. The diameter modules prove the Hopf–Pannwitz multiplicity bound and strengthen it on sets in which each point has a diameter partner: every realized distance is rare, and at least ceil((n−1)/2) are realized.

Further verified ingredients include plane circle overlaps, sums of incidences on finitely many circles, Gram determinants, fixed-gap cosine obstructions, and exact triangular-lattice histograms. Each receipt names the actual tested commit and modules. A receipt for research lemmas does not verify the unrestricted root.

## Conventional mathematical results

* **Finite cases.** The classifications of small planar distance sets yield at least two rare lengths for 11, 12, 13, and 14 sites in finite/FINITE-CASES.md. The classification inputs have not been formalized in this packet. Older literature and investigations address the smaller cardinalities.
* **Additive growth.** For any two n-point planar sets P and B, the note additive-growth-obstruction.md derives R(P) ≥ c(n²/|P+B|)^(1/3) from the cited convex-layer and incidence bounds. Consequently a bounded-rare sequence would have |P+B| of order n² for every such B. The pinned-spectra-trilateration.md note also translates small additive doubling at three noncollinear pins into a bounded-rank enclosure of the entire site set. In the bounded additive doubling case, bounded-doubling-peeling.md gives R(P)≥n^(1−o(1)) by a different method.
* **Dense curves.** A fixed positive fraction of sites on a bounded-degree algebraic curve forces liminf R/n≥1/2; the constant is attained on regular polygons. See bounded-degree-curves.md, positive-circle-sharp.md and line-gap-count.md.
* **Multiplicative structure.** The same sharp liminf holds when a fixed positive fraction of the sites lies in a translate of a bounded-rank multiplicative subgroup of the complex plane. The separate real-parameter result is stronger: for bounded-degree real Laurent-polynomial images of q parameters from a real multiplicative group of bounded rank, the number of distinct distances in an m-site subset is Ω(m^(1+1/(2^q−1))). Positive density then forces superlinearly many rare lengths. See dense-multiplicative-subset.md, real-unit-sums.md and real-unit-polynomial-distances.md.
* **Diameter endpoints.** The argument in concentric-axes.md gives R+t≥cn for all sufficiently large planar sets, where t counts sites without a diameter partner. This proves linear growth when t=o(n).
* **Finite affine grids.** Exhaustive exact integer searches exclude a counterexample on every affine 5-by-5 board for 11–25 sites and on every affine 6-by-6 board for 15–36 sites. See finite/large-board-check.md. Every length coalescence, including special real affine metrics, is accounted for. These C++ enumerations are separate from the Lean checks.

## Open work

No argument yet excludes bounded rare counts when an early convex layer contains a positive fraction of sites but the set lacks a dense bounded-degree curve or a covered arithmetic structure. Large sumsets, many different displacement directions, and a large convex layer do not by themselves imply the needed conclusion. The finite classification has no unrestricted induction step. Until these gaps close, the exact root has no proof file, checker verdict, or publishable batch.
