# An affine route through the existing upstream chamber proof

There is an affine version of the fixed-density argument that uses the line, chamber, wall and vertex definitions already present in the accepted proof of the sibling H1. For n≥14, in the five-free nonparallel dual arrangement it gives

    900 t₄ + 756 ≤ 64 n(n−1) + 786 n.

This has the same limiting coefficient 16/225 as [POLYGON-SECTORS.md](POLYGON-SECTORS.md). The explicitly bounded price of staying in an affine chart is linear in n. The projective argument gives the stronger finite-n inequality. The affine route avoids constructing a projective chamber from two unbounded affine sign cells.

## What is already available upstream

The upstream file defines a chamber as a realizable sign vector. Its walls are the lines for which flipping that one sign gives a realizable chamber. The declarations `sum_walls_eq`, `card_chambers_eq`, and `card_asymp_eq` prove respectively the total wall count, total number of affine chambers, and the number of asymptotic chambers. The prerequisites are nonzero linear parts and pairwise nonparallel lines. The file also includes `exists_good_dual_param` and a moment-curve dual choice that arranges nonparallelism. The namespace is `OMA.P_Erdos101_erdos_101_R22_H1`. These declarations live in an accepted proof file, outside the generated parent reduction's import interface. [Exact upstream source](https://github.com/lefttosolve2/open-math-agents/blob/def3976f019e278b2142b7f9f83e6916f1589aff/proofs/Erdos101.erdos_101.R22.H1.lean)

Write D=t₂−t₄−3, let F be the affine chamber count, and let W be the sum of their wall counts. In the five-free case the three identities give

    F=1+n+t₂+2t₃+3t₄,    W=2n+4t₂+6t₃+8t₄,
    W−3F=D−n,               number of unbounded chambers=2n.

Here and in these identities n is the number of dual lines. For a nonparallel arrangement with at least two lines, unbounded cells are precisely the asymptotic sign chambers: their recession cone has a nonzero direction, and with pairwise nonparallel walls a nonzero recession direction can be perturbed to make the active homogeneous side inequalities strict. Conversely a strict recession direction produces an unbounded ray. The upstream proof directly establishes at least two walls on every asymptotic chamber.

## Treat every unbounded face as irregular

A regular chamber is a **bounded** triangle of type (2,4,4). All unbounded chambers are counted in the polygon list, including those with two or three walls. At an unbounded face its boundary is an open polygonal chain with two rays. A side with two finite double endpoints is called a DD side. Double corners and endpoints of DD sides remain finite, so each counted double corner has two incident side occurrences just as on a closed polygon. Let B count irregular wall occurrences and C irregular double corners. A regular triangle uses three walls and one double corner, giving

    B+8D+24=3C+6t₃+2n,     3F+D=12G+3r+B+n.

The good squares are bounded throughout. An array of four successive primitive segments on an affine arrangement line cannot wrap around it. The five-by-five projective rigidity theorem forces five distinct row lines to concur projectively. A concurrence at infinity is impossible by pairwise nonparallelism; finite concurrence contradicts the multiplicity cap. This gives exactly the same 8G≤30U frame count.

Use the charges of the last section of POLYGON-SECTORS.md. In a bounded nontriangle of degree d the weighted cost satisfies

    32c+79t+15p+32a−16e−8h ≤ 252(d−3).

The charge variables have the same meaning for an unbounded polygonal chain. Set p to its number of DD sides, t to the number facing bounded triangles, and count flanked double corners and their marked side-ends as usual. For the coarse unbounded estimate it suffices that t≤p, p+a≤c and c≤d. For p+a≤c orient the boundary from one ray to the other; each DD side starts at a distinct finite double corner, and no such start can be a corner with a sole irregular sector. A double center with one irregular sector has two quadruple next vertices, so a bounded triangular sole irregular sector is excluded as before. Thus the cost is at most 126d. Since d≥2, we have 126d≤252(d−3)+504, with signed expressions understood in the integers. All the other star, seam and triangle charges concern finite vertices and hold for the open chains as well.

The sum of (d−3) over bounded nontriangles and all unbounded faces is W−3F=D−n. Adding the 504 allowance for each of the 2n unbounded faces bounds the total weighted cost by 252D+756n. Substitution of the two changed wall and face identities in the original elimination contributes a further 31n: the numerator is 46·(2n)+n before division by three. Precisely,

    F+368 ≤ (252D+756n) +284t₃−123D+31n
          = 129D+284t₃+787n.

Now F=4t₄+D+2t₃+4+n, hence 4t₄+372≤128(D+3t₃)+786n. Using n(n−1)=14t₄+2(D+3t₃)+6 proves the asserted inequality.

## Remaining implementation boundary

The upstream declarations give actual affine chamber cardinalities. To instantiate the finite square and polygon interfaces one still needs the incidence of successive finite intersection parameters with chamber boundary edges, the cyclic order of sectors, and the correspondence from sign-flip walls to those edges. The proof of `card_chambers_split_by_line` already constructs the sign pattern `patOfCut` for a cut of the ordered line parameters. Its local `hpat_spec` proves that a parameter off the vertex set realizes that pattern on the other lines, using `evalL_linePt_eq_mul_sub`. These witnesses occur at lines 469–480 of the pinned sibling source; the exported theorem states a cardinal equality. Exposing the existing witnesses would identify open intervals with their sign patterns. The per-line count in `sum_walls_eq` supplies the paired sides. One still has to relate the sides across consecutive parameters at a vertex to the required cyclic sectors. See [the original proof](https://github.com/lefttosolve2/open-math-agents/blob/def3976f019e278b2142b7f9f83e6916f1589aff/proofs/Erdos101.erdos_101.R22.H1.lean#L448-L490). The acceptance of the sibling file supplies no type-check of this new bridge. At the level of the registered problem, even a full affine bridge would establish only a fixed interval of tolerances.

## Explicit wall chambers and local sign changes

[WallCuts.lean](deletion/WallCuts.lean) gives the two chambers at a nonvertex point of an actual affine line using the sibling's definitions of `chambers`, `walls`, and `flipC`. Opposite normal displacements realize both chambers. When the parameter crosses a single vertex the labels that change are exactly the other lines through that vertex. Twenty-six declarations passed on Lean 4.36.0 with Mathlib against the original definitions and supporting lemmas. Two version deprecation warnings came from the unmodified sibling excerpt. The [receipt](WALL-CUTS-CHECK.json) pins the exact input; [the preparation script](prepare-wall-check.py) also constructs a replay with the entire untouched sibling. Constructing cyclic face boundaries and certifying the chamber incidence tallies for the full set remain necessary.

The new `closure_iff_sector` identifies every actual chamber whose topological closure contains x with the sign pattern of a regular real direction from x. Conversely every regular direction realizes a chamber, via `sector_realized`. The proof uses a normal displacement for the two sides of a wall and a segment to an interior witness for the closure implication. At a vertex, antipodal directions reverse exactly the signs of the incident lines. These facts furnish the local chamber correspondence without assuming a combinatorial embedding. The exact number of incident chambers is now also proved. In `incident_chambers` the signs on the lines through x give an asymptotic sign pattern of that subarrangement, and all nonincident signs are fixed. Adding those fixed signs is injective. Applying the accepted sibling's `card_asymp_eq` to the incident subarrangement proves `incident_chamber_count`: if k≥1 nonparallel lines meet at x, exactly 2k actual chamber closures contain x. In particular, a quadruple vertex belongs to eight chambers. The restriction of actual walls to the lines through x agrees with the walls of the local pencil. The accepted aggregate wall formula and individual two-wall lower bound then force each pencil sector to have precisely two walls. Consequently each actual incident chamber has exactly two walls through x when k≥2. The verified `incident_wall_walk` constructs a path through actual walls joining any two incident chambers, with length equal to their number of differing line signs. `wall_walk_lower_bound` shows that no shorter path exists. `antipodal_wall_distance` proves that opposite directions are exactly k wall crossings apart. Thus at a quadruple point the local graph has eight chambers, is connected, has exactly two incident walls per chamber, and antipodal sectors are at distance four. A consistent choice of cyclic orientation along adjoining vertices, the global face traversal, and its accounting identities still have to be provided to the finite bound.

`exact_edge_chambers` proves equality of finite sets for a closed line interval containing no interior intersection. Exactly the two explicit chambers at an interior parameter have closures containing the *whole interval*, including both endpoints even at higher multiplicity. This transports the same side chambers between consecutive vertices. The result uses the nonparallel hypotheses of the accepted affine dualization and allows any endpoint equalities. It gives a concrete input to the remaining global boundary traversal.
