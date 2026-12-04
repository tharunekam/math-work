# Root review of the eight-step exclusion at eighteen sites

Frozen input: `../matching_rigidity/eight_step_chain.md`, SHA256 `a03847ee1ff3dd02845455bc256e44dde89bce8c49c9b7bce2791fef452ebccb`; exact script `eight_arc_pin.py`, SHA256 `d8d330927cf6f17de5bdddb43153fdfec78a7d802383f8c3e687d99313c0751f`.

I checked the complete chain-to-arc argument and read the verifier. The external convex equality input is applicable: Fishburn's classification for even order at least8 gives the regular polygon or the regular polygon of one larger order with a vertex deleted. Both are concyclic. This was verified against the primary publisher abstract, DOI10.1016/0925-7721(94)00020-V. The odd equality case is regular. A noncentral interior pin sees at least half the circle sites in distinct lengths, all below the diameter; the center exception for the odd grid supplies a new radius. These facts give at most fifteen exposed diameter endpoints, hence at least three diameter-isolated sites.

An entire diameter inside the open eight-step sector could not cross the chosen terminal diameter. Thus all one-end extensions of an internal subchord strictly increase its rank. The saturated chain makes every chord rank equal to its step count. Equal consecutive sides and two-step chords on a strictly convex arc force one rotation. Successively imposing C_t<C_(t+1), starting with0<theta<pi, excludes later positive sine intervals and yields theta<2pi/13 without an unwarranted assumption that the final arc lies in a semicircle.

A repeated spoke to a circle puts a noncentral pin on one of the thirteen perpendicular-bisector axes. Reversal reduces these to seven axes, with a signed real radius allowing both directions. The chosen two anchor projections differ throughout the required angle interval, so their old spoke values differ. All294 ordered assignments are therefore included. The numerator and denominator formulas are correct. The factors removed from the initial squarefree polynomial express only a zero denominator, zero radius, radius±1, or theta=0. They cannot remove an eligible off-circle, noncentral pin. Taking products modulo the current polynomial and then gcds retains every necessary common root.

I replayed `python research/resume_20261204/matching_rigidity/eight_arc_pin.py`; it exited0 and printed:

    cases 294 nonconstant final gcds 0 real interior roots 0

No real-root bound is needed for the conclusion because every final gcd is constant. The auxiliary97/50 lower endpoint in the unused residual-root diagnostic is not used to exclude any surviving polynomial.

There are then at least two additional circular isolated sites. Comparison to the first arc site places each on the same integer rotation orbit. An extra index cannot meet all eight old-chord constraints in an infinite orbit or in any finite orbit of order at least16. The strict angle bound leaves precisely the basic order14 or15 grid. With at least ten grid sites, all seven grid chords occur. Any noncentral off-circle pin has at least five different spokes, including at least four old lengths, and a repeated spoke. The exact grid certificate from checkpoint12 gives maximum old overlaps[2,1] in order14 and[2,2] in order15 for the two axis parities; these were also independently verified there. The contradiction is valid.

The graph conclusions use full diameter structure: fifteen endpoints either have a leaf with two chains totaling15, or form a bare odd cycle. At fourteen endpoints the block of diameter neighbors must contain opposite index7, giving a perfect diameter matching. Additional diameter edges are allowed; this is not an induced-matching claim.

Verdict: the seven-step cap and at-most-fourteen-endpoint conclusion pass this review. They leave fourteen-endpoint graphs with extra diameter edges and all smaller endpoint counts unresolved. The original all-cardinality problem is not solved.
