# Uniform sixteen-colour templates

Every tetrahedron-free uniform sixteen-colour template has score **B ≤ 758** and ordered edge density at most **1137/2048 < 5/9**. The cycle with part sizes 5,5,6 gives B = 755. The exact maximum remains in [755,758].

The [standalone eleven-hole census](eleven-hole-exclusion/README.md) establishes that a 13-colour subtemplate with at most eleven nonfork missing triples has at most 171 ordinary triples. The missing-triple restriction survives vertex deletion. Double counting successive one-point deletions gives the upper bounds 217, 271 and 333 at orders 14, 15 and 16 under this restriction. At 334 ordinary triples and 91 directions the fork count forces at most eleven such holes, excluding the last candidate with score at least 759. The census starts from all five-point bitsets and its clean native replay exited zero. See [execution receipt](../../verification/dec6/eleven-hole-exclusion.json).

At 335 ordinary triples, the [complete ordinary classification](../sixteen/ordinary335-classes/RESULT.md) recovers precisely 958 classes. Every class admits exactly 85 directions at maximum, giving score 755. With one positive real colour weight varying and the other fifteen equal, the density stays strictly below 5/9 on all these classes. See [the continuum calculation](../sixteen/one-weight-335/RESULT.md).

These finite bounds concern templates with sixteen equally likely colours, except for the stated one-weight extension. The limiting density of unrestricted tetrahedron-free hypergraphs remains open.

## Earlier reductions

The fourteen-to-fifteen transfer in the adjacent directory gives a sharp ordered density 5/9 on fifteen colours. For sixteen colours, exceeding 5/9 requires B=2E+A≥759. For E≤332 the convex fork count E+Σ binom(dᵢ,2)≤560 rules this out. Indeed at E=332 one would need 95 arcs, whose minimum fork cost is 235, exceeding 560−332; reducing E by one adds two required arcs and increases the deficit. The historical ordinary catalogue has maximum 335 at this order. The 958 supplied optimum ordinary skeletons at E=335 were each independently tetrahedron-tested and tested for A≥89, with zero successes in 4670 recursive nodes.

## Exclusion at 333 ordinary triples

It suffices to test exactly 93 arcs, since removing directions preserves legality. There are 27 blank pairs. Set dᵥ=6+uᵥ and let h count missing ordinary triples that are not forks. Then Σu=−3 and Σu²=7−2h, so 0≤h≤2. Set L=Σ max(−u,0). Since 2L−3=Σ|u|≤Σu²≤7, one has L≤5. In particular each d is at least 4, so every blank degree b is at most 11.

The ordinary deletion on fifteen vertices has at most 275 edges, hence every vertex of this sixteen-colour template has ordinary degree at least 58. Writing hᵥ for the number of exceptional missing triples incident with v and using the unique sources of incident forks, its ordinary degree equals
`45+5bᵥ−uᵥ(uᵥ+1)/2−Σ(i→v)uᵢ−hᵥ`.
This is at most 45+5bᵥ+L. Thus bᵥ≥2 everywhere. A subset avoiding the h exceptional triples is fork-covered on every four vertices; the blank graph on it has at most as many edges as vertices by the pseudoforest theorem in ../uniform-fourteen/blank-pseudoforest.md.

If h=0 the full 27 blank edges exceed 16. If h=1, deletion of a vertex of its exceptional triple must remove at least 27−15=12 blank edges, which exceeds the maximum degree 11. The same argument excludes a vertex common to both exceptional triples at h=2. If the two triples are disjoint, deleting one vertex from each must remove at least 27−14=13 blank edges. The two minimum blank degrees on these triples therefore sum to at least 13, accounting for at least 39 blank incidences there. The other ten vertices contribute at least 20 further incidences, but the total is 54.

Thus a counterexample to the sixteen-colour 5/9 bound would require **E=334 and A≥91**. The balanced 5,5,6 construction gives B=755. The 334-edge case is still open here.

The exact fourteen-colour bound improves the global sixteen-colour score interval to 755≤B≤760. Every possible violation of 5/9 has exactly 334 ordinary triples and either 91 or 92 directions. The deletion inequalities are in residual-334.md.

The pointwise pair-deletion and cover argument in score760/RESULT.md excludes 92 directions. The score interval is now 755–759, with a single remaining candidate above 5/9. Its independent orbit verifier covers all 41,698,891,230,360 labelled six-triple systems.

The remaining 91-direction case has between five and eleven nonfork exceptional triples. Every point misses at least two of them. A separate finite check exhausts the seven possible four-triple types after the cover reductions. See residual-91-holes.md.

The global conclusions use the explicit ordinary input coverage assumptions recorded in ../uniform-fourteen/RESULT.md, including the 4,974-parent generation of all 13,577 size-173 classes.

The fourteen-vertex premise now has its own complete native predecessor enumeration. The numerical sixteen-vertex maximum and the covering inputs for larger ordinary skeletons retain the provenance described above.

The ordinary maximum 335 now also has an independent native derivation in [ordinary336-exclusion](../sixteen/ordinary336-exclusion/RESULT16.md). The exhaustive sixteen-vertex orientation test at 335 continues to depend on completeness of the historical 958-type roster. The new numerical derivation does not classify those maximizers.

Using the ordinary seventeen-vertex upper bound 405, the [five-hole obstruction](five-holes/FIVE-HOLES.md) improves the necessary range to **six through eleven**. An exact integer search and an independent dynamic program eliminate all 4,826 assignments from the five-hole census.
