# Refining a measured finite palette

The module PaletteRefinement.lean supplies a bridge between two colour encodings of the same ordered planar sites. Their injective real palettes may assign arbitrary distinct values to unused colours. The source palette has a colours, the target palette has b colours, and a≤b.

For each used source colour, any edge carrying it determines a target colour with the same measured squared distance. Injectivity of the two real palettes makes that assignment well defined and injective. The proof chooses one such target colour for each used source colour.

If s colours are used, the unused source and available target palettes have sizes a−s and b−s. The cardinality inequality supplies an embedding between those complements. Combining it with the prescribed map gives an injection on every source colour. Every measured edge retains its target label. The resulting PatternRestriction.Embedding has the identity site embedding.

The construction covers the empty used palette and palettes whose every colour is used. The unused colours occupy distinct available target slots.

The second export reindex converts an equal-size site embedding into its inverse site permutation. For distinct target sites i,j, the target label equals the colour embedding applied to the source label at the two inverse images. The colour palette sizes may differ.

The finite regression exhausts all subsets and partial injections for 0≤a≤b≤7, completes each by the ascending unused target labels, and verifies injectivity and preservation of every prescribed value. It also checks the inverse-permutation edge identity for every permutation through seven sites. An explicit padded example uses x=[1,99] and y=[42,1,50], where the used source colour maps to the target value1 and the unused source colour maps to the target value42.

The completed regression contains 201,516 partial injections, including 185,444 padded cases and 36 empty supports. All 5,914 site permutations through seven sites satisfy 236,008 directed-edge checks. Independent source reviews are recorded at 812f214d and 67a3d73333e4d85cad7faa1ccc2177885f17c2e6. Native Lean acceptance remains pending.
