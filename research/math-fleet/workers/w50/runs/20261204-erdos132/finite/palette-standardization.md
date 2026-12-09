# Standardizing an embedded palette

PaletteRefinement.exists_standardizing_permutation takes a color injection e from Fin a into Fin b and a≤b. It returns a permutation of all b labels that sends each e i to Fin.castLE size_bound i.

The construction prescribes the inverse of e on its image, followed by the standard inclusion into Fin b. The existing extend_partial lemma fills the complement. The resulting injection from Fin b to itself is surjective because the type is finite, giving a permutation.

This covers empty source palettes, a=b, and every choice of unused target labels. For six labels embedded into seven, it places the old labels at0 through5 and the remaining target label at6. It supports the ambient physical lifting of the six-core observer exclusions.

The implementation reuses extend_partial and the existing finite-bijection construction. Fin.castLE_injective was read from Mathlib/Data/Fin/SuccPred.lean at0df444a360eaa60ab8c11dca51a86af692955474. All three PaletteRefinement exports have complete source with zero proof holes. Native compilation and axiom reporting remain pending.
