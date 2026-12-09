# Removing an unused palette label

The two exports in PaletteCompression.lean remove one label from a measured finite palette while keeping the site map. The main result takes a positive target palette size, a coloring into Fin (k + 1), an omitted upper-edge label, an injective real palette, and all upper-edge measurements. It returns a coloring into Fin k, an injective restricted palette, the same measurements, and an explicit restoration equation through the omitted label's Fin.succAbove map.

The second export accepts the missing-label hypothesis on normalized off-diagonal labels. The six-site consumer specializes n and k to 6. A total coloring requires values on the diagonal as well. Those entries use the first target label when the old entry equals the omitted label.

The construction uses Fin.exists_succAbove_eq and Fin.succAbove_right_injective from Mathlib/Data/Fin/SuccPred.lean at commit0df444a360eaa60ab8c11dca51a86af692955474. These cover every pivot, including the first and last palette labels. Injectivity of the site map is unnecessary for the measured-palette result.

Both exported proofs are complete source with zero proof holes and zero custom axioms. Native compilation and axiom reports remain pending. The required toolchain is the fleet's pinned Lean4.33.1 and Mathlib revision above.
