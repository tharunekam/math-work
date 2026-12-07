import PositiveChain
import OMAStatements.S_oeis_a087597

namespace A087597.CatalogChain
open OMA.S_oeis_a087597

private theorem asTri {z : Nat} (h : IsTriangular z) : TableBridge.Tri z :=
  h.elim (fun k hk => ⟨k, hk.symm⟩)

theorem two_extensions (z : Nat) :
    (0 < z / 100 ∧ z / 100 ∈ a087597Set ∧ z / 10 ∈ a087597Set ∧ z ∈ a087597Set) ↔
    z = 105 ∨ z = 666 := by
  constructor
  · intro ⟨pos, first, middle, last⟩
    obtain h | h | h := PositiveChain.triangle_chain_candidates pos
      (asTri first.1) (asTri middle.1) (asTri last.1)
    · exact Or.inl h
    · obtain ⟨k, hk⟩ := asTri last.2
      rw [h, show a040115 153 = 42 by decide] at hk
      exact False.elim (ChainGeometry.triangle_ne_42 k hk)
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨by decide, ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨4, by decide⟩, ⟨1, by decide⟩⟩, ⟨⟨14, by decide⟩, ⟨5, by decide⟩⟩⟩
    · exact ⟨by decide, ⟨⟨3, by decide⟩, ⟨0, by decide⟩⟩,
        ⟨⟨11, by decide⟩, ⟨0, by decide⟩⟩, ⟨⟨36, by decide⟩, ⟨0, by decide⟩⟩⟩

#print axioms two_extensions
end A087597.CatalogChain
