import DirectionIncidence
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

namespace Erdos132.DirectionIncidence.Directions

variable {α κ : Type} [Fintype α] [Fintype κ] (I : Directions α κ)

/-- A noncollinear finite configuration with D direction classes has at most
(D−1)² sites. The square is attained by affine planes over finite fields. -/
theorem card_le_directions (p q r : α) (distinct : p ≠ q)
    (outside : ¬ I.line (I.direction p q) p r) :
    Fintype.card α ≤ (Fintype.card κ - 1)^2 := by
  classical
  let δ := I.direction p q
  let D := (Finset.univ : Finset κ).erase δ
  obtain ⟨f, hf⟩ := I.inject_into_direction_pairs p q r distinct outside
  let mark (a : {d : κ // d ≠ δ}) : ↥D :=
    ⟨a.val, Finset.mem_erase.mpr ⟨a.property, Finset.mem_univ _⟩⟩
  let pair (x : α) : ↥D × ↥D := (mark (f x).1, mark (f x).2)
  have inj : Function.Injective pair := by
    intro x y h
    apply hf x y
    apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun z : ↥D × ↥D => z.1.val) h
    · apply Subtype.ext
      exact congrArg (fun z : ↥D × ↥D => z.2.val) h
  have bound := Fintype.card_le_of_injective pair inj
  simpa [D, Finset.card_erase_of_mem (Finset.mem_univ δ), pow_two] using bound

end Erdos132.DirectionIncidence.Directions

#print axioms Erdos132.DirectionIncidence.Directions.card_le_directions
