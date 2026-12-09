module
public import SixSupport12Finite

@[expose] public section
namespace E19Twelve

/-- The six large lines and the uncovered doubles specified semantically by the
canonical pencil admit a proper twelve-coloring of their intersection graph. -/
theorem six_canonical_coloring {V : Type} (inc : V → Fin 13 → Bool)
    (extensional : ∀ a b, (∀ u, inc a u = inc b u) → a = b)
    (block : ∀ a, (∃ r : Fin 6, ∀ u, inc a u = (standardPencilMask r).testBit u.val) ∨
      (∃ i j : Fin 13, i < j ∧
        (∀ r : Fin 6, ¬ ((standardPencilMask r).testBit i.val = true ∧
                         (standardPencilMask r).testBit j.val = true)) ∧
        ∀ u, inc a u = decide (u = i ∨ u = j))) :
    ∃ color : V → Fin 12, ∀ a b, a ≠ b →
      (∃ u, inc a u = true ∧ inc b u = true) → color a ≠ color b := by
  apply six_mask_coloring inc extensional
  intro a
  rcases block a with ⟨r, hr⟩ | ⟨i, j, lt, free, hpair⟩
  · obtain ⟨k, hk⟩ := six_large_indices r
    exact ⟨k, fun u => (hr u).trans (congrArg (fun m : Nat => m.testBit u.val) hk.symm)⟩
  · obtain ⟨k, hk⟩ := six_double_indices i j lt free
    exact ⟨k, fun u => (hpair u).trans (hk u).symm⟩

#print axioms six_canonical_coloring
end E19Twelve
