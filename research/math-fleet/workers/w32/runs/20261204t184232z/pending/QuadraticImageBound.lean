/-!
Finite-image bound for the w32 research packet.
Append after the existing Fleet661 declarations.
This candidate has not yet been compiled.
-/

namespace Fleet661

/-- A shifted squared-distance function takes each value at most twice. -/
theorem card_le_two_mul_card_image_shifted_square
    (S : Finset ℝ) (u v : ℝ) :
    S.card ≤ 2 * (S.image (fun x => u ^ 2 + (x - v) ^ 2)).card := by
  classical
  refine Finset.card_le_mul_card_image S 2 ?_
  intro b hb
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp hb
  have hsubset :
      S.filter (fun x => u ^ 2 + (x - v) ^ 2 = b) ⊆
        ({a, 2 * v - a} : Finset ℝ) := by
    intro x hx
    have hxvalue : u ^ 2 + (x - v) ^ 2 = b :=
      (Finset.mem_filter.mp hx).2
    have hfactor : (x - a) * (x + a - 2 * v) = 0 := by
      linear_combination hxvalue - ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases mul_eq_zero.mp hfactor with hleft | hright
    · exact Or.inl (sub_eq_zero.mp hleft)
    · right
      linarith only [hright]
  exact (Finset.card_le_card hsubset).trans Finset.card_le_two

end Fleet661
