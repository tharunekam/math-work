namespace Fleet661

/-- If each bad constraint excludes a single slot, a larger slot set has a survivor. -/
theorem clean_tail_surviving_slot {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (P : Finset β) (bad : β → α)
    (h : P.card < S.card) : ∃ s ∈ S, ∀ p ∈ P, s ≠ bad p := by
  classical
  by_contra hh
  push_neg at hh
  have hsub : S ⊆ P.image bad := by
    intro s hs
    obtain ⟨p,hp,he⟩ := hh s hs
    exact Finset.mem_image.mpr ⟨p,hp,he.symm⟩
  have hc : S.card ≤ P.card :=
    (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-- Two bounded component norms bound their reduced difference norm. -/
theorem clean_tail_reduced_norm_bound (x y u v H P : ℝ)
    (h1 : x^2+y^2 ≤ H^2*P) (h2 : u^2+v^2 ≤ H^2*P) :
    (x-u)^2+(y-v)^2 ≤ 4*H^2*P := by
  nlinarith only [h1,h2,sq_nonneg (x+u),sq_nonneg (y+v)]

/-- A prime larger than a positive reduced norm cannot divide it. -/
theorem clean_tail_large_divisor_impossible (p L C : ℕ)
    (hL : 0<L) (hcap : L≤C) (hp : C<p) (hdiv : p∣L) : False := by
  have hd := Nat.le_of_dvd hL hdiv
  omega

end Fleet661
