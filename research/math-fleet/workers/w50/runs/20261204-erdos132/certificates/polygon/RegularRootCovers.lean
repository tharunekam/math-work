import RegularRootParameters

namespace Erdos132.RegularRootParameters

/-- All un-erased polygon vertices, including the identity, in residue order. -/
theorem root_value_range {n : ℕ} (hn : 0 < n) :
    Set.range (@rootValue n) = Set.range (direction n 0) := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [range_direction_zero hn]
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact rootValue_pow u
  · intro h
    have hz : z ^ n = 1 := h
    exact ⟨rootsOfUnity.mkOfPowEq z hz, rfl⟩

/-- Base-group formulation for an arbitrary phase of order dividing twice the polygon order. -/
theorem phase_cosets {n : ℕ} (hn : 0 < n) (t : ℂ) (ht : t ^ (2*n) = 1) :
    (fun z : ℂ => t*z) '' powerRoots n = Set.range (direction n 0) ∨
    (fun z : ℂ => t*z) '' powerRoots n = Set.range (direction n 1) := by
  have image_eq : Set.range (fun q : rootsOfUnity n ℂ × rootsOfUnity n ℂ =>
      t * quotientValue q) = (fun z : ℂ => t*z) '' powerRoots n := by
    rw [← quotient_roots (m := n) hn (dvd_refl n)]
    ext z
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨quotientValue q, ⟨q, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ⟨q, rfl⟩
  simpa only [image_eq] using quotient_coset_or hn (dvd_refl n) t ht

/-- The two cosets are the group itself and the translate by exp(π i / n). -/
theorem phase_root_cosets {n : ℕ} (hn : 0 < n) (t : ℂ) (ht : t ^ (2*n) = 1) :
    (fun z : ℂ => t*z) '' powerRoots n = powerRoots n ∨
    (fun z : ℂ => t*z) '' powerRoots n =
      (fun z : ℂ => halfTurn n*z) '' powerRoots n := by
  rcases phase_cosets hn t ht with h | h
  · exact Or.inl (h.trans (range_direction_zero hn))
  · right
    have hne : halfTurn n ≠ 0 := Complex.exp_ne_zero _
    rw [h, range_direction_one hn, translated_powerRoots n (halfTurn n) hne,
      halfTurn_pow hn]

end Erdos132.RegularRootParameters
#print axioms Erdos132.RegularRootParameters.root_value_range
#print axioms Erdos132.RegularRootParameters.phase_cosets
#print axioms Erdos132.RegularRootParameters.phase_root_cosets
