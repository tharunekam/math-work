import RelativeChains

/-!
# Preserving unused ridge coordinates and filling away from a family of ridges

These are integral-chain ingredients of the covering-family argument in W112.
Every filling is indexed by actual subsets of the original vertex set.
-/
namespace W112.CoverChains

open OMA.S_mo_364725 OMA.R_mo_364725_R2 W112.RelativeChains

variable {m p : ℕ}

/-- An unused ridge belongs to no old top face. Its coefficient is determined
by the coefficients outside the complex on a full-simplex cycle. -/
theorem unused_coordinate_unique {X : Family m} (ac : Acyclic X) (r : Face m)
    (unused : ∀ v : Fin m, v ∉ r → insert v r ∉ X)
    {z w : Face m → ℤ} (gz : Grade (p+2) z) (gw : Grade (p+2) w)
    (cz : ∀ s, bd z s = 0) (cw : ∀ s, bd w s = 0)
    (agrees : ∀ s, s ∉ X → z s = w s) : z r = w r := by
  let d : Face m → ℤ := fun s => z s + (-1) * w s
  have hd : IsChain X (p+1) d := by
    intro s hn
    constructor
    · by_contra hx
      apply hn
      change z s + (-1) * w s = 0
      rw [agrees s hx]
      ring
    · by_cases h : z s = 0
      · apply gw
        intro hw
        exact hn (by simp [d,h,hw])
      · exact gz _ h
  have closed (s : Face m) : bd d s = 0 := by
    change bd (fun t => z t + (-1) * w t) s = 0
    rw [bd_add_mul, cz, cw]
    ring
  obtain ⟨f, hf, fills⟩ := ac (p+1) d hd closed
  have hzero : bd f r = 0 := by
    unfold bd
    apply Finset.sum_eq_zero
    intro v hv
    have hx := unused v (Finset.mem_sdiff.mp hv).2
    have h0 : f (insert v r) = 0 := by
      by_contra hn
      exact hx (hf _ hn).1
    rw [h0, mul_zero]
  have hd0 := (fills r).symm.trans hzero
  change z r + (-1) * w r = 0 at hd0
  omega

/-- A graded cycle with zero coordinates on R has an integral filling using
only simplices that contain no member of R, when a common outside vertex exists. -/
theorem fill_avoiding_ridges (a : Fin m) (R : Family m)
    (degrees : ∀ r ∈ R, r.card = p+2) (off : ∀ r ∈ R, a ∉ r)
    (z : Face m → ℤ) (gz : Grade (p+2) z) (closed : ∀ t, bd z t = 0)
    (zeroR : ∀ r ∈ R, z r = 0) :
    ∃ f : Face m → ℤ, Grade (p+3) f ∧ (∀ t, bd f t = z t) ∧
      ∀ t, (∃ r ∈ R, r ⊆ t) → f t = 0 := by
  classical
  let A : Family m := Finset.univ.filter (fun t : Face m => ∀ r ∈ R, ¬ r ⊆ t)
  have cone (s : Face m) (hs : s ∈ A) : insert a s ∈ A := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro r hr hsub
    apply (Finset.mem_filter.mp hs).2 r hr
    intro v hv
    exact (Finset.mem_insert.mp (hsub hv)).resolve_left (fun e => off _ hr (e ▸ hv))
  have chain : IsChain A (p+1) z := by
    intro s hs
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, gz _ hs⟩
    intro r hr hsub
    have eq : r = s := Finset.eq_of_subset_of_card_le hsub (by rw [degrees _ hr, gz _ hs])
    exact hs (eq ▸ zeroR r hr)
  obtain ⟨f, hf, hfill⟩ := (acyclic_cone a cone) (p+1) z chain closed
  refine ⟨f, fun s hs => (hf s hs).2, hfill, ?_⟩
  rintro t ⟨r, hr, hsub⟩
  by_contra h
  exact (Finset.mem_filter.mp (hf t h).1).2 r hr hsub

/-- The top simplex formed by adding the outside vertex gives one signed
unit coordinate on R and zero on every other member. -/
theorem apex_unit_section (a : Fin m) {r s : Face m} (hr : a ∉ r) (hs : a ∉ s) :
    bd (fun t : Face m => if t = insert a r then sgn (insert a r) a else 0) s =
      if s = r then 1 else 0 := by
  classical
  let f : Face m → ℤ := fun t => if t = insert a r then sgn (insert a r) a else 0
  have hsup (t : Face m) (ht : a ∉ t) : f t = 0 := by
    have hne : t ≠ insert a r := fun h => ht (h ▸ Finset.mem_insert_self _ _)
    simp [f, hne]
  change bd f s = _
  rw [bd_apex_supported a f hsup hs]
  by_cases h : s = r
  · subst s
    simp [f, sgn_square]
  · have hne : insert a s ≠ insert a r := by
      intro hsame
      have e := congrArg (fun t : Face m => t.erase a) hsame
      apply h
      simpa [hs, hr] using e
    simp [f, h, hne]

end W112.CoverChains
