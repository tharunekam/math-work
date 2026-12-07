import W868Draft.ResidualLabels

set_option autoImplicit false
set_option warningAsError true

namespace W868.MixedLabels

open W868.ResidualLabels

variable {E L γ : Type*}

/-- A finite prescription factors through a binary sequence map as soon as
coordinates with equal sequences have the same prescribed value. -/
theorem label_of_fibers [Inhabited γ] (h : L → ℕ → Bool)
    (s : Finset L) (v : L → γ) (fib : ∀ x ∈ s, ∀ y ∈ s, h x = h y → v x = v y) :
    ∃ c : Code γ, ∀ x ∈ s, label h c x = v x := by
  classical
  let u := s.image h
  let w (t : ℕ → Bool) : γ :=
    if a : ∃ x ∈ s, h x = t then v (Classical.choose a) else default
  obtain ⟨c, hc⟩ := exists_label id u Function.injective_id.injOn w
  refine ⟨c, ?_⟩
  intro x hx
  have he := hc (h x) (Finset.mem_image_of_mem h hx)
  change label id c (h x) = v x
  rw [he]
  unfold w
  split
  next found =>
    obtain ⟨hm, eq⟩ := Classical.choose_spec found
    exact fib _ hm _ hx eq
  next absent => exact (absent ⟨x, hx, rfl⟩).elim

/-- Two coordinates conflict when one finite prescription gives them different
roles. A countable family of global selectors exists exactly when the conflict
graph admits a proper coloring by infinite binary sequences. -/
theorem selectors_iff_real_coloring [Countable γ] [Inhabited γ]
    (s : E → Finset L) (v : E → L → γ) :
    (∃ F : Set (L → γ), F.Countable ∧
      ∀ e, ∃ f ∈ F, ∀ x ∈ s e, f x = v e x) ↔
    ∃ h : L → ℕ → Bool, ∀ e x, x ∈ s e → ∀ y, y ∈ s e →
      v e x ≠ v e y → h x ≠ h y := by
  classical
  constructor
  · rintro ⟨F, hF, match_all⟩
    let _ : Countable F := hF
    obtain ⟨code, inj⟩ := Countable.exists_injective_nat (F × γ)
    let h (x : L) (n : ℕ) : Bool :=
      decide (∃ q : F × γ, code q = n ∧ q.1.val x = q.2)
    refine ⟨h, ?_⟩
    intro e x hx y hy different equal
    obtain ⟨f, hf, fits⟩ := match_all e
    let q : F × γ := (⟨f, hf⟩, v e x)
    have yes : h x (code q) = true := by
      apply decide_eq_true
      exact ⟨q, rfl, fits x hx⟩
    rw [equal] at yes
    obtain ⟨r, same, yr⟩ := of_decide_eq_true yes
    have eq : r = q := inj same
    subst r
    exact different (yr.symm.trans (fits y hy))
  · rintro ⟨h, proper⟩
    refine ⟨Set.range (label h), countable_labels h, ?_⟩
    intro e
    obtain ⟨c, fits⟩ := label_of_fibers h (s e) (v e) (fun x hx y hy same =>
      Classical.byContradiction fun ne => proper e x hx y hy ne same)
    exact ⟨label h c, ⟨c, rfl⟩, fits⟩

end W868.MixedLabels

#print axioms W868.MixedLabels.label_of_fibers
#print axioms W868.MixedLabels.selectors_iff_real_coloring
