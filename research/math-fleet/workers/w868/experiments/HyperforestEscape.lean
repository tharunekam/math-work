import Mathlib

namespace W868.HyperforestEscape

variable {F E : Type*}

/-- A path from an edge to an edge unassigned by the transversal.
A step may use any edge of the face represented at its starting point. -/
inductive ExitPath (r : F → E) (face : F → Finset E) : ℕ → E → Prop where
  | root (x : E) (h : ∀ t, r t ≠ x) : ExitPath r face 0 x
  | step (t : F) (y : E) {n : ℕ} (hy : y ∈ face t) (h : ExitPath r face n y) :
      ExitPath r face (n + 1) (r t)

private theorem unroll {r : F → E} {face : F → Finset E} {n : ℕ} {x : E}
    (h : ExitPath r face n x) :
    (n = 0 ∧ ∀ t, r t ≠ x) ∨
    ∃ m t y, n = m + 1 ∧ x = r t ∧ y ∈ face t ∧ ExitPath r face m y := by
  cases h with
  | root x h => exact Or.inl ⟨rfl, h⟩
  | step t y hy h => exact Or.inr ⟨_, t, y, rfl, rfl, hy, h⟩

/-- Strict Hall expansion prevents a closed set of assigned representatives. -/
theorem exits_exist [Fintype F] [DecidableEq E] {face : F → Finset E} (r : F → E)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∀ x, ∃ n, ExitPath r face n x := by
  classical
  let bad := Finset.univ.filter (fun t : F => ¬ ∃ n, ExitPath r face n (r t))
  have outside (x : E) (hx : ∀ t ∈ bad, r t ≠ x) : ∃ n, ExitPath r face n x := by
    by_cases h : ∃ t, r t = x
    · obtain ⟨t, rfl⟩ := h
      by_contra hbad
      exact hx t (by simpa [bad] using hbad) rfl
    · exact ⟨0, .root x (by simpa only [not_exists] using h)⟩
  by_cases hn : bad.Nonempty
  · have hnot : ¬ bad.biUnion face ⊆ bad.image r := by
      intro h
      have hle := (Finset.card_le_card h).trans Finset.card_image_le
      exact (Nat.not_le_of_gt (expand bad hn)) hle
    obtain ⟨y, hy, hr⟩ := Finset.not_subset.mp hnot
    obtain ⟨t, ht, hy⟩ := Finset.mem_biUnion.mp hy
    obtain ⟨n, he⟩ := outside y (fun s hs heq => hr (Finset.mem_image.mpr ⟨s, hs, heq⟩))
    have hbad : ¬ ∃ k, ExitPath r face k (r t) := (Finset.mem_filter.mp ht).2
    exact (hbad ⟨n + 1, .step t y hy he⟩).elim
  · exact fun x => outside x fun t ht => (hn ⟨t, ht⟩).elim

/-- An injective assignment and strict expansion give an actual two-colouring
by the parity of the shortest escape path from each edge. -/
theorem bicolour_of_transversal [Fintype F] [DecidableEq E] (face : F → Finset E)
    (r : F → E) (hinj : Function.Injective r) (hr : ∀ t, r t ∈ face t)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∃ c : E → Fin 2, ∀ t, ∃ x ∈ face t, ∃ y ∈ face t, c x ≠ c y := by
  classical
  have h := exits_exist r expand
  let d := fun x => Nat.find (h x)
  have shortest (x : E) : ExitPath r face (d x) x := Nat.find_spec (h x)
  let c : E → Fin 2 := fun x => ⟨d x % 2, Nat.mod_lt _ (by decide)⟩
  refine ⟨c, fun t => ?_⟩
  rcases unroll (shortest (r t)) with ⟨_, hroot⟩ | ⟨m, s, y, hm, hs, hy, hpath⟩
  · exact (hroot t rfl).elim
  · have hts : t = s := hinj hs
    subst s
    have h₁ : d y ≤ m := Nat.find_min' (h y) hpath
    have h₂ : d (r t) ≤ d y + 1 := Nat.find_min' (h (r t)) (.step t y hy (shortest y))
    refine ⟨r t, hr t, y, hy, fun heq => ?_⟩
    have eqmod : d (r t) % 2 = d y % 2 := congrArg Fin.val heq
    omega

/-- Every strictly Hall-expanding finite indexed family of finite sets
admits a single colouring making every set nonmonochromatic. -/
theorem bicolour_of_strict_hall [Finite F] [DecidableEq E] (face : F → Finset E)
    (expand : ∀ s : Finset F, s.Nonempty → s.card < (s.biUnion face).card) :
    ∃ c : E → Fin 2, ∀ t, ∃ x ∈ face t, ∃ y ∈ face t, c x ≠ c y := by
  classical
  let _ := Fintype.ofFinite F
  have weak (s : Finset F) : s.card ≤ (s.biUnion face).card := by
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (expand s hs).le
  obtain ⟨r, hi, hr⟩ := HallMarriageTheorem.hall_hard_inductive weak
  exact bicolour_of_transversal face r hi hr expand

end W868.HyperforestEscape

#print axioms W868.HyperforestEscape.exits_exist
#print axioms W868.HyperforestEscape.bicolour_of_transversal
#print axioms W868.HyperforestEscape.bicolour_of_strict_hall
