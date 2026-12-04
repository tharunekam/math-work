import W34MixedTriples

/-!
# Incidence counts for strictly sorted pairs

Sorting the pair with one fixed element identifies its incident pairs with the
ambient set after erasing that element.
-/

open scoped BigOperators

namespace W34PairIncidence

open W34MixedTriples

def incidentPairs (A : Finset ℕ) (x : ℕ) : Finset (ℕ × ℕ) :=
  (strictPairs A).filter (fun p => p.1 = x ∨ p.2 = x)

theorem sortedPair_injective (x : ℕ) :
    Function.Injective (fun y : ℕ => (min x y, max x y)) := by
  intro y z h
  have hs := congrArg (fun p : ℕ × ℕ => p.1 + p.2) h
  change min x y + max x y = min x z + max x z at hs
  simp only [min_add_max] at hs
  omega

theorem incidentPairs_eq_image {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    incidentPairs A x =
      (A.erase x).image (fun y : ℕ => (min x y, max x y)) := by
  ext p
  rcases p with ⟨a, b⟩
  constructor
  · intro hp
    rcases Finset.mem_filter.mp hp with ⟨hpS, hcover⟩
    rcases Finset.mem_filter.mp hpS with ⟨hpA, hab⟩
    rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
    dsimp only at hcover hab
    rcases hcover with hax | hbx
    · subst a
      apply Finset.mem_image.mpr
      refine ⟨b, Finset.mem_erase.mpr ⟨Ne.symm (ne_of_lt hab), hb⟩, ?_⟩
      simp [min_eq_left (le_of_lt hab), max_eq_right (le_of_lt hab)]
    · subst b
      apply Finset.mem_image.mpr
      refine ⟨a, Finset.mem_erase.mpr ⟨ne_of_lt hab, ha⟩, ?_⟩
      simp [min_eq_right (le_of_lt hab), max_eq_left (le_of_lt hab)]
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨y, hy, hp⟩
    rcases Finset.mem_erase.mp hy with ⟨hyx, hyA⟩
    rw [← hp]
    rcases lt_or_gt_of_ne (Ne.symm hyx) with hxy | hyx'
    · simp only [min_eq_left (le_of_lt hxy), max_eq_right (le_of_lt hxy)]
      apply Finset.mem_filter.mpr
      refine ⟨?_, Or.inl rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hyA⟩, hxy⟩
    · simp only [min_eq_right (le_of_lt hyx'), max_eq_left (le_of_lt hyx')]
      apply Finset.mem_filter.mpr
      refine ⟨?_, Or.inr rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hyA, hx⟩, hyx'⟩

theorem card_incidentPairs_of_mem {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) :
    (incidentPairs A x).card = A.card - 1 := by
  rw [incidentPairs_eq_image hx,
    Finset.card_image_of_injective (A.erase x) (sortedPair_injective x),
    Finset.card_erase_of_mem hx]

theorem incidentPairs_eq_empty_of_not_mem {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) :
    incidentPairs A x = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨hpS, hcover⟩
  rcases Finset.mem_filter.mp hpS with ⟨hpA, _⟩
  rcases Finset.mem_product.mp hpA with ⟨ha, hb⟩
  rcases hcover with hax | hbx
  · exact hx (hax ▸ ha)
  · exact hx (hbx ▸ hb)

theorem card_incidentPairs_of_not_mem {A : Finset ℕ} {x : ℕ} (hx : x ∉ A) :
    (incidentPairs A x).card = 0 := by
  rw [incidentPairs_eq_empty_of_not_mem hx, Finset.card_empty]

end W34PairIncidence
