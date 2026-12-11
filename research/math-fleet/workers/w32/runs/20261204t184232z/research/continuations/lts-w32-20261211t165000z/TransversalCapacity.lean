import Mathlib

namespace Fleet661

/-- The parity of a valuation identifies the unique one of two adjacent values. -/
theorem transversal_rounding_value (a v e : ℕ)
    (h₁ : a ≤ v) (h₂ : v ≤ a+1) (he : e ≤ 1) (hp : v % 2 = e) :
    v = e + 2*((a+1-e)/2) := by
  omega

/-- The count of extra factors after paying for dirty mismatch rows. -/
theorem transversal_double_budget (g z d b : ℕ) (hz : z ≤ g)
    (h : d+(g-z) ≤ g+b) : d ≤ z+b := by
  omega

/-- A zero row cannot be a common row. -/
theorem transversal_zero_forces_mismatch {I : Type*} (j i : I) (p q v : ℕ)
    (hcommon : i ≠ j → p ∣ v ∨ q ∣ v)
    (hp : ¬ p ∣ v) (hq : ¬ q ∣ v) : i=j := by
  by_contra h
  rcases hcommon h with hp' | hq'
  · exact hp hp'
  · exact hq hq'

/-- Fixed bits outside the double rows and the mismatch row give a finite capacity. -/
theorem transversal_group_capacity {X I : Type*} [DecidableEq I]
    (S : Finset X) (j : X → I) (bit : X → I → Bool)
    (C D : Finset I) (base : I → Bool)
    (hj : ∀ x ∈ S, j x ∈ C)
    (hfixed : ∀ x ∈ S, ∀ i, i ≠ j x → i ∉ D → bit x i = base i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, j x = j y →
      (∀ i, i ≠ j x → bit x i = bit y i) → x=y) :
    S.card ≤ C.card * 2^D.card := by
  classical
  let mask : X → Finset I := fun x => D.filter (fun i => i ≠ j x ∧ bit x i = true)
  calc
    _ ≤ (C.product D.powerset).card := by
      apply Finset.card_le_card_of_injOn (fun x => (j x, mask x))
      · intro x hx
        exact Finset.mem_product.mpr ⟨hj x hx,
          Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
      · intro x hx y hy h
        have hjxy : j x = j y := congrArg Prod.fst h
        have hmxy : mask x = mask y := congrArg Prod.snd h
        apply hinj x hx y hy hjxy
        intro i hi
        have hiy : i ≠ j y := by
          rw [← hjxy]
          exact hi
        by_cases hd : i ∈ D
        · have hm : (i ∈ mask x) ↔ (i ∈ mask y) := by rw [hmxy]
          have he : (bit x i = true) ↔ (bit y i = true) := by
            simpa [mask, hd, hi, hiy] using hm
          cases h₁ : bit x i <;> cases h₂ : bit y i <;> simp_all
        · exact (hfixed x hx i hi hd).trans (hfixed y hy i hiy hd).symm
    _ = C.card * D.powerset.card := Finset.card_product _ _
    _ = _ := by rw [Finset.card_powerset]

end Fleet661
