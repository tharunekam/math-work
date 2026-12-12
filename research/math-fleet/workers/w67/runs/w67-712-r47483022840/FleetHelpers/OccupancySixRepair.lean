import Mathlib

namespace FleetHelpers.OccupancySixRepair

theorem complement_forces_disjoint {α ι : Type*} [DecidableEq α] [DecidableEq ι]
    [Fintype ι] (S : α → Finset ι) (x : α) (i j : ι)
    (hcover : S x ∪ ({i, j} : Finset ι) = Finset.univ)
    (havoid : ∀ y : α, S x ∪ S y ≠ Finset.univ)
    (A B : Finset α)
    (hA : ∀ y ∈ A, i ∈ S y) (hB : ∀ y ∈ B, j ∈ S y) :
    Disjoint A B := by
  apply Finset.disjoint_left.mpr
  intro y hyA hyB
  apply havoid y
  ext a
  simp only [Finset.mem_univ, iff_true, Finset.mem_union]
  have hm : a ∈ S x ∪ ({i, j} : Finset ι) := by
    rw [hcover]
    exact Finset.mem_univ a
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with ha | ha | ha
  · exact Or.inl ha
  · subst a
    exact Or.inr (hA y hyA)
  · subst a
    exact Or.inr (hB y hyB)

theorem two_disjoint_budget {α : Type*} [DecidableEq α] [Fintype α]
    (A B : Finset α) (r : ℕ) (hA : A.card = r) (hB : B.card = r)
    (hd : Disjoint A B) : 2 * r ≤ Fintype.card α := by
  have h : (A ∪ B).card ≤ Fintype.card α := Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hd, hA, hB] at h
  omega

theorem six_incidence_budget (q r : ℕ) (h : 6 * r ≤ 3 * q) :
    2 * r ≤ q := by omega

theorem general_incidence_budget (t q r : ℤ) (h : t * r ≤ (t - 3) * q) :
    3 * q ≤ t * (q - r) := by nlinarith only [h]

end FleetHelpers.OccupancySixRepair
