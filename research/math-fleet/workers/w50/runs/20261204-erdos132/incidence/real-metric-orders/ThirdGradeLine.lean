import Mathlib

namespace Erdos132.ThirdGradeLine

open Finset

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Possible directed displacements inside one affine line in residue characteristic three. -/
def digits (δ : G) : Finset G := {0,δ,-δ}

def same (δ x y : G) : Prop := y-x ∈ digits δ

def bank (δ x y : G) : Prop := y-x = δ ∨ y-x = -δ

theorem sub_closed (δ : G) (triple : δ+δ+δ = 0) {a b : G}
    (ha : a ∈ digits δ) (hb : b ∈ digits δ) : a-b ∈ digits δ := by
  have twice : δ+δ = -δ := by
    calc
      δ+δ = (δ+δ+δ)-δ := by abel
      _ = -δ := by rw [triple]; simp
  have twiceNeg : -δ + -δ = δ := by
    calc
      -δ + -δ = -(δ+δ) := by abel
      _ = δ := by rw [twice, neg_neg]
  simp only [digits, mem_insert, mem_singleton] at *
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [sub_eq_add_neg, twice, twiceNeg]

theorem equivalent (δ : G) (triple : δ+δ+δ = 0) : Equivalence (same δ) := by
  have zeroDigit : (0 : G) ∈ digits δ := by simp [digits]
  constructor
  · intro x
    simpa only [same, sub_self] using zeroDigit
  · intro x y hxy
    have h := sub_closed δ triple zeroDigit hxy
    have id : 0-(y-x) = x-y := by abel
    simpa only [same, id] using h
  · intro x y z hxy hyz
    have rev := sub_closed δ triple zeroDigit hxy
    have h := sub_closed δ triple hyz rev
    have id : (z-y)-(0-(y-x)) = z-x := by abel
    simpa only [same, id] using h

/-- Between two distinct child digits, affine-line membership and the prescribed signed bank coincide. -/
theorem same_iff_bank_of_ne (δ : G) {x y : G} (hne : x ≠ y) :
    same δ x y ↔ bank δ x y := by
  simp [same, digits, bank, sub_eq_zero, Ne.symm hne]

theorem same_of_equal (δ : G) (x : G) : same δ x x := by simp [same, digits]

theorem card_digits (δ : G) : (digits δ).card ≤ 3 := by
  have a := card_insert_le (0 : G) ({δ,-δ} : Finset G)
  have b := card_insert_le δ ({-δ} : Finset G)
  rw [card_singleton] at b
  change ({0,δ,-δ} : Finset G).card ≤ 3
  omega

/-- At most three occupied original children in each affine-line subparent. -/
theorem class_cap (δ x : G) (S : Finset G) (inside : ∀ y ∈ S, same δ x y) :
    S.card ≤ 3 := by
  let e : G ↪ G := {
    toFun := fun y => y-x
    inj' := by
      intro a b h
      change a-x = b-x at h
      calc
        a = (a-x)+x := by abel
        _ = (b-x)+x := by rw [h]
        _ = b := by abel }
  have subset : S.map e ⊆ digits δ := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hz
    exact inside y hy
  have bound := (card_le_card subset).trans (card_digits δ)
  simpa only [card_map] using bound

#print axioms sub_closed
#print axioms equivalent
#print axioms same_iff_bank_of_ne
#print axioms class_cap

end Erdos132.ThirdGradeLine
