import Mathlib

/-! Conditional arithmetic and finite-set lemmas for physical sparse pivots.
The geometric incidence hypotheses and previous censuses are separate. -/
namespace MO364725.Resume.EighteenDegreeFive

theorem doubling_induction (D : ℕ → ℕ) (base : D 0 ≤ 4)
    (step : ∀ k : ℕ, k < 7 → D (k+1) ≤ 2 * D k) :
    ∀ k : ℕ, k ≤ 7 → D k ≤ 4 * 2^k := by
  intro k
  induction k with
  | zero => intro _; simpa using base
  | succ k ih =>
    intro hk
    calc
      D (k+1) ≤ 2 * D k := step k (by omega)
      _ ≤ 2 * (4 * 2^k) := Nat.mul_le_mul_left 2 (ih (by omega))
      _ = 4 * 2^(k+1) := by rw [pow_succ]; ring

theorem degree_six_impossible (c e l t h A B H : ℕ)
    (_rows : c+l+t+h = 12) (_extras : A+B+H = 5)
    (_inc : 24 ≤ e) (_covered : e ≤ 2*c)
    (_slots : e+2*A ≤ 2*c+2*l) (_two : B ≤ 3*t)
    (_high : H > 0 → 3 ≤ l+t+h) : False := by omega

theorem degree_five_profiles (c e l t h A B H : ℕ)
    (_rows : c+l+t+h = 13) (_extras : A+B+H = 7)
    (_inc : 20 ≤ e) (_covered : e ≤ 2*c)
    (_slots : e+2*A ≤ 2*c+2*l) (_two : B ≤ 3*t)
    (_high_cap : H ≤ 1) (_high_row : h > 0 → 3 ≤ H)
    (_high : H > 0 → 3 ≤ t+h) :
    h = 0 ∧ ((t = 2 ∧ c+l = 11 ∧ H = 0 ∧ A = 1 ∧ B = 6) ∨
      (t = 3 ∧ c = 10 ∧ l = 0 ∧ A = 0 ∧
       ((H = 0 ∧ B = 7) ∨ (H = 1 ∧ B = 6)))) := by omega

theorem two_index_packing {α : Type*} [DecidableEq α]
    (S T Q U : Finset α) (hs : S ⊆ U) (ht : T ⊆ U) (hq : Q ⊆ U)
    (hs4 : 4 ≤ S.card) (ht4 : 4 ≤ T.card)
    (hst : (S ∩ T).card ≤ 2) (hd : Disjoint (S ∪ T) Q) :
    6 + Q.card ≤ U.card := by
  have hp := Finset.card_union_add_card_inter S T
  have hc := Finset.card_le_card (Finset.union_subset (Finset.union_subset hs ht) hq)
  have he := Finset.card_union_of_disjoint hd
  omega

theorem one_index_packing {α : Type*} [DecidableEq α]
    (S Q U : Finset α) (hs : S ⊆ U) (hq : Q ⊆ U)
    (hs4 : 4 ≤ S.card) (hq9 : 9 ≤ Q.card) (hd : Disjoint S Q) :
    13 ≤ U.card := by
  have hc := Finset.card_le_card (Finset.union_subset hs hq)
  have he := Finset.card_union_of_disjoint hd
  omega

theorem seven_cofaces_force_twelve (a b c R : ℕ)
    (_count : a+b+c = 7) (_inc : a+2*b+3*c = 9)
    (_endpoint : 2*a+b ≤ R) : 12 ≤ R := by omega

end MO364725.Resume.EighteenDegreeFive
