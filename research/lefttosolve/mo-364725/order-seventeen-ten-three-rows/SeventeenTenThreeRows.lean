import Mathlib

/-! Arithmetic and finite-set lemmas for the three-row coverage-ten case.
The geometric identifications and signed cancellation remain separate. -/
namespace MO364725.Resume.SeventeenTenThreeRows

theorem endpoint_budget (a b c B R : ℕ)
    (hcount : a + b + c = B) (hinc : a + 2*b + 3*c = 9)
    (hr : 2*a + b ≤ R) (hR : R ≤ 10) (hB : 6 ≤ B) :
    B = 6 ∧ 9 ≤ R := by omega

theorem two_family_impossible {α : Type*} [DecidableEq α]
    (s t U : Finset α) (hs : s ⊆ U) (ht : t ⊆ U)
    (hs9 : 9 ≤ s.card) (ht6 : 6 ≤ t.card)
    (hi : (s ∩ t).card ≤ 3) (hU : U.card ≤ 10) : False := by
  have hu := Finset.card_le_card (Finset.union_subset hs ht)
  have hc := Finset.card_union_add_card_inter s t
  omega

theorem no_common_coface (a b c : ℕ)
    (hB : a+b+c = 6) (hinc : a+2*b+3*c = 9)
    (hshared : 0 < c → b = 0) : c = 0 ∧ b = 3 ∧ a = 3 := by
  by_cases h : c = 0
  · omega
  · have hb := hshared (Nat.pos_of_ne_zero h)
    omega

theorem forced_rows_exclude_extra_pair {α : Type*} [DecidableEq α]
    (R S U : Finset α) (hR : R ⊆ U) (hS : S ⊆ U)
    (hd : Disjoint R S) (hr : 9 ≤ R.card) (hs : 2 ≤ S.card)
    (hu : U.card ≤ 10) : False := by
  have hc := Finset.card_le_card (Finset.union_subset hR hS)
  have he := Finset.card_union_of_disjoint hd
  omega

theorem two_dangling_rows_impossible {α : Type*} [DecidableEq α]
    (R U : Finset α) (x y : α) (hR : R ⊆ U)
    (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
    (hxr : x ∉ R) (hyr : y ∉ R)
    (hr : 9 ≤ R.card) (hu : U.card ≤ 10) : False := by
  have hsub : insert x (insert y R) ⊆ U := by
    intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with h | h | h
    · exact h ▸ hx
    · exact h ▸ hy
    · exact hR h
  have hxn : x ∉ insert y R := by simp [hxy, hxr]
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxn, Finset.card_insert_of_notMem hyr] at hc
  omega

end MO364725.Resume.SeventeenTenThreeRows
