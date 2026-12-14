namespace W32LineSupport

theorem equal_product_decoder {F : Type*} [Field F] (a b x y : F)
    (hab : a ≠ b) (h : (a-b)*x = (a-b)*y) : x = y := by
  have hz : (a-b)*(x-y)=0 := by rw [mul_sub, h, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab))

theorem eisenstein_scaled_norm (p x y : ℤ) :
    (p*x)^2-(p*x)*(p*y)+(p*y)^2 = p^2*(x^2-x*y+y^2) := by ring

theorem support_intersection_lower (b h a c i : ℕ)
    (ha : h ≤ a) (hc : h ≤ c) (hu : a+c ≤ b+i) : 2*h ≤ b+i := by omega

theorem weight_surplus_le_pairs (r : ℕ) (hr : 1 ≤ r) :
    2*(r-1) ≤ r*(r-1) := by
  by_cases h : r=1
  · simp [h]
  · have hh : 2 ≤ r := by omega
    exact Nat.mul_le_mul_right (r-1) hh

theorem pair_union_lower {α : Type*} [DecidableEq α] (A B : Finset α)
    (a b c : ℕ) (ha : a ≤ A.card) (hb : b ≤ B.card) (hc : (A ∩ B).card ≤ c) :
    a+b ≤ (A ∪ B).card+c := by
  have h := Finset.card_union_add_card_inter A B
  omega

end W32LineSupport

namespace W32LineEnvelopeWitness

def E (d : ℕ) : Finset ℕ := (Finset.Icc 29 35).filter (fun l => d ∣ l)

theorem exact_envelopes : E 2 = {30,32,34} ∧ E 3 = {30,33} ∧ E 5 = {30,35} := by decide

theorem pairwise_intersections :
    (E 2 ∩ E 3).card=1 ∧ (E 2 ∩ E 5).card=1 ∧ (E 3 ∩ E 5).card=1 := by decide

end W32LineEnvelopeWitness
