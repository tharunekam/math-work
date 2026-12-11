import Mathlib

open scoped BigOperators

namespace Erdos552

theorem odd_label_private_cut_bound
    {H C : Type*} [Fintype H] [Fintype C]
    (u : H → ℕ) (x : H → C → ℕ) (r : C → ℕ)
    (hu : ∀ h, u h ≤ ∑ c, u h * x h c)
    (hc : ∀ c, (∑ h, u h * x h c) + r c ≤ 1) :
    (∑ h, u h) + (∑ c, r c) ≤ Fintype.card C := by
  classical
  have hsum : (∑ h, u h) ≤ ∑ h, ∑ c, u h * x h c :=
    Finset.sum_le_sum fun h _ => hu h
  have hswap : (∑ h : H, ∑ c : C, u h * x h c) =
      ∑ c : C, ∑ h : H, u h * x h c := Finset.sum_comm
  calc
    _ ≤ (∑ h : H, ∑ c : C, u h * x h c) + ∑ c, r c :=
      Nat.add_le_add_right hsum _
    _ = ∑ c : C, ((∑ h : H, u h * x h c) + r c) := by
      rw [hswap, Finset.sum_add_distrib]
    _ ≤ ∑ _c : C, (1 : ℕ) := Finset.sum_le_sum fun c _ => hc c
    _ = Fintype.card C := by simp

theorem odd_label_cut_sum
    {B : Type*} [Fintype B]
    (y e : B → ℕ) (E : ℕ)
    (h : ∀ b, y b + e b ≤ E)
    (he : (∑ b, e b) = E) :
    (∑ b, y b) + E ≤ Fintype.card B * E := by
  classical
  calc
    _ = ∑ b, (y b + e b) := by rw [Finset.sum_add_distrib, he]
    _ ≤ ∑ _b : B, E := Finset.sum_le_sum fun b _ => h b
    _ = Fintype.card B * E := by simp [Nat.mul_comm]

theorem odd_even_cut_no_small_side (a b e yi ei : ℤ)
    (hdeg : a + 1 ≤ b + yi) (hlocal : yi + ei ≤ e)
    (hendpoint : 1 ≤ ei) : a + 2 ≤ b + e := by omega

theorem odd_parallel_label_bound (a mu t y : ℤ)
    (ht : a ≤ t) (hy : y ≤ 1)
    (hlocal : mu + t ≤ 2*a - 1 + y) :
    mu ≤ a ∧ (y = 0 → mu ≤ a - 1) := by omega

theorem odd_two_label_cut_bound (a mu e : ℤ)
    (hmu : mu ≤ a) (he : e = 4*a - 2 - 2*mu) :
    2*a - 2 ≤ e := by omega

theorem odd_two_cut_almost_balanced (a y et eps : ℤ)
    (hy : y ≤ 2*a - 2) (h : y = 2*a + et - 2*eps)
    (het : 0 ≤ et) (heps : eps ≤ 1) :
    y = 2*a - 2 ∧ et = 0 ∧ eps = 1 := by omega

theorem odd_two_cut_middle_colour_bound (a tau tb V VC S : ℝ)
    (ha : 4 ≤ a) (htb : 0 ≤ tb) (htau : tau ≤ 2*a + 2)
    (hV : V = 2*a - 1 - tau/2)
    (hS : S = a + 1 + tb - tau/2)
    (hVC : 0 ≤ VC)
    (hcap : 2*(a^2 - 2*a - 2 + V + VC) ≤ V^2 - S^2) :
    tau < a - 3 := by
  have hm : 0 ≤ tb * (2*a + 2 - tau) :=
    mul_nonneg htb (by linarith)
  have hq : 0 ≤ tb^2 := sq_nonneg _
  have hsq : V^2 - S^2 ≤ (a-2)*(3*a-tau) := by
    rw [hV, hS]
    nlinarith only [hm, hq]
  have hb : (a-3)*tau ≤ a^2 - 6*a + 6 := by
    have hc := le_trans hcap hsq
    rw [hV] at hc
    nlinarith only [hc, hVC]
  by_contra! hn
  have hmul : 0 ≤ (a-3)*(tau-(a-3)) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith only [hmul, hb]

end Erdos552

#print axioms Erdos552.odd_label_private_cut_bound
#print axioms Erdos552.odd_label_cut_sum
#print axioms Erdos552.odd_even_cut_no_small_side
#print axioms Erdos552.odd_parallel_label_bound
#print axioms Erdos552.odd_two_label_cut_bound
#print axioms Erdos552.odd_two_cut_almost_balanced
#print axioms Erdos552.odd_two_cut_middle_colour_bound
