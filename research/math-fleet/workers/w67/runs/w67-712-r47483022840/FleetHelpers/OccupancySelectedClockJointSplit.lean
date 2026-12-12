import Mathlib

namespace FleetHelpers.OccupancySelectedClockJointSplit

theorem two_point (a b c d w : ℝ)
    (hab : a ≤ b) (hcd : c ≤ d) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (w*a+(1-w)*b)*(w*c+(1-w)*d) ≤ w*(a*c)+(1-w)*(b*d) := by
  have h : 0 ≤ w*(1-w)*(b-a)*(d-c) :=
    mul_nonneg (mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw1))
      (sub_nonneg.mpr hab)) (sub_nonneg.mpr hcd)
  calc
    _ = w*(a*c)+(1-w)*(b*d)-w*(1-w)*(b-a)*(d-c) := by ring
    _ ≤ _ := sub_le_self _ h

def prodMap (f : ℝ × ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 1
  | p :: ps => f p * prodMap f ps

theorem prod_order (xs : List (ℝ × ℝ))
    (h : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ p.2) :
    0 ≤ prodMap Prod.fst xs ∧ prodMap Prod.fst xs ≤ prodMap Prod.snd xs := by
  induction xs with
  | nil => simp [prodMap]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (by
      intro p hp
      exact h p (by simp [hp]))
    simp only [prodMap]
    exact ⟨mul_nonneg hx.1 ht.1, mul_le_mul hx.2 ht.2 ht.1 (hx.1.trans hx.2)⟩

theorem joint_association (xs : List (ℝ × ℝ)) (w : ℝ)
    (h : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ p.2)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    prodMap (fun p => w*p.1+(1-w)*p.2) xs ≤
      w*prodMap Prod.fst xs+(1-w)*prodMap Prod.snd xs := by
  induction xs with
  | nil => simp [prodMap]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ p.2 := by
      intro p hp
      exact h p (by simp [hp])
    have hmix : 0 ≤ w*x.1+(1-w)*x.2 :=
      add_nonneg (mul_nonneg hw hx.1) (mul_nonneg (sub_nonneg.mpr hw1) (hx.1.trans hx.2))
    simp only [prodMap]
    calc
      _ ≤ (w*x.1+(1-w)*x.2)*(w*prodMap Prod.fst xs+(1-w)*prodMap Prod.snd xs) :=
        mul_le_mul_of_nonneg_left (ih ht) hmix
      _ ≤ _ := two_point x.1 x.2 (prodMap Prod.fst xs) (prodMap Prod.snd xs)
        w hx.2 (prod_order xs ht).2 hw hw1

theorem exact_rank14_gain :
    (999165554029888118899057285340 : ℚ) / 10^30 <
      999165554030688904244252484794 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockJointSplit
