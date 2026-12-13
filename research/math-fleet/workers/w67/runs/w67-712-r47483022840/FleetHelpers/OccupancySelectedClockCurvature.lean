import Mathlib

namespace FleetHelpers.OccupancySelectedClockCurvature

theorem quadratic_chord (A x y u : ℝ) :
    1 - A * (x - (x-y)*u)^2 =
      (1-u)*(1-A*x^2) + u*(1-A*y^2) + A*(x-y)^2*u*(1-u) := by
  ring

theorem truncated_step (a b c d : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    a*c + (a*d+b*c) ≤ (a+b)*(c+d) := by
  nlinarith [mul_nonneg hb hd]

def truncProd : List (ℝ × ℝ) → ℝ × ℝ
  | [] => (1, 0)
  | x::xs => (x.1 * (truncProd xs).1,
      x.1 * (truncProd xs).2 + x.2 * (truncProd xs).1)

def fullProd : List (ℝ × ℝ) → ℝ
  | [] => 1
  | x::xs => (x.1+x.2) * fullProd xs

theorem trunc_nonneg (xs : List (ℝ × ℝ))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    0 ≤ (truncProd xs).1 ∧ 0 ≤ (truncProd xs).2 := by
  induction xs with
  | nil => norm_num [truncProd]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    exact ⟨mul_nonneg hx.1 ht.1,
      add_nonneg (mul_nonneg hx.1 ht.2) (mul_nonneg hx.2 ht.1)⟩

theorem trunc_lower (xs : List (ℝ × ℝ))
    (h : ∀ x ∈ xs, 0 ≤ x.1 ∧ 0 ≤ x.2) :
    (truncProd xs).1 + (truncProd xs).2 ≤ fullProd xs := by
  induction xs with
  | nil => norm_num [truncProd, fullProd]
  | cons x xs ih =>
    have hx := h x (by simp)
    have htail : ∀ y ∈ xs, 0 ≤ y.1 ∧ 0 ≤ y.2 :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    have ht := trunc_nonneg xs htail
    change x.1*(truncProd xs).1 +
      (x.1*(truncProd xs).2 + x.2*(truncProd xs).1) ≤ (x.1+x.2)*fullProd xs
    calc
      _ ≤ (x.1+x.2)*((truncProd xs).1+(truncProd xs).2) :=
        truncated_step _ _ _ _ hx.2 ht.2
      _ ≤ (x.1+x.2)*fullProd xs :=
        mul_le_mul_of_nonneg_left (ih htail) (add_nonneg hx.1 hx.2)

theorem exact_rank14_gap5_gain :
    (997680192473535377797500196422 : ℚ) / 10^30 <
      997680192473580565420900170471 / 10^30 := by norm_num

theorem exact_rank14_gap6_gain :
    (999165554031060455859716485797 : ℚ) / 10^30 <
      999165554031109250572977028674 / 10^30 := by norm_num

end FleetHelpers.OccupancySelectedClockCurvature
