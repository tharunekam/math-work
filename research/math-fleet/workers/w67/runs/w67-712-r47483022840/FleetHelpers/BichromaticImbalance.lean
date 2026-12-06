import FleetHelpers.BichromaticOrder

namespace FleetHelpers.BichromaticImbalance
open FleetHelpers.BichromaticOrder

/-- Sum of the cubes of the run masses of a specified colour. -/
def cubeMass (colour : Bool) : Walk → ℝ
  | [] => 0
  | (c,w) :: s => (if c = colour then w ^ 3 else 0) + cubeMass colour s

theorem cubeMass_nonneg (colour : Bool) (s : Walk) (ok : valid s) :
    0 ≤ cubeMass colour s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    have hw : 0 ≤ w := ok _ List.mem_cons_self
    have tail : valid s := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    change 0 ≤ (if c = colour then w ^ 3 else 0) + cubeMass colour s
    apply add_nonneg _ (ih tail)
    split
    · exact pow_nonneg hw 3
    · exact le_rfl

theorem difference_cons (c : Bool) (w : ℝ) (s : Walk) :
    difference ((c,w) :: s) = difference s + (if c then w else -w) := by
  cases c <;> simp [difference, left, right] <;> ring

/-- Taking a step of mass w in one direction preserves one signed cubic
budget. In the other direction it adds w³ plus a nonnegative square term. -/
theorem signed_budget (s : Walk) (ok : valid s) :
    2 * difference s ^ 3 + cubeMass false s ≤ 2 * defect s ∧
    -2 * difference s ^ 3 + cubeMass true s ≤ 2 * defect s := by
  induction s with
  | nil => norm_num [difference, left, right, cubeMass, total, defect, score]
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    have hw : 0 ≤ w := ok _ List.mem_cons_self
    have tail : valid s := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    obtain ⟨pos,neg⟩ := ih tail
    cases c
    · simp [difference_cons, step_defect, cubeMass]
      have square := mul_nonneg hw (sq_nonneg (difference s - w / 2))
      constructor <;> nlinarith only [pos, neg, square]
    · simp [difference_cons, step_defect, cubeMass]
      have square := mul_nonneg hw (sq_nonneg (difference s + w / 2))
      constructor <;> nlinarith only [pos, neg, square]

/-- A finite order loses mass both to colour imbalance and to atoms of the
lighter colour. All masses may be arbitrary nonnegative reals. -/
theorem score_gap (s : Walk) (ok : valid s) :
    2 * score s + |difference s| ^ 3 +
      (if 0 ≤ difference s then cubeMass false s else cubeMass true s) / 2
      ≤ total s ^ 3 := by
  obtain ⟨pos,neg⟩ := signed_budget s ok
  unfold defect at pos neg
  by_cases hd : 0 ≤ difference s
  · rw [if_pos hd, abs_of_nonneg hd]
    linarith only [pos]
  · rw [if_neg hd, abs_of_neg (lt_of_not_ge hd)]
    linarith only [neg]

/-- The coefficient of the minority cube sum is sharp at every nonnegative
imbalance. The middle run crosses from difference t to difference −t. -/
theorem sharp_family (t d : ℝ) :
    let s : Walk := [(true, t + d), (false, 2 * t), (true,t)]
    2 * score s + d ^ 3 + cubeMass false s / 2 = total s ^ 3 := by
  dsimp [score, cubeMass, total, left, right]
  ring

end FleetHelpers.BichromaticImbalance
#print axioms FleetHelpers.BichromaticImbalance.cubeMass_nonneg
#print axioms FleetHelpers.BichromaticImbalance.signed_budget
#print axioms FleetHelpers.BichromaticImbalance.score_gap
#print axioms FleetHelpers.BichromaticImbalance.sharp_family
