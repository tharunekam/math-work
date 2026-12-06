import FleetHelpers.BichromaticImbalance

namespace FleetHelpers.BichromaticRunExtremum
open FleetHelpers.BichromaticOrder FleetHelpers.BichromaticImbalance

/-- Number of runs of the second colour, including any zero-mass entries. -/
def rightCount : Walk → ℕ
  | [] => 0
  | (c,_) :: s => (if c then 0 else 1) + rightCount s

private theorem right_nonneg (s : Walk) (ok : valid s) : 0 ≤ right s := by
  induction s with
  | nil => exact le_rfl
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    have tail : valid s := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    have hw : 0 ≤ w := ok _ List.mem_cons_self
    cases c
    · exact add_nonneg hw (ih tail)
    · simpa only [right, if_true, zero_add] using ih tail

private theorem zero_right (s : Walk) (h : rightCount s = 0) : right s = 0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    cases c
    · simp [rightCount] at h
    · simpa [right] using ih (by simpa [rightCount] using h)

private theorem merge_cube {k v u z : ℝ} (hk : 0 < k) (hu : 0 ≤ u)
    (hv : 0 ≤ v) (prior : u ^ 3 ≤ k ^ 2 * z) :
    (u + v) ^ 3 ≤ (k + 1) ^ 2 * (z + v ^ 3) := by
  have a : 0 ≤ (2 * k + 1) * u + k * (k + 2) * v :=
    add_nonneg (mul_nonneg (by linarith) hu)
      (mul_nonneg (mul_nonneg hk.le (by linarith)) hv)
  have square := mul_nonneg (sq_nonneg (u - k * v)) a
  have scaled := mul_le_mul_of_nonneg_left prior (sq_nonneg (k + 1))
  by_contra! bad
  have strict := mul_lt_mul_of_pos_left bad (sq_pos_of_pos hk)
  nlinarith only [strict, square, scaled]

/-- The finite power-mean inequality for the actual list of blue run masses. -/
theorem right_cube (s : Walk) (ok : valid s) :
    right s ^ 3 ≤ (rightCount s : ℝ) ^ 2 * cubeMass false s := by
  induction s with
  | nil => simp [right, rightCount, cubeMass]
  | cons p s ih =>
    rcases p with ⟨c,w⟩
    have tail : valid s := fun x hx => ok x (List.mem_cons_of_mem _ hx)
    have hw : 0 ≤ w := ok _ List.mem_cons_self
    have h := ih tail
    cases c
    · by_cases zero : rightCount s = 0
      · have rz := zero_right s zero
        have nonnegative := cubeMass_nonneg false s tail
        simpa [right, rightCount, cubeMass, zero, rz] using
          (show w ^ 3 ≤ w ^ 3 + cubeMass false s by linarith only [nonnegative])
      · have pos : (0 : ℝ) < rightCount s := by exact_mod_cast Nat.pos_of_ne_zero zero
        have z := merge_cube pos (right_nonneg s tail) hw h
        simpa [right, rightCount, cubeMass, add_comm] using z
    · simpa [right, rightCount, cubeMass] using h

/-- For prescribed majority mass a, minority mass b and k minority runs,
the ordered score satisfies 2k²·score ≤ k²((a+b)³−(a−b)³)−b³/2.
The signed version here also holds without the majority assumption. -/
theorem upper (s : Walk) (ok : valid s) :
    4 * (rightCount s : ℝ) ^ 2 * score s +
      2 * (rightCount s : ℝ) ^ 2 * difference s ^ 3 + right s ^ 3
    ≤ 2 * (rightCount s : ℝ) ^ 2 * total s ^ 3 := by
  have budget := (signed_budget s ok).1
  unfold defect at budget
  have scaled := mul_le_mul_of_nonneg_left budget (sq_nonneg (rightCount s : ℝ))
  linarith only [scaled, right_cube s ok]

/-- With k+1 blue blocks, every blue block has mass 2t. The earliest and
latest majority blocks have masses t+d and t, respectively. -/
def interior (t : ℝ) : ℕ → Walk
  | 0 => [(true,t)]
  | n + 1 => (true,2*t) :: (false,2*t) :: interior t n

def optimal (k : ℕ) (t d : ℝ) : Walk :=
  (true,t+d) :: (false,2*t) :: interior t k

private theorem interior_values (n : ℕ) (t : ℝ) :
    difference (interior t n) = t ∧
    defect (interior t n) = (4*(n:ℝ)+1)*t^3 ∧
    right (interior t n) = 2*(n:ℝ)*t ∧ rightCount (interior t n) = n := by
  induction n with
  | zero => simp [interior, difference, total, left, right, defect, score, rightCount]
  | succ n ih =>
    obtain ⟨diff, defc, r, count⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [interior, difference_cons, diff]
      ring
    · simp [interior, step_defect, difference_cons, diff, defc]
      ring
    · simp [interior, right, r]
      ring
    · simpa [interior, rightCount, count] using (Nat.add_comm 1 n)

theorem optimal_parameters (k : ℕ) (t d : ℝ) :
    difference (optimal k t d) = d ∧ right (optimal k t d) = 2*((k:ℝ)+1)*t ∧
      rightCount (optimal k t d) = k+1 := by
  obtain ⟨diff, _, r, count⟩ := interior_values k t
  refine ⟨?_, ?_, ?_⟩
  · simp [optimal, difference_cons, diff]
    ring
  · simp [optimal, right, r]
    ring
  · simpa [optimal, rightCount, count] using (Nat.add_comm 1 k)

/-- Attainment of the scaled upper inequality, for any real t,d. For
nonnegative t,d these are feasible masses and d is the majority excess. -/
theorem attained (k : ℕ) (t d : ℝ) :
    let s := optimal k t d
    2 * ((k:ℝ) + 1) ^ 2 * defect s =
      2 * ((k:ℝ) + 1) ^ 2 * d ^ 3 + (2 * ((k:ℝ) + 1) * t) ^ 3 := by
  obtain ⟨diff, defc, _, _⟩ := interior_values k t
  simp [optimal, step_defect, difference_cons, diff, defc]
  ring

end FleetHelpers.BichromaticRunExtremum
#print axioms FleetHelpers.BichromaticRunExtremum.right_cube
#print axioms FleetHelpers.BichromaticRunExtremum.upper
#print axioms FleetHelpers.BichromaticRunExtremum.attained
#print axioms FleetHelpers.BichromaticRunExtremum.optimal_parameters
