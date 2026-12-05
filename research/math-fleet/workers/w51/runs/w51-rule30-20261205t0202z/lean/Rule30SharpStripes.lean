import Rule30StripeObstruction

/-! Finite stripe truncations retain two sharp, outward-moving fronts at every age. -/

namespace W51.StripeObstruction

def Sharp (row : ℤ → Bool) (r : ℕ) : Prop :=
  row (-(r : ℤ)) = true ∧ row (r : ℤ) = true ∧
  ∀ i : ℤ, (i < -(r : ℤ) ∨ (r : ℤ) < i) → row i = false

theorem cut_sharp (b : ℕ) : Sharp (cut (7*b)) (7*b) := by
  have edge (i : ℤ) (lo : -((7*b : ℕ) : ℤ) ≤ i) (hi : i ≤ ((7*b : ℕ) : ℤ))
      (eqzero : (i : ZMod 7) = 0) : cut (7*b) i = true := by
    have seed : stripe 0 0 = true := by decide
    simpa only [cut, if_pos (And.intro lo hi), line, Nat.cast_zero, eqzero] using seed
  have h7 : (7 : ZMod 7) = 0 := by decide
  have pos : ((((7*b : ℕ) : ℤ) : ZMod 7)) = 0 := by
    simp only [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, h7, zero_mul]
  constructor
  · apply edge _ (by omega) (by omega)
    simp only [Int.cast_neg, pos, neg_zero]
  constructor
  · exact edge _ (by omega) (by omega) pos
  · intro i hi
    simp only [cut, if_neg (show ¬(-((7*b : ℕ) : ℤ) ≤ i ∧ i ≤ ((7*b : ℕ) : ℤ)) by omega)]

theorem sharp_step (row : ℤ → Bool) (r : ℕ) (fronts : Sharp row r) :
    Sharp (Rule30.step row) (r+1) := by
  obtain ⟨west,east,out⟩ := fronts
  constructor
  · have hi : -((r+1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by omega
    rw [Rule30.step, out (-((r+1 : ℕ) : ℤ)-1) (by left; omega),
      out (-((r+1 : ℕ) : ℤ)) (by left; omega), hi, west]
    rfl
  constructor
  · have hi : ((r+1 : ℕ) : ℤ) - 1 = (r : ℤ) := by omega
    rw [Rule30.step, hi, east, out ((r+1 : ℕ) : ℤ) (by right; omega),
      out (((r+1 : ℕ) : ℤ)+1) (by right; omega)]
    rfl
  · intro i hi
    rw [Rule30.step, out (i-1) (by omega), out i (by omega), out (i+1) (by omega)]
    rfl

/-- The finite truncations with the arbitrarily long fixed-lag
obstruction have two exact outward-moving occupied fronts at every
age, including after their agreement with the ring ends. -/
theorem truncation_sharp_all_ages (b t : ℕ) :
    Sharp (evol (cut (7*b)) t) (7*b+t) := by
  induction t with
  | zero => exact cut_sharp b
  | succ t ih => exact sharp_step _ _ ih

end W51.StripeObstruction
