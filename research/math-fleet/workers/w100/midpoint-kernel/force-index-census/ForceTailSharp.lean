import ForceGeneratingFunction

namespace EuclideanMidpointRigidity.Jet.ForceCensus
universe u

/-- The quotient of the force tail by its universal zero of order n+1. -/
noncomputable def tailFactor {α : Type u} (degree : α → Nat) (q : Rat) (n : Nat)
    (l : List α) : Rat :=
  (l.map fun x ↦ if n < degree x then q^(degree x - (n+1)) else 0).sum

private theorem power_sum (q : Rat) (m k : Nat) : q^(m+k) = q^m * q^k := by
  induction k with
  | zero => simp
  | succ k ih => simp only [Nat.add_succ, Rat.pow_succ, ih, Rat.mul_assoc]

theorem tail_factorization {α : Type u} (degree : α → Nat) (q : Rat) (n : Nat) (l : List α) :
    selectedWeight degree q (fun k ↦ decide (n<k)) l = q^(n+1) * tailFactor degree q n l := by
  induction l with
  | nil => simp [tailFactor, selectedWeight, Rat.mul_zero]
  | cons x xs ih =>
    change (if decide (n<degree x) then q^(degree x) else 0) +
      selectedWeight degree q (fun k ↦ decide (n<k)) xs =
      q^(n+1) * ((if n<degree x then q^(degree x-(n+1)) else 0) + tailFactor degree q n xs)
    rw [Rat.mul_add, ih]
    by_cases h : n<degree x
    · simp only [h, decide_true, if_true]
      rw [← power_sum, show n+1+(degree x-(n+1))=degree x by omega]
    · simp [h, Rat.mul_zero]

private theorem power_mono {q r : Rat} (hq : 0≤q) (h : q≤r) (n : Nat) : q^n ≤ r^n := by
  induction n with
  | zero => simp only [Rat.pow_zero, Rat.le_refl]
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hq)
      (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hq h)))

theorem tail_factor_mono {α : Type u} (degree : α → Nat) {q r : Rat} (hq : 0≤q)
    (hqr : q≤r) (n : Nat) (l : List α) : tailFactor degree q n l ≤ tailFactor degree r n l := by
  induction l with
  | nil => simp [tailFactor]
  | cons x xs ih =>
    change (if n<degree x then q^(degree x-(n+1)) else 0) + tailFactor degree q n xs ≤
      (if n<degree x then r^(degree x-(n+1)) else 0) + tailFactor degree r n xs
    by_cases h : n<degree x
    · simp only [h, if_true]
      exact Rat.le_trans ((Rat.add_le_add_right).mpr (power_mono hq hqr _))
        ((Rat.add_le_add_left).mpr ih)
    · simpa only [h, if_false, Rat.zero_add] using ih

/-- A bound on the entire interval holds exactly when its constant dominates
the normalized value at the right endpoint. -/
theorem optimal_tail_constant {α : Type u} (degree : α → Nat) (l : List α) (n : Nat)
    (r C : Rat) (hr : 0<r) :
    (∀ q : Rat, 0≤q → q≤r →
      selectedWeight degree q (fun k ↦ decide (n<k)) l ≤ C*q^(n+1)) ↔
      tailFactor degree r n l ≤ C := by
  constructor
  · intro h
    have b := h r (Rat.le_of_lt hr) Rat.le_refl
    rw [tail_factorization, Rat.mul_comm (r^(n+1))] at b
    exact Rat.le_of_mul_le_mul_right b (Rat.pow_pos hr)
  · intro h q hq hqr
    rw [tail_factorization, Rat.mul_comm]
    exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans (tail_factor_mono degree hq hqr n l) h)
      (Rat.pow_nonneg hq)

private abbrev forceGrade (a : Nat × List Nat) := a.2.sum

theorem sixth_half_tail_factor :
    tailFactor forceGrade (1/2) 6 (forceIndices 6 4) = 184187964993/536870912 := by
  let q : Rat := 1/2
  let L : Rat := q^2 + 3*q^3 + 7*q^4 + 15*q^5 + 31*q^6
  let R : Rat := (inputWeight q 6)^2 + (inputWeight q 6)^3 + (inputWeight q 6)^4 +
        (inputWeight q 6)^5 + (inputWeight q 6)^6
  let C : Rat := 184187964993/536870912
  have hc : L+q^7*C=R := by decide +kernel
  have ht : L+selectedWeight forceGrade q (fun i ↦ decide (6<i)) (forceIndices 6 4)=R :=
    sixth_remainder_polynomial q
  have h := Rat.add_left_cancel L (ht.trans hc.symm)
  rw [tail_factorization, Rat.mul_comm (q^(6+1)), Rat.mul_comm (q^7) C] at h
  have scaled := congrArg (fun x : Rat ↦ x/q^7) h
  change (tailFactor forceGrade q 6 (forceIndices 6 4)*q^7)/q^7=(C*q^7)/q^7 at scaled
  have hn : q^7 ≠ 0 := by decide +kernel
  rwa [Rat.mul_div_cancel hn, Rat.mul_div_cancel hn] at scaled

/-- The exact smallest constant multiplying q^7 on the half-unit interval. -/
theorem optimal_sixth_half_bound (C : Rat) :
    (∀ q : Rat, 0≤q → q≤1/2 →
      selectedWeight (fun a : Nat × List Nat ↦ a.2.sum) q (fun k ↦ decide (6<k)) (forceIndices 6 4) ≤
        C*q^7) ↔ (184187964993/536870912 : Rat) ≤ C := by
  rw [← sixth_half_tail_factor]
  exact optimal_tail_constant forceGrade (forceIndices 6 4) 6 (1/2) C (by decide +kernel)

end EuclideanMidpointRigidity.Jet.ForceCensus
