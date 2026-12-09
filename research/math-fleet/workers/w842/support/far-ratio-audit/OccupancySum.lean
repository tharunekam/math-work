import ForwardOccupancy

namespace Erickson.Occupancy

/-- A denominator which is strictly positive whenever the sample fits. -/
theorem falling_pos {n k : Nat} (room : k ≤ n) :
    0 < falling n k := by
  induction k with
  | zero => simp [falling]
  | succ k ih =>
    simp only [falling]
    exact Nat.mul_pos (ih (by omega)) (by omega)

/-- Fixed coefficients, e.g. the factorial and special-label factors
in the occupancy expansion. -/
def weighted : Nat → List (Nat × List Nat) → Nat
  | _, [] => 0
  | n, p :: rest => p.1 * occupied n p.2 + weighted n rest

def denominator (q extra r : Nat) : Nat := (falling (6*q+extra) r)^3

/-- The verified pointwise comparison extends to any finite sum of
nonnegative terms with fixed coefficients. -/
theorem sum_step {q extra r : Nat} (terms : List (Nat × List Nat))
    (enough : extra+r < q) (slope : 10*extra+9*r ≤ 3*q)
    (perRole : ∀ p ∈ terms, ∀ k ∈ p.2, k ≤ r)
    (dense : ∀ p ∈ terms, p.2.sum ≤ 2*r) :
    weighted (q-extra+1) terms * denominator q extra r ≤
      weighted (q-extra) terms * denominator (q+1) extra r := by
  induction terms with
  | nil => simp [weighted]
  | cons p rest ih =>
    have one := step p.2 enough slope (perRole p (by simp)) (dense p (by simp))
    have eq : 6*(q+1)+extra = 6*q+extra+6 := by omega
    have one' : occupied (q-extra+1) p.2 * denominator q extra r ≤
        occupied (q-extra) p.2 * denominator (q+1) extra r := by
      simpa only [denominator,eq] using one
    have tail := ih (fun a ha => perRole a (by simp [ha]))
      (fun a ha => dense a (by simp [ha]))
    simp only [weighted, Nat.add_mul]
    apply Nat.add_le_add
    · calc
        _ = p.1 * (occupied (q-extra+1) p.2 * denominator q extra r) := by ac_rfl
        _ ≤ p.1 * (occupied (q-extra) p.2 * denominator (q+1) extra r) :=
          Nat.mul_le_mul_left _ one'
        _ = _ := by ac_rfl
    · exact tail

/-- A generic finite telescoping rule for ratios in the natural numbers. -/
theorem ratio_interval (F D : Nat → Nat) (q0 t : Nat)
    (pos : ∀ q, q0 ≤ q → 0 < D q)
    (next : ∀ q, q0 ≤ q → F (q+1) * D q ≤ F q * D (q+1)) :
    F (q0+t) * D q0 ≤ F q0 * D (q0+t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hn := next (q0+t) (by omega)
    have hp := pos (q0+t) (by omega)
    change F (q0+t+1) * D q0 ≤ F q0 * D (q0+t+1)
    have h : (F (q0+t+1) * D q0) * D (q0+t) ≤
        (F q0 * D (q0+t+1)) * D (q0+t) := by
      calc
        _ = (F (q0+t+1) * D (q0+t)) * D q0 := by ac_rfl
        _ ≤ (F (q0+t) * D (q0+t+1)) * D q0 :=
          Nat.mul_le_mul_right _ hn
        _ = (F (q0+t) * D q0) * D (q0+t+1) := by ac_rfl
        _ ≤ (F q0 * D (q0+t)) * D (q0+t+1) :=
          Nat.mul_le_mul_right _ ih
        _ = _ := by ac_rfl
    exact Nat.le_of_mul_le_mul_right h hp

/-- The complete restricted finite occupancy numerator divided by the
three sampling denominators is bounded by its value at the first order. -/
theorem weighted_interval {q0 extra r : Nat} (t : Nat)
    (terms : List (Nat × List Nat))
    (enough : extra+r < q0) (slope : 10*extra+9*r ≤ 3*q0)
    (perRole : ∀ p ∈ terms, ∀ k ∈ p.2, k ≤ r)
    (dense : ∀ p ∈ terms, p.2.sum ≤ 2*r) :
    weighted (q0+t-extra) terms * denominator q0 extra r ≤
      weighted (q0-extra) terms * denominator (q0+t) extra r := by
  apply ratio_interval (fun q => weighted (q-extra) terms)
    (fun q => denominator q extra r) q0 t
  · intro q hq
    unfold denominator
    exact Nat.pow_pos (falling_pos (by omega))
  · intro q hq
    have eq : q+1-extra = q-extra+1 := by omega
    rw [eq]
    exact sum_step terms (by omega) (by omega) perRole dense

end Erickson.Occupancy

#print axioms Erickson.Occupancy.sum_step
#print axioms Erickson.Occupancy.weighted_interval
