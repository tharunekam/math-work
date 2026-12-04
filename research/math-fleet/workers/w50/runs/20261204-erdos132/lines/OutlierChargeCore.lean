import Init

namespace Erdos132.OutlierCharge

/-- Cumulative ordered-pair charges for a sequence of frequent endpoint distances. -/
def cumulative (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => cumulative w n + w n

/-- At least t(t+1) ordered pairs would be needed for 2t−1 frequent endpoint
distances; in the plane the t outliers supply only t(t−1) ordered pairs. -/
theorem triangular_lower (w : Nat → Nat) (t : Nat) (ht : 1 ≤ t) (b : Nat)
    (h : ∀ i < b, 2*(i+2) ≤ 2*t+w i) :
    (b+1-t)*(b+2-t) ≤ cumulative w b := by
  induction b with
  | zero =>
    simp [cumulative, Nat.sub_eq_zero_of_le ht]
  | succ b ih =>
    have prev := ih (fun i hi => h i (by omega))
    have charge := h b (by omega)
    change (b+1+1-t)*(b+1+2-t) ≤ cumulative w b + w b
    by_cases low : b+1+1 ≤ t
    · simp [Nat.sub_eq_zero_of_le low]
    have h1 : b+2-t = (b+1-t)+1 := by omega
    have h2 : b+1+1-t = b+2-t := by omega
    have h3 : b+1+2-t = (b+2-t)+1 := by omega
    have payment : 2*(b+2-t) ≤ w b := by omega
    rw [h2,h3]
    rw [h1] at prev payment ⊢
    have step (n : Nat) : (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.one_mul]
      omega
    rw [step]
    omega

theorem frequent_endpoint_count (w : Nat → Nat) (t : Nat) (ht : 1 ≤ t) (b : Nat)
    (charge : ∀ i < b, 2*(i+2) ≤ 2*t+w i)
    (budget : cumulative w b ≤ t*t-t) : b+2 ≤ 2*t := by
  have bound := triangular_lower w t ht b charge
  apply Classical.byContradiction
  intro bad
  have lo : t ≤ b+1-t := by omega
  have hi : t+1 ≤ b+2-t := by omega
  have prod := Nat.mul_le_mul lo hi
  have expand : t*(t+1) = t*t+t := Nat.mul_succ _ _
  omega

#print axioms frequent_endpoint_count
end Erdos132.OutlierCharge

#print axioms Erdos132.OutlierCharge.triangular_lower

#print axioms Erdos132.OutlierCharge.frequent_endpoint_count
