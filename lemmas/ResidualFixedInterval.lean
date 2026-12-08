import ResidualEffectiveConclusion

set_option warningAsError true

namespace ResidualEffectiveBound

/-- Cross-multiplied endpoints for the least remaining factor in the exact Euler balance. -/
theorem least_factor_interval {G H p : Nat} {ps : List Nat} (hp : p ∈ ps)
    (least : ∀ v ∈ ps, p ≤ v) (bal : G*numerator ps = H*denominator ps) :
    G ≤ (H-G)*p ∧ (H-G)*(p+1) ≤ ps.length*H := by
  have compare : G*numerator ps ≤ H*numerator ps := by
    rw [bal]
    exact Nat.mul_le_mul_left H (denominator_le ps)
  have g_le_h := Nat.le_of_mul_le_mul_right compare (numerator_pos ps)
  have split : (H-G) + G = H := by omega
  constructor
  · obtain ⟨rest, _, hn, hd⟩ := strip_factor hp
    have scaled : (G*(p+1))*numerator rest ≤ (H*p)*numerator rest := by
      calc
        _ = G*numerator ps := by rw [hn]; ac_rfl
        _ = H*denominator ps := bal
        _ = (H*p)*denominator rest := by rw [hd]; ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left (H*p) (denominator_le rest)
    have cancel := Nat.le_of_mul_le_mul_right scaled (numerator_pos rest)
    have eqn : H*p = (H-G)*p + G*p := by rw [← Nat.add_mul, split]
    rw [Nat.mul_add, Nat.mul_one, eqn] at cancel
    omega
  · have loss := product_loss (p+1) ps (fun v hv => Nat.succ_le_succ (least v hv))
    have scaled : (H*(p+1))*numerator ps ≤ (G*(p+1) + ps.length*H)*numerator ps := by
      calc
        _ = H*((p+1)*numerator ps) := by ac_rfl
        _ ≤ H*((p+1)*denominator ps + ps.length*numerator ps) := Nat.mul_le_mul_left H loss
        _ = (p+1)*(H*denominator ps) + (ps.length*H)*numerator ps := by rw [Nat.mul_add]; ac_rfl
        _ = _ := by rw [← bal, Nat.add_mul (G*(p+1)) (ps.length*H) (numerator ps)]; ac_rfl
    have cancel := Nat.le_of_mul_le_mul_right scaled (numerator_pos ps)
    have eqn : H*(p+1) = (H-G)*(p+1) + G*(p+1) := by rw [← Nat.add_mul, split]
    rw [eqn] at cancel
    omega

/-- Integer ceiling and floor used to enumerate the next least factor. -/
theorem least_factor_division_interval {G H p : Nat} {ps : List Nat} (gap : 0 < H-G)
    (hp : p ∈ ps) (least : ∀ v ∈ ps, p ≤ v) (bal : G*numerator ps = H*denominator ps) :
    (G + (H-G) - 1) / (H-G) ≤ p ∧ p ≤ ps.length*H / (H-G) - 1 := by
  obtain ⟨lo, hi⟩ := least_factor_interval hp least bal
  constructor
  · apply (Nat.div_le_iff_le_mul_add_pred gap).2
    omega
  · have next : p+1 ≤ ps.length*H / (H-G) :=
      (Nat.le_div_iff_mul_le gap).2 (by simpa only [Nat.mul_comm (p+1)] using hi)
    omega

end ResidualEffectiveBound
