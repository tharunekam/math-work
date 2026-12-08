import MultiSectorCoefficientEnvelope

namespace MultiSectorCoefficientTail

open MultiSectorCoefficientEnvelope

/-- Clear denominators in Y/(Y+1) > (s-1)/s when s is a positive integer
at most Y. -/
theorem integer_gap {Y L F s : Nat} (hL : 0 < L) (hs : 0 < s) (hY : s ≤ Y)
    (hc : Y*L ≤ (Y+1)*F) : (s-1)*L < s*F := by
  have hs' : s-1+1=s := by omega
  have cut : (s-1)*(Y+1) < s*Y := by
    calc
      _ = (s-1)*Y+(s-1) := by rw [Nat.mul_add, Nat.mul_one]
      _ < (s-1)*Y+Y := by omega
      _ = (s-1+1)*Y := by rw [Nat.add_mul, Nat.one_mul]
      _ = s*Y := congrArg (· * Y) hs'
  apply Nat.lt_of_mul_lt_mul_left (a := Y+1)
  calc
    (Y+1)*((s-1)*L) = ((s-1)*(Y+1))*L := by ac_rfl
    _ < (s*Y)*L := Nat.mul_lt_mul_of_pos_right cut hL
    _ = s*(Y*L) := Nat.mul_assoc .. 
    _ ≤ s*((Y+1)*F) := Nat.mul_le_mul_left _ hc
    _ = (Y+1)*(s*F) := by ac_rfl

private theorem power_sum (A : Nat) (xs : List Nat) : powerProduct A xs = A^xs.sum := by
  induction xs with
  | nil => simp [powerProduct]
  | cons i xs ih => simpa [powerProduct, Nat.pow_add] using congrArg (A^i * ·) ih

/-- Bound a normalized coefficient from below using only the opposing tail.
The arbitrary numerator contributes a product of normalized factors at least one. -/
theorem from_products {A K F L : Nat} (hA : 3 ≤ A) (ps ns : List Nat) (hn : ns.Nodup)
    (ht : ∀ i ∈ ns, K < i) (hF : F*plusProduct A ns = plusProduct A ps)
    (hL : L*powerProduct A ns = powerProduct A ps) :
    ((A-2)*A^K)*L ≤ ((A-2)*A^K+1)*F := by
  have cap := tail_envelope hA K ns hn ht
  have pos : 0 < powerProduct A ns := by rw [power_sum]; exact Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = ((A-2)*A^K)*powerProduct A ps := by rw [Nat.mul_assoc, hL]
    _ ≤ ((A-2)*A^K)*plusProduct A ps := Nat.mul_le_mul_left _ (lower A ps)
    _ = F*(((A-2)*A^K)*plusProduct A ns) := by rw [← hF]; ac_rfl
    _ ≤ F*(((A-2)*A^K+1)*powerProduct A ns) := Nat.mul_le_mul_left _ cap
    _ = _ := by ac_rfl

/-- Each positive k buys k additional exponents of separation per unit
increase in the least possible denominator exponent. -/
theorem power_threshold {k m D : Nat} (hm : 0 < m) (hd : D < k*m) :
    53^D ≤ (53^k-2)*(53^k)^(m-1) := by
  have hk : 0 < k := by
    by_cases hz : k = 0
    · simp [hz] at hd
    · omega
  have hrec : 53^k = 53^(k-1)*53 := by
    calc
      _ = 53^((k-1)+1) := by congr 1; omega
      _ = _ := Nat.pow_succ .. 
  have ha : 0 < (53 : Nat)^(k-1) := Nat.pow_pos (by decide)
  have hsmall : 53^(k-1) ≤ 53^k-2 := by omega
  have hmul : k * m = k*(m-1)+k := by
    calc
      _ = k*((m-1)+1) := by congr 1; omega
      _ = _ := by rw [Nat.mul_add, Nat.mul_one]
  calc
    _ ≤ 53^((k-1)+k*(m-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 53^(k-1)*(53^k)^(m-1) := by rw [Nat.pow_add, Nat.pow_mul]
    _ ≤ (53^k-2)*(53^k)^(m-1) := Nat.mul_le_mul_right _ hsmall

/-- Denominator exponents at least m give the strict coefficient gap all
the way to D < k*m; no bound on the numerator exponents is required. -/
theorem strict_lower {k m D F degree : Nat} (hm : 0 < m) (hd : D < k*m)
    (ps ns : List Nat) (hn : ns.Nodup) (ht : ∀ i ∈ ns, m ≤ i)
    (hF : F*plusProduct (53^k) ns = plusProduct (53^k) ps)
    (hdeg : degree + ns.sum = ps.sum) :
    (53^D-1)*(53^k)^degree < 53^D*F := by
  have hk : 1 ≤ k := by
    by_cases hz : k = 0
    · simp [hz] at hd
    · omega
  have hbase : 53 ≤ (53 : Nat)^k := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < 53) hk
  have deg : (53^k)^degree * powerProduct (53^k) ns = powerProduct (53^k) ps := by
    simp only [power_sum, ← Nat.pow_add, hdeg]
  have bound := from_products (by omega : 3 ≤ 53^k) ps ns hn
    (fun i hi => by have := ht i hi; omega : ∀ i ∈ ns, m-1 < i) hF deg
  exact integer_gap (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)) (power_threshold hm hd) bound

end MultiSectorCoefficientTail
