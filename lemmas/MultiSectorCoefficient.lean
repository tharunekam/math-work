import MultiSectorCoefficientEnvelope

/-! An integer form of the uniform coefficient estimate.  A sector is
specified by its exact two Möbius products and the corresponding degrees.
No prime bound, index bound or bound on the number of factors is used. -/
namespace MultiSectorCoefficient

open MultiSectorCoefficientEnvelope

private theorem power_sum (A : Nat) (xs : List Nat) : powerProduct A xs = A^xs.sum := by
  induction xs with
  | nil => simp [powerProduct]
  | cons i xs ih =>
    simpa [powerProduct, Nat.pow_add] using congrArg (A^i * ·) ih

/-- Uniform bounds for a quotient of products with distinct positive exponents
on each side. The quotient itself is given by its integral cross product. -/
theorem uniform {A F degree : Nat} (hA : 3 ≤ A) (ps ns : List Nat)
    (hp : ps.Nodup) (hn : ns.Nodup)
    (hpp : ∀ i ∈ ps, 0 < i) (hnp : ∀ i ∈ ns, 0 < i)
    (hF : F * plusProduct A ns = plusProduct A ps)
    (hd : degree + ns.sum = ps.sum) :
    (A-2)*A^degree ≤ (A-1)*F ∧ (A-2)*F ≤ (A-1)*A^degree := by
  have ha : 0 < A := by omega
  have hnpow : 0 < powerProduct A ns := by rw [power_sum]; exact Nat.pow_pos ha
  have hpprod := lower A ps
  have hnprod := lower A ns
  have pcap := envelope hA ps hp hpp
  have ncap := envelope hA ns hn hnp
  have deg : A^degree * powerProduct A ns = powerProduct A ps := by
    simp only [power_sum, ← Nat.pow_add, hd]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hnpow
    calc
      _ = (A-2)*powerProduct A ps := by rw [Nat.mul_assoc, deg]
      _ ≤ (A-2)*plusProduct A ps := Nat.mul_le_mul_left _ hpprod
      _ = F*((A-2)*plusProduct A ns) := by rw [← hF]; ac_rfl
      _ ≤ F*((A-1)*powerProduct A ns) := Nat.mul_le_mul_left _ ncap
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_right _ hnpow
    calc
      _ ≤ (A-2)*F*plusProduct A ns := Nat.mul_le_mul_left _ hnprod
      _ = (A-2)*plusProduct A ps := by rw [Nat.mul_assoc, hF]
      _ ≤ (A-1)*powerProduct A ps := pcap
      _ = _ := by rw [← deg]; ac_rfl

/-- At A=53^k the normalized coefficient lies strictly above
1−53^(−D) whenever D<k. -/
theorem strict_lower {k D F degree : Nat} (h : D < k)
    (low : (53^k-2)*((53^k)^degree) ≤ (53^k-1)*F) :
    (53^D-1)*((53^k)^degree) < 53^D*F := by
  have a : 1 < 53^k := Nat.one_lt_pow (by omega) (by decide)
  have da : 53^D < 53^k - 1 := by
    have hstep := Nat.pow_le_pow_right (by decide : 0 < 53) (by omega : D+1 ≤ k)
    rw [Nat.pow_succ] at hstep
    have hpos : 0 < 53^D := Nat.pow_pos (by decide)
    omega
  have dpos : 0 < 53^D := Nat.pow_pos (by decide)
  have gap : (53^k-1)*(53^D-1) < 53^D*(53^k-2) := by
    have ea : 53^k-1 = (53^k-2)+1 := by omega
    have ed : 53^D = (53^D-1)+1 := by omega
    calc
      _ = (53^k-2)*(53^D-1)+(53^D-1) := by rw [ea, Nat.add_one_mul]
      _ < (53^k-2)*(53^D-1)+(53^k-2) := Nat.add_lt_add_left (by omega) _
      _ = _ := by rw [← Nat.mul_add_one, ← ed, Nat.mul_comm]
  have powpos : 0 < (53^k)^degree := Nat.pow_pos (by omega)
  apply Nat.lt_of_mul_lt_mul_left (a := 53^k-1)
  calc
    _ = ((53^k-1)*(53^D-1))*((53^k)^degree) := by ac_rfl
    _ < (53^D*(53^k-2))*((53^k)^degree) := Nat.mul_lt_mul_of_pos_right gap powpos
    _ ≤ 53^D*((53^k-1)*F) := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ low
    _ = _ := by ac_rfl

end MultiSectorCoefficient
