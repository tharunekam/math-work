namespace Fleet661

/-- Elementary exponential cap for the height in the bounded split-prime family. -/
theorem primorial_split_height_le_two_pow (r : ℕ) (hr : 0 < r) :
    (2 * (((4^(2*r))*r)^2+1))^r ≤ 2^(10*r^2) := by
  have hrp : 2*r ≤ (2:ℕ)^r := by
    cases r with
    | zero => omega
    | succ j =>
      have hj : j < (2:ℕ)^j := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
  let t : ℕ := 4^(2*r)*r
  have ht : 0 < t := Nat.mul_pos (by positivity) hr
  have hbase : 2*(t^2+1) ≤ (2*t)^2 := by
    have hts : 0 < t^2 := by positivity
    calc
      2*(t^2+1) ≤ 2*(t^2+t^2) := Nat.mul_le_mul_left 2 (Nat.add_le_add_left hts (t^2))
      _ = (2*t)^2 := by ring
  have hsize : 2*t ≤ (2:ℕ)^(5*r) := by
    calc
      2*t = 4^(2*r)*(2*r) := by dsimp [t]; ring
      _ ≤ 4^(2*r)*2^r := Nat.mul_le_mul_left _ hrp
      _ = 2^(5*r) := by
        rw [show (4:ℕ) = 2^2 by decide, ← pow_mul, ← pow_add]
        congr 1
        omega
  have hsq := Nat.pow_le_pow_left hsize 2
  calc
    (2*(t^2+1))^r ≤ (((2:ℕ)^(5*r))^2)^r := Nat.pow_le_pow_left (hbase.trans hsq) r
    _ = 2^(10*r^2) := by
      rw [← pow_mul, ← pow_mul]
      congr 1
      ring

/-- Explicit imbalance and palette cutoffs with no remaining existential
arithmetic parameter. The larger color has exactly n points. -/
theorem explicit_two_power_imbalance_planar_masks (r n : ℕ) (hr : 0 < r)
    (hn : (2^(10*r^2) : ℕ)^2 ≤ n) :
    ∃ A B : Finset (EuclideanSpace ℝ (Fin 2)),
      A.card = n ∧ B.card = n/(2^(10*r^2)) ∧ Disjoint A B ∧
      (Erdos661.crossDistanceSet A B).card ≤ (representedNatUpTo (16*n/2^r)).card := by
  classical
  obtain ⟨H,hH,hHb,hconfig⟩ := bounded_split_family_planar_masks r hr
  have hh := hHb.trans (primorial_split_height_le_two_pow r hr)
  obtain ⟨A,B,ha,hb,hd,hk⟩ := hconfig n ((Nat.pow_le_pow_left hh 2).trans hn)
  have hs : n/2^(10*r^2) ≤ B.card := (Nat.div_le_div_left hh hH).trans hb.ge
  have hmin := unequalCrossMinimum_le_of_large_masks ha.ge hs hd
  obtain ⟨U,V,hu,hv,huv,hcount⟩ := unequalCrossMinimum_attained n (n/2^(10*r^2))
  exact ⟨U,V,hu,hv,huv,hcount.trans_le (hmin.trans hk)⟩

end Fleet661
