import AcceptedGap

/-! Prime gaps along a progression through a primorial center.

`AcceptedGap` is the accepted proof of Erdős 687(iii).R3.H1, compiled under
a local module name as described alongside this file.
-/

open Filter Nat

namespace Fleet687.TranslatedPrimeStrip

-- The algebraic identity is from @mucoucah's accepted R4 reduction.
-- Its declaration there is private.
private lemma coprime_add_reduced_denominator {P c t : ℕ} (hP : Squarefree P) :
    (c + (P / P.gcd c) * t).Coprime P ↔ t.Coprime (P.gcd c) := by
  let g := P.gcd c
  let d := P / g
  have hgP : g ∣ P := Nat.gcd_dvd_left P c
  have hgc : g ∣ c := Nat.gcd_dvd_right P c
  have hdg : d * g = P := Nat.div_mul_cancel hgP
  have hdg' : d.Coprime g := Nat.coprime_of_squarefree_mul (hdg ▸ hP)
  have hcd : c.Coprime d := by
    by_cases hc : c = 0
    · simp [d, g, hc, Nat.div_self (Nat.pos_of_ne_zero hP.ne_zero)]
    · exact (Nat.coprime_div_gcd_of_squarefree hP hc).symm
  change (c + d * t).Coprime P ↔ t.Coprime g
  have hg : (c + d * t).Coprime g ↔ t.Coprime g := by
    calc
      (c + d * t).Coprime g ↔ g.Coprime (c + d * t) := Nat.coprime_comm
      _ ↔ g.Coprime (d * t) := Nat.coprime_add_iff_right hgc
      _ ↔ (d * t).Coprime g := Nat.coprime_comm
      _ ↔ t.Coprime g := Nat.coprime_mul_iff_left.trans (and_iff_right hdg')
  rw [← hdg, Nat.coprime_mul_iff_right, Nat.coprime_add_mul_left_left, hg]
  exact and_iff_right hcd

/-- For sufficiently large sieve radius, the interval immediately to the
right of a center displacement contains a primorial unit whenever its
scaled length dominates the cube root of the squared scaled displacement. -/
theorem right_strip :
    ∀ᶠ x : ℕ in atTop, ∀ b c y : ℕ, c ≤ b →
      let P := primorial x
      let d := P / P.gcd c
      let t := (b - c) / d
      x ≤ t → t ^ 2 ≤ (y / d) ^ 3 →
      ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp OMA_E687_III_H1.sol
  filter_upwards [eventually_ge_atTop N] with x hx
  intro b c y hcb
  let P := primorial x
  let d := P / P.gcd c
  let t := (b - c) / d
  change x ≤ t → t ^ 2 ≤ (y / d) ^ 3 → ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P
  intro hxt hroom
  have hd : 0 < d :=
    Nat.div_pos (Nat.gcd_le_left c (primorial_pos x)) (Nat.gcd_pos_of_pos_left c (primorial_pos x))
  obtain ⟨q, hq, htq, hgap⟩ := hN t (hx.trans hxt)
  have hdiff : q - t ≤ y / d :=
    (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp (hgap.trans hroom)
  have hlower : b - c < d * q := by
    rw [mul_comm]
    exact (Nat.div_lt_iff_lt_mul hd).mp htq
  have hup : q ≤ t + y / d := by omega
  have hsum : d * q ≤ d * t + (y / d) * d := by
    simpa only [Nat.mul_add, Nat.mul_comm d (y / d)] using Nat.mul_le_mul_left d hup
  have htprod : d * t ≤ b - c := by
    rw [Nat.mul_comm d t]
    exact Nat.div_mul_le_self _ _
  have hlength := Nat.div_mul_le_self y d
  have low : b < c + d * q := by omega
  have high : c + d * q ≤ b + y := by omega
  refine ⟨c + d * q - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show b + (c + d * q - b) = c + d * q by omega]
  apply (coprime_add_reduced_denominator (squarefree_primorial x)).mpr
  exact (hq.coprime_iff_not_dvd.mpr fun hdiv ↦ (hxt.trans_lt htq).not_ge
    (hq.dvd_primorial_iff.mp hdiv)).of_dvd_right (Nat.gcd_dvd_left P c)

end Fleet687.TranslatedPrimeStrip

#print axioms Fleet687.TranslatedPrimeStrip.right_strip
