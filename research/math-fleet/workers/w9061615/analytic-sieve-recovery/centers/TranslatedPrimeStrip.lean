import AcceptedGap

/-!
# Prime gaps along a progression through a primorial center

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

/-- A progression survivor from the exact first and last multiplier indices.
The right endpoint is included and the barred block starts at `b + 1`. -/
theorem right_strip_exact :
    ∀ᶠ x : ℕ in atTop, ∀ b c y : ℕ, c ≤ b →
      let P := primorial x
      let d := P / P.gcd c
      let t := (b - c) / d
      let u := (b + y - c) / d
      x ≤ t → t ^ 2 ≤ (u - t) ^ 3 →
      ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp OMA_E687_III_H1.sol
  filter_upwards [eventually_ge_atTop N] with x hx
  intro b c y hcb
  let P := primorial x
  let d := P / P.gcd c
  let t := (b - c) / d
  let u := (b + y - c) / d
  change x ≤ t → t ^ 2 ≤ (u - t) ^ 3 → ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P
  intro hxt hroom
  have hd : 0 < d :=
    Nat.div_pos (Nat.gcd_le_left c (primorial_pos x)) (Nat.gcd_pos_of_pos_left c (primorial_pos x))
  obtain ⟨q, hq, htq, hgap⟩ := hN t (hx.trans hxt)
  have hdiff : q - t ≤ u - t :=
    (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp (hgap.trans hroom)
  have hlow : b - c < q * d := (Nat.div_lt_iff_lt_mul hd).mp htq
  have hqu : q ≤ u := by omega
  have hhigh : q * d ≤ b + y - c := (Nat.le_div_iff_mul_le hd).mp hqu
  rw [Nat.mul_comm q d] at hlow hhigh
  refine ⟨c + d * q - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show b + (c + d * q - b) = c + d * q by omega]
  apply (coprime_add_reduced_denominator (squarefree_primorial x)).mpr
  exact (hq.coprime_iff_not_dvd.mpr fun hdiv ↦ (hxt.trans_lt htq).not_ge
    (hq.dvd_primorial_iff.mp hdiv)).of_dvd_right (Nat.gcd_dvd_left P c)

/-- A sufficient condition independent of the remainder of the displacement. -/
theorem right_strip :
    ∀ᶠ x : ℕ in atTop, ∀ b c y : ℕ, c ≤ b →
      let P := primorial x
      let d := P / P.gcd c
      let t := (b - c) / d
      x ≤ t → t ^ 2 ≤ (y / d) ^ 3 →
      ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P := by
  filter_upwards [right_strip_exact] with x h
  intro b c y hcb
  let P := primorial x
  let d := P / P.gcd c
  let t := (b - c) / d
  let u := (b + y - c) / d
  change x ≤ t → t ^ 2 ≤ (y / d) ^ 3 → ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P
  intro hxt hroom
  apply h b c y hcb hxt
  change t ^ 2 ≤ (u - t) ^ 3
  have hd : 0 < d :=
    Nat.div_pos (Nat.gcd_le_left c (primorial_pos x)) (Nat.gcd_pos_of_pos_left c (primorial_pos x))
  have ht : t * d ≤ b - c := Nat.div_mul_le_self _ _
  have hy := Nat.div_mul_le_self y d
  have hmul : (t + y / d) * d ≤ b + y - c := by
    rw [Nat.add_mul]
    omega
  have hu : t + y / d ≤ u := (Nat.le_div_iff_mul_le hd).mpr hmul
  have hlen : y / d ≤ u - t := by omega
  exact hroom.trans (Nat.pow_le_pow_left hlen 3)

/-- Reflecting a block in a primorial period gives the exact criterion for a
center beyond its right endpoint. The shift by one preserves both endpoints. -/
theorem left_strip_exact :
    ∀ᶠ x : ℕ in atTop, ∀ b c y : ℕ, b + y < c → c ≤ primorial x →
      let P := primorial x
      let d := P / P.gcd c
      let t := (c - (b + y) - 1) / d
      let u := (c - b - 1) / d
      x ≤ t → t ^ 2 ≤ (u - t) ^ 3 →
      ∃ m ∈ Finset.Icc 1 y, (b + m).Coprime P := by
  filter_upwards [right_strip_exact] with x h
  intro b c y hbc hc
  let P := primorial x
  have hcp : c ≤ P := hc
  have hstart : P - (b + y) - 1 - (P - c) = c - (b + y) - 1 := by omega
  have hend : P - (b + y) - 1 + y - (P - c) = c - b - 1 := by omega
  have reflected := h (P - (b + y) - 1) (P - c) y (by omega)
  dsimp only at reflected
  rw [Nat.gcd_self_sub_right hcp, hstart, hend] at reflected
  intro hxt hroom
  obtain ⟨m, hm, hz⟩ := reflected hxt hroom
  obtain ⟨hm1, hmy⟩ := Finset.mem_Icc.mp hm
  refine ⟨y + 1 - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  rw [show b + (y + 1 - m) = P - (P - (b + y) - 1 + m) by omega]
  exact (Nat.coprime_self_sub_left (by omega : P - (b + y) - 1 + m ≤ P)).mpr hz

end Fleet687.TranslatedPrimeStrip

#print axioms Fleet687.TranslatedPrimeStrip.right_strip_exact
#print axioms Fleet687.TranslatedPrimeStrip.right_strip
#print axioms Fleet687.TranslatedPrimeStrip.left_strip_exact
