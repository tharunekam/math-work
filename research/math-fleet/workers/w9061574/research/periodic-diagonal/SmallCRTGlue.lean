import SmallCRTData

namespace Erdos203Work.PeriodicDiagonal.SmallCRT

private theorem sum_tag {q s : ℕ} (tag : Point q → Fin s) (f : Fin s → ℕ) :
    (∑ x : Point q, f (tag x)) = ∑ i : Fin s, mass tag i * f i := by
  classical
  simpa [mass, Finset.sum_const, nsmul_eq_mul] using
    (Finset.sum_fiberwise' (Finset.univ : Finset (Point q)) tag f).symm

/-- Group the 16²·9²·5² base points using their three local tags. -/
theorem sum_three (f : Fin 28 → Fin 23 → Fin 9 → ℕ) :
    (∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5, f (tag16 x) (tag9 y) (tag5 z)) =
      ∑ a : Fin 28, weights16 a *
        (∑ b : Fin 23, weights9 b * (∑ c : Fin 9, weights5 c * f a b c)) := by
  have hz (a : Fin 28) (b : Fin 23) :
      (∑ z : Point 5, f a b (tag5 z)) = ∑ c : Fin 9, weights5 c * f a b c := by
    simpa only [counts5] using sum_tag tag5 (f a b)
  have hy (a : Fin 28) :
      (∑ y : Point 9, ∑ c : Fin 9, weights5 c * f a (tag9 y) c) =
      ∑ b : Fin 23, weights9 b * (∑ c : Fin 9, weights5 c * f a b c) := by
    simpa only [counts9] using sum_tag tag9 (fun b => ∑ c : Fin 9, weights5 c * f a b c)
  simp_rw [hz, hy]
  simpa only [counts16] using sum_tag tag16 (fun a =>
    ∑ b : Fin 23, weights9 b * (∑ c : Fin 9, weights5 c * f a b c))

theorem product_base_exact :
    (∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5,
      if common (tag16 x) (tag9 y) (tag5 z) = 0 then 0 else 1) = 320976 := by
  exact (sum_three (fun a b c => if common a b c = 0 then 0 else 1)).trans compressed_exact

def compressedLift : ℕ :=
  ∑ a : Fin 28, weights16 a *
    (∑ b : Fin 23, weights9 b *
      (∑ c : Fin 9, weights5 c * (if common a b c = 0 then 33 else 253)))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem compressed_lift_exact : compressedLift = 87721920 := by decide

theorem product_lift_exact :
    (∑ x : Point 16, ∑ y : Point 9, ∑ z : Point 5,
      if common (tag16 x) (tag9 y) (tag5 z) = 0 then 33 else 253) = 87721920 := by
  exact (sum_three (fun a b c => if common a b c = 0 then 33 else 253)).trans
    compressed_lift_exact

private theorem local_congruence {q k l : ℕ} (x : Point q) (i : Fin 13)
    (hk : k ≡ x.1.val [MOD q]) (hl : l ≡ x.2.val [MOD q]) (h : localOK q x i = true) :
    (selected i).a*k + (selected i).b*l ≡ (selected i).c [MOD (selected i).n.gcd q] := by
  have d := Nat.gcd_dvd_right (selected i).n q
  have he := ((Nat.ModEq.of_dvd d hk).mul_left (selected i).a).add
    ((Nat.ModEq.of_dvd d hl).mul_left (selected i).b)
  apply he.trans
  simpa only [localOK, beq_iff_eq, Nat.ModEq] using h

/-- The highest common bit provides an actual proper divisor on every lift of
the local coordinates, including arbitrarily large exponents. -/
theorem product_protected {k l : ℕ} (x : Point 16) (y : Point 9) (z : Point 5)
    (hx : k ≡ x.1.val [MOD 16] ∧ l ≡ x.2.val [MOD 16])
    (hy : k ≡ y.1.val [MOD 9] ∧ l ≡ y.2.val [MOD 9])
    (hz : k ≡ z.1.val [MOD 5] ∧ l ≡ z.2.val [MOD 5])
    (hit : common (tag16 x) (tag9 y) (tag5 z) ≠ 0) :
    Protected fourthModulus fourthResidue (2^k*3^l) := by
  let w := common (tag16 x) (tag9 y) (tag5 z)
  have hb : w.testBit w.log2 = true := Nat.testBit_log2 hit
  have hle : w ≤ labels16 (tag16 x) := Nat.and_le_left.trans Nat.and_le_left
  have hlt : w.log2 < 13 := by
    by_contra! hh
    have hp : (2 : ℕ)^13 ≤ 2^w.log2 := Nat.pow_le_pow_right (by decide) hh
    have hf := Nat.testBit_lt_two_pow ((hle.trans_lt (mask_bound (tag16 x))).trans_le hp)
    rw [hb] at hf
    contradiction
  let i : Fin 13 := ⟨w.log2, hlt⟩
  have bits : ((labels16 (tag16 x)).testBit i.val = true ∧
    (labels9 (tag9 y)).testBit i.val = true) ∧ (labels5 (tag5 z)).testBit i.val = true := by
    simpa only [w, common, i, Nat.testBit_and, Bool.and_eq_true] using hb
  have h16 := local_congruence x i hx.1 hx.2 ((tags16 x i).symm.trans bits.1.1)
  have h9 := local_congruence y i hy.1 hy.2 ((tags9 y i).symm.trans bits.1.2)
  have h5 := local_congruence z i hz.1 hz.2 ((tags5 z i).symm.trans bits.2)
  obtain ⟨h169,h1695,hn⟩ := periods_split i
  apply (selected i).protected_of_hit (rows_valid i)
  unfold AffineFiber.Hit
  rw [hn]
  exact (Nat.modEq_and_modEq_iff_modEq_mul h1695).mp
    ⟨(Nat.modEq_and_modEq_iff_modEq_mul h169).mp ⟨h16,h9⟩,h5⟩

theorem lift_density :
    (87721920 : ℚ) / (16^2 * 9^2 * 5^2 * 253) = 923/1380 ∧
    (2 : ℚ)/3 < 923/1380 := by norm_num

end Erdos203Work.PeriodicDiagonal.SmallCRT
