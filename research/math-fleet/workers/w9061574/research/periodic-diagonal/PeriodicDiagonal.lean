import DiagonalCover

namespace Erdos203Work.PeriodicDiagonal

/-- Each row gives its divisor and a multiplicative period for 2 modulo that divisor. -/
def lowerRow (r : ℕ) : ℕ × ℕ :=
  if r % 2 = 0 then (7, 3)
  else if r % 4 = 1 then (37, 36)
  else if r % 8 = 3 then (1297, 648)
  else if r = 7 then (17, 8)
  else (98801, 49400)

def middleRow (r : ℕ) : ℕ × ℕ :=
  if r % 3 = 0 then (43, 14)
  else if r % 6 = 1 then (31, 5)
  else if r % 12 = 4 then (13, 12)
  else if r % 12 = 10 then (97, 48)
  else if r % 9 = 2 then (19, 18)
  else if r % 9 = 5 then (2467, 2466)
  else if r % 18 = 8 then (46441, 645)
  else if r = 17 then (73, 9)
  else (541, 540)

private abbrev RowFacts (T shift r : ℕ) (row : ℕ × ℕ) : Prop :=
  1 < row.1 ∧ row.1 ≤ middleResidue ∧ row.1 ∣ enlargedModulus ∧
  2 ^ row.2 ≡ 1 [MOD row.1] ∧ 6 ^ T ≡ 1 [MOD row.1] ∧
  row.1 ∣ 6 ^ r * 2 ^ shift * middleResidue + 1

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 8192 in
private theorem lowerFacts : ∀ i : Fin 16, RowFacts 16 1 i.val (lowerRow i.val) := by decide

set_option exponentiation.threshold 50000 in
set_option maxRecDepth 8192 in
private theorem middleFacts : ∀ i : Fin 36, RowFacts 36 0 i.val (middleRow i.val) := by decide

private theorem lift_row {k l T shift : ℕ} {row : ℕ × ℕ}
    (facts : RowFacts T shift (l % T) row)
    (hk : k ≡ l + shift [MOD row.2]) :
    Protected enlargedModulus middleResidue (2 ^ k * 3 ^ l) := by
  obtain ⟨h1, hle, hdiv, htwo, hsix, hrow⟩ := facts
  have hx := power_mod_period htwo k
  rw [show k % row.2 = (l + shift) % row.2 from hk] at hx
  have hy := (hx.trans (power_mod_period htwo (l + shift)).symm).mul_right (3 ^ l)
  have he : (2 : ℕ) ^ (l + shift) * 3 ^ l = 6 ^ l * 2 ^ shift := by
    rw [pow_add, show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    ring
  rw [he] at hy
  have hz := hy.trans ((power_mod_period hsix l).mul_right (2 ^ shift))
  exact ⟨row.1, h1, hle, hdiv,
    (Nat.ModEq.dvd_iff ((hz.mul_right middleResidue).add_right 1) (dvd_refl _)).2 hrow⟩

/-- Three periodic tests for the exponent pair. -/
def Covered (k l : ℕ) : Prop :=
  l % 4 = (k + 1) % 4 ∨ k ≡ l + 1 [MOD (lowerRow (l % 16)).2] ∨
  k ≡ l [MOD (middleRow (l % 36)).2]

theorem covered_protected (k l : ℕ) (h : Covered k l) :
    Protected enlargedModulus middleResidue (2 ^ k * 3 ^ l) := by
  rcases h with h | h | h
  · exact (quarter_plane_protected k l h).transfer (by decide) (by decide) (by decide)
  · exact lift_row (k := k) (l := l) (T := 16) (shift := 1) (row := lowerRow (l % 16))
      (lowerFacts ⟨l % 16, Nat.mod_lt _ (by decide)⟩) h
  · exact lift_row (k := k) (l := l) (T := 36) (shift := 0) (row := middleRow (l % 36))
      (middleFacts ⟨l % 36, Nat.mod_lt _ (by decide)⟩) (by simpa using h)

/-- One and the same seventh-power multiplier works on the entire periodic set
and any chosen finite list of positive coefficients. -/
theorem finite_plus_periodic (cs : List ℕ) (hc : ∀ c ∈ cs, 0 < c) :
    ∃ y : ℕ, 2 ≤ y ∧ (y ^ 7).Coprime 6 ∧
      (∀ c ∈ cs, ¬ (c * y ^ 7 + 1).Prime) ∧
      (∀ k l : ℕ, Covered k l → ¬ (2 ^ k * 3 ^ l * y ^ 7 + 1).Prime) := by
  obtain ⟨y, B, hle, hy, hAB, _, hf⟩ :=
    finite_extension 7 (by decide) cs enlargedModulus enlargedSeed (by decide) (by decide) hc
  have hlarge : y ^ 7 ≡ middleResidue [MOD enlargedModulus] :=
    (hy.pow 7).trans (by decide : enlargedSeed ^ 7 ≡ middleResidue [MOD enlargedModulus])
  have hle' : middleResidue ≤ y ^ 7 :=
    (show middleResidue ≤ enlargedSeed ^ 7 by decide).trans (Nat.pow_le_pow_left hle 7)
  have hr : y ^ 7 % 6 = 1 :=
    (Nat.ModEq.of_dvd (by decide : 6 ∣ enlargedModulus) hlarge).trans
      (by decide : middleResidue ≡ 1 [MOD 6])
  have hcop : (y ^ 7).Coprime 6 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hr]
    decide
  exact ⟨y, (show 2 ≤ enlargedSeed by decide).trans hle, hcop,
    fun c h => (hf c h).nonprime (hc c h),
    fun k l h => ((covered_protected k l h).transfer hAB hle' hlarge).nonprime (by positivity)⟩

end Erdos203Work.PeriodicDiagonal
