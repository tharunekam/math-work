import DiagonalCover

namespace Erdos203Work.BandCertificate

structure Row where
  residue : ℕ
  period : ℕ
  divisor : ℕ

/-- A finite binary mask with one marked position in each period. Its
numeric value serves only as a certificate and is checked below. -/
def mask (T : ℕ) (r : Row) : ℕ :=
  ((2 ^ T - 1) / (2 ^ r.period - 1)) <<< r.residue

def unionMask (T : ℕ) (rows : List Row) : ℕ :=
  (rows.map (mask T)).foldr (· ||| ·) 0

abbrev Valid (T A v c : ℕ) (r : Row) : Prop :=
  0 < r.period ∧ r.period ∣ T ∧ 1 < r.divisor ∧ r.divisor ≤ v ∧
  r.divisor ∣ A ∧ 6 ^ r.period ≡ 1 [MOD r.divisor] ∧
  r.divisor ∣ 6 ^ r.residue * (c * v) + 1 ∧
  mask T r % 2 ^ r.period = 2 ^ r.residue ∧
  (((mask T r >>> r.period) &&& mask T r) = (mask T r >>> r.period))

private theorem marked_residue {m n r : ℕ} (hn : 0 < n)
    (base : m % 2 ^ n = 2 ^ r) (step : ((m >>> n) &&& m) = m >>> n) (j : ℕ)
    (h : m.testBit j = true) : j % n = r := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hlt : j < n
    · have he := congrArg (fun x : ℕ => x.testBit j) base
      simp [Nat.testBit_mod_two_pow, Nat.testBit_two_pow, hlt, h] at he
      rw [Nat.mod_eq_of_lt hlt]
      exact he.symm
    · let k := j - n
      have hj : k + n = j := Nat.sub_add_cancel (by omega)
      have hk : k < j := by dsimp [k]; omega
      have hshift : (m >>> n).testBit k = true := by
        rw [Nat.testBit_shiftRight, Nat.add_comm n k, hj]; exact h
      have he := congrArg (fun x : ℕ => x.testBit k) step
      have hkbit : m.testBit k = true := by
        simpa only [Nat.testBit_and, hshift, Bool.true_and] using he
      have hkmod := ih k hk hkbit
      rw [← hj, Nat.add_mod_right]
      exact hkmod

private theorem union_witness (T j : ℕ) (rs : List Row)
    (hb : (unionMask T rs).testBit j = true) :
    ∃ r ∈ rs, (mask T r).testBit j = true := by
  induction rs with
  | nil => simp [unionMask] at hb
  | cons a rs ih =>
    change ((mask T a) ||| unionMask T rs).testBit j = true at hb
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with ha | ht
    · exact ⟨a, by simp, ha⟩
    · obtain ⟨r, hr, hb'⟩ := ih ht
      exact ⟨r, by simp [hr], hb'⟩

/-- Kernel reflection of a complete finite congruence cover. Every selected
binary position is separately certified to indicate an actual proper divisor. -/
theorem full_diagonal {T A v c : ℕ} {rs : List Row} (hT : 0 < T)
    (hv : ∀ r ∈ rs, Valid T A v c r)
    (hfull : unionMask T rs = 2 ^ T - 1) (t : ℕ) :
    Protected A v (6 ^ t * c) := by
  have hb : (unionMask T rs).testBit (t % T) = true := by
    rw [hfull, Nat.testBit_two_pow_sub_one]
    simp [Nat.mod_lt _ hT]
  obtain ⟨r, hr, hbit⟩ := union_witness T _ rs hb
  obtain ⟨hn, hnT, h1, hle, hA, hper, hdiv, hbase, hstep⟩ := hv r hr
  have hres := marked_residue hn hbase hstep _ hbit
  rw [Nat.mod_mod_of_dvd _ hnT] at hres
  have hpow := power_mod_period hper t
  rw [hres] at hpow
  have he := (hpow.mul_right (c * v)).add_right 1
  refine ⟨r.divisor, h1, hle, hA, ?_⟩
  simpa [Nat.mul_assoc] using (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hdiv

end Erdos203Work.BandCertificate
