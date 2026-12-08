import Mathlib

namespace E1052.ProgressionFloor

/-- A product over a half-open interval, written recursively so both endpoints are explicit. -/
def intervalProduct (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => intervalProduct f a n * f (a + n)

theorem factor_dvd_intervalProduct (f : ℕ → ℕ) (a i n : ℕ) (hi : i < n) :
    f (a + i) ∣ intervalProduct f a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    change f (a + i) ∣ intervalProduct f a n * f (a + n)
    by_cases h : i = n
    · subst i
      exact ⟨intervalProduct f a n, Nat.mul_comm _ _⟩
    · obtain ⟨m, hm⟩ := ih (by omega)
      exact ⟨m * f (a + n), by rw [hm, Nat.mul_assoc]⟩

theorem intervalProduct_append (f : ℕ → ℕ) (a n m : ℕ) :
    intervalProduct f a (n + m) = intervalProduct f a n * intervalProduct f (a + n) m := by
  induction m with
  | zero => simp [intervalProduct]
  | succ m ih => simp only [Nat.add_succ, intervalProduct, ih, Nat.mul_assoc, Nat.add_assoc]

/-- A checked unit residue excludes every possible divisor among the indexed factors. -/
theorem exclude_from_residue {C v a n i : ℕ} (f : ℕ → ℕ) (hi : i < n)
    (hResidue : intervalProduct f a n ≡ v [MOD C]) (hUnit : Nat.gcd v C = 1)
    (hNonunit : 1 < f (a + i)) : ¬ f (a + i) ∣ C := by
  intro hC
  have ht := factor_dvd_intervalProduct f a i n hi
  have hv : f (a + i) ∣ v :=
    Nat.modEq_zero_iff_dvd.mp ((hResidue.of_dvd hC).symm.trans (Nat.modEq_zero_iff_dvd.mpr ht))
  have hone := Nat.dvd_gcd hv hC
  rw [hUnit] at hone
  have heq := Nat.dvd_one.mp hone
  omega

def cofactor : ℕ := (2^3328 + 1) / ((2^256 + 1) * 13313 * 39937)
def representative (k : ℕ) : ℕ := 13313 + 39936 * k

/-- Exact residue recorded from all sixteen complete arithmetic-progression products. -/
def residue52 : ℕ := 6709369198207928849722670081917972055820591789146440817411544482561532300757033215134225600419686632203506333120514136387578908140377149122190529595419232539968551028145211946138231664418545737049800277850631477542593608952324258140688514356156797041375878283443263977284629035812253963182860667218184774383853568608833384887251169587485625122138136222130031546881998555177351433310718523042307755663524222836295591160052971716882607429124429275030145556894524742753114511367627440237803986523020081518693627995281231354907325247963381148229916198706927238941427969382967251746462594695999288832460711962642122887449027992880468224353801104058534483547974578506155267536515166526620203057408274262451363956503013885653944865966991566547012956779194377498163464910272052956603961038386127336488885733962108211447321843185283643717492079833207570113897903820936138860805101085214597118281597936956871550159992806247630

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem residue52_unit : Nat.gcd residue52 cofactor = 1 := by
  decide +kernel

private theorem indices52 (k : ℕ)
    (lo : 2^51 < representative k) (hi : representative k ≤ 2^52) :
    56385211681 ≤ k ∧ k < 56385211681 + 56385211681 := by
  norm_num [representative] at lo hi ⊢ <;> omega

/-- Extend the previous floor using just the exact full-product evaluation.
The numerical coprimality and both progression endpoints are discharged here. -/
theorem lift52
    (old : ∀ k, representative k ≤ 2^51 → ¬ representative k ∣ cofactor)
    (evaluation : intervalProduct representative 56385211681 56385211681 ≡ residue52 [MOD cofactor])
    (k : ℕ) (hk : representative k ≤ 2^52) : ¬ representative k ∣ cofactor := by
  by_cases h : representative k ≤ 2^51
  · exact old k h
  · obtain ⟨hl, hu⟩ := indices52 k (Nat.lt_of_not_ge h) hk
    have heq : 56385211681 + (k - 56385211681) = k := by omega
    have ht : k - 56385211681 < 56385211681 := by omega
    have hn : 1 < representative (56385211681 + (k - 56385211681)) := by
      rw [heq]
      unfold representative
      omega
    have result := exclude_from_residue representative ht evaluation residue52_unit hn
    rwa [heq] at result

end E1052.ProgressionFloor
