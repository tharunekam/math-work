import SparseCover

/-! Converting a complete one-dimensional table into divisors on a vertical exponent class. -/
namespace Erdos203Work.VerticalCriterion
open SparseCover

abbrev Valid (fuel A m U P : ℕ) (r : Row) (t : ℕ) : Prop :=
  1 < r.d ∧ r.d ≤ m ∧ r.d ∣ A ∧ 2^r.e ≡ 1 [MOD r.d] ∧ t ∣ P ∧
  t < 2^fuel ∧ powAux fuel 3 t r.d = 1 ∧ r.d ∣ 2^r.a*3^U*m+1

theorem vertical {N fuel A m U P : ℕ} (rows : Fin N → Row) (T : Fin N → ℕ)
    (cover : Covers rows 1 0) (ok : ∀ i, Valid fuel A m U P (rows i) (T i))
    (k l : ℕ) (hl : l ≡ U [MOD P]) : Protected A m (2^k*3^l) := by
  have h : ∃ i, k ≡ (rows i).a [MOD (rows i).e] := by simpa using cover k
  obtain ⟨i,hi⟩ := h
  obtain ⟨hd,hle,hdiv,h2,hT,hsmall,hpow,hterm⟩ := ok i
  have hp := power_mod_period h2 k
  rw [show k%(rows i).e=(rows i).a%(rows i).e from hi] at hp
  have htwo := hp.trans (power_mod_period h2 (rows i).a).symm
  have h3 : 3^(T i) ≡ 1 [MOD (rows i).d] := hpow ▸ powAux_correct fuel 3 (T i) _ hsmall
  have ht := power_mod_period h3 l
  rw [show l%(T i) = U%(T i) from Nat.ModEq.of_dvd hT hl] at ht
  have hthree := ht.trans (power_mod_period h3 U).symm
  have he := (((htwo.mul hthree).mul_right m).add_right 1)
  exact ⟨_,hd,hle,hdiv,(Nat.ModEq.dvd_iff he (dvd_refl _)).2 hterm⟩

/-- Every selected divisor is at most the old modulus; this bound also works
when the new multiplier is smaller than a translated representative. -/
theorem transfer_by_modulus {A B old new c : ℕ} (hA : 0 < A) (hAB : A ∣ B)
    (hnew : A ≤ new) (congr : new ≡ old [MOD A]) (h : Protected A old c) :
    Protected B new c := by
  obtain ⟨d,hd,_,hdiv,hterm⟩ := h
  have he := ((Nat.ModEq.of_dvd hdiv congr).mul_left c).add_right 1
  exact ⟨d,hd,(Nat.le_of_dvd hA hdiv).trans hnew,dvd_trans hdiv hAB,
    (Nat.ModEq.dvd_iff he (dvd_refl _)).2 hterm⟩

end Erdos203Work.VerticalCriterion
