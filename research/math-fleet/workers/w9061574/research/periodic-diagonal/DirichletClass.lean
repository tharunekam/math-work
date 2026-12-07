import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic

namespace Erdos203Work.PeriodicDiagonal

/-- A fixed coefficient has arbitrarily large prime-producing multipliers in
an ordinary residue class precisely when the modulus gives no common divisor. -/
theorem prime_values_in_class_iff (A c m : ℕ) (hA : 0 < A) (hc : 0 < c) :
    (∀ B : ℕ, ∃ z : ℕ, B < z ∧ z ≡ m [MOD A] ∧ (c*z+1).Prime) ↔
      (c*m+1).Coprime A := by
  constructor
  · intro h
    obtain ⟨z,hz,he,hp⟩ := h A
    let d := (c*m+1).gcd A
    have hdA : d ∣ A := Nat.gcd_dvd_right _ _
    have hdm : d ∣ c*m+1 := Nat.gcd_dvd_left _ _
    have hdz : d ∣ c*z+1 :=
      (Nat.ModEq.dvd_iff (((Nat.ModEq.of_dvd hdA he).mul_left c).add_right 1) (dvd_refl _)).2 hdm
    have small := Nat.le_of_dvd hA hdA
    have larg := Nat.mul_le_mul_right z (show 1 ≤ c by omega)
    apply Nat.coprime_iff_gcd_eq_one.mpr
    rcases hp.eq_one_or_self_of_dvd d hdz with h1 | h2
    · exact h1
    · omega
  · intro h B
    have hc' : (c*m+1).Coprime c :=
      (Nat.coprime_mul_left_add_left 1 c m).2 (by simp)
    have cop : (c*m+1).Coprime (c*A) := Nat.coprime_mul_iff_right.mpr ⟨hc',h⟩
    obtain ⟨p,hpgt,hp,he⟩ := Nat.forall_exists_prime_gt_and_modEq
      (max (c*m+1) (c*B+1)) (Nat.mul_ne_zero hc.ne' hA.ne') cop
    have hmp : c*m+1 ≤ p := (le_max_left _ _).trans hpgt.le
    have hBp : c*B+1 < p := (le_max_right _ _).trans_lt hpgt
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' hmp).mp he.symm
    have hval : p = c*(m+A*j)+1 := by
      calc
        p = (p-(c*m+1))+(c*m+1) := (Nat.sub_add_cancel hmp).symm
        _ = _ := by rw [hj]; ring
    have hlt : c*B < c*(m+A*j) := by omega
    exact ⟨m+A*j, Nat.lt_of_mul_lt_mul_left hlt, Nat.add_mul_mod_self_left m A j, hval ▸ hp⟩

end Erdos203Work.PeriodicDiagonal
