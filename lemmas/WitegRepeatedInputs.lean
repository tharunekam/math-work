import WitegRepeatedUpper
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Defs

namespace WitegForest

/-- The divisibilities in the registered H3 imply all exponent lower bounds
in the executable's repeated-prime cap. -/
theorem registered_repeated_le_base {n w z : ℕ} (mode : Mode)
    (rep : ∀ q, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q=w ∨ q=z)
    (binary : 128 ≤ padicValNat 2 n) (multiple : 32 ∣ n.factorization w)
    (large : 2^53 ≤ z) :
    let u := 2^n.factorization 2
    let v := w^n.factorization w
    let t := z^n.factorization z
    Fraction.value (⟨(u+1)*(v+1)*(t+1),u*v*t⟩ : Fraction) ≤
      Fraction.value (makeConfig w 53 mode).base := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [padicValNat_zero_right] at binary
    omega
  obtain ⟨wp,_,w2⟩ := (rep w).mpr (Or.inl rfl)
  obtain ⟨zp,_,z2⟩ := (rep z).mpr (Or.inr rfl)
  have wf : 2 ≤ n.factorization w := (wp.pow_dvd_iff_le_factorization hn).mp w2
  have zg : 2 ≤ n.factorization z := (zp.pow_dvd_iff_le_factorization hn).mp z2
  have bin : 128 ≤ n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  exact actual_repeated_le_base mode wp.pos large bin (Nat.le_of_dvd (by omega) multiple) zg

#print axioms registered_repeated_le_base
end WitegForest
