import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

/-! A prime with an odd period for 2 cannot be a terminal factor of the
binary component. If it occurs on the squarefree side of the balance equation
and misses the fixed coefficient, another, strictly larger prime must use it.
-/
open scoped BigOperators
namespace SevenForcedSuccessor

theorem not_terminal {q d : ℕ} (hq : 2 < q) (ho : Odd d)
    (hper : 2^d ≡ 1 [MOD q]) (m : ℕ) : ¬ q ∣ 2^m + 1 := by
  intro hd
  have hpow : q ∣ (2^m)^d + 1 := by
    simpa only [one_pow] using hd.trans (ho.nat_add_dvd_pow_add_pow (2^m) 1)
  have hcon : (2^m)^d + 1 ≡ 2 [MOD q] := by
    simpa only [← pow_mul, Nat.mul_comm d m, one_pow, one_add_one_eq_two] using
      (hper.pow m).add_right 1
  have htwo : q ∣ 2 := Nat.modEq_zero_iff_dvd.mp
    (hcon.symm.trans (Nat.modEq_zero_iff_dvd.mpr hpow))
  exact (Nat.not_le_of_gt hq) (Nat.le_of_dvd (by decide) htwo)

theorem successor {P : Finset ℕ} {m K B q d : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^m+1) * K * ∏ p ∈ P, (p+1) = B * ∏ p ∈ P, p)
    (hq : q ∈ P) (hK : ¬ q ∣ K) (ho : Odd d) (hper : 2^d ≡ 1 [MOD q]) :
    ∃ p ∈ P, q < p ∧ q ∣ p+1 := by
  obtain ⟨hqP,hq2⟩ := hP q hq
  have hgt := hqP.two_le
  have hqd : q ∣ (2^m + 1) * K * ∏ p ∈ P, (p+1) := by
    rw [balance]
    exact (Finset.dvd_prod_of_mem (fun p => p) hq).mul_left B
  rcases hqP.dvd_mul.mp hqd with h | h
  · exact ((hqP.dvd_mul.mp h).elim (not_terminal (by omega) ho hper m) hK).elim
  obtain ⟨p,hp,hd⟩ := (Prime.dvd_finsetProd_iff hqP.prime _).mp h
  obtain ⟨hpP,hp2⟩ := hP p hp
  have hne : q ≠ p := by
    rintro rfl
    exact hqP.not_dvd_one ((Nat.dvd_add_right (dvd_refl _)).mp hd)
  have hqp := Nat.le_of_dvd (Nat.succ_pos p) hd
  obtain ⟨a,ha⟩ := hqP.odd_of_ne_two hq2
  obtain ⟨b,hb⟩ := hpP.odd_of_ne_two hp2
  exact ⟨p, hp, by omega, hd⟩

theorem seven_must_grow {P : Finset ℕ} {m B : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2^m+1) * 2188 * ∏ p ∈ P, (p+1) = B * ∏ p ∈ P, p)
    (h7 : 7 ∈ P) : ∃ p ∈ P, 7 < p ∧ 7 ∣ p+1 :=
  successor hP balance h7 (by decide) (d := 3) (by decide) (by decide)

end SevenForcedSuccessor

#print axioms SevenForcedSuccessor.not_terminal
#print axioms SevenForcedSuccessor.successor
#print axioms SevenForcedSuccessor.seven_must_grow
