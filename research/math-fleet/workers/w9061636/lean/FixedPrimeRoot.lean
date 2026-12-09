import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic

namespace BealCM

/-- A unit has a pth root when p is coprime to the group exponent bound φ(m). -/
theorem root_of_unit_totient (m p c : ℕ) (hm : 0 < m) (hp : 0 < p)
    (hpc : p.Coprime m.totient) (hc : c.Coprime m) :
    ∃ u : ℕ, u.Coprime m ∧ u ^ p ≡ c [MOD m] := by
  let d := m.totient.totient - 1
  have hd : d + 1 = m.totient.totient := by
    have := Nat.totient_pos.mpr (Nat.totient_pos.mpr hm)
    dsimp [d]
    omega
  have periodic : p ^ d * p ≡ 1 [MOD m.totient] := by
    rw [← pow_succ, hd]
    exact Nat.ModEq.pow_totient hpc
  obtain ⟨k,hk⟩ := periodic.symm.dvd'
  have hpos : 0 < p ^ d * p := by positivity
  have he : p ^ d * p = m.totient * k + 1 := by omega
  refine ⟨c ^ (p ^ d), hc.pow_left _, ?_⟩
  rw [← pow_mul, he, pow_succ, pow_mul]
  simpa using ((Nat.ModEq.pow_totient hc).pow k).mul_right c

/-- On the coprime part of the modulus, the vanishing fifth-power coordinate
leaves a literal pth power. The other component is solved by the unit lemma. -/
theorem glue_fifth_cube_root (a b p x v : ℕ) (ha : 0 < a) (hp : 0 < p)
    (hab : a.Coprime b) (hpφ : p.Coprime a.totient) (hxb : b ∣ x)
    (hc : (x ^ 5 + (v ^ p) ^ 3).Coprime a) :
    ∃ z : ℕ, z ^ p ≡ x ^ 5 + (v ^ p) ^ 3 [MOD a * b] ∧
      z ≡ v ^ 3 [MOD b] ∧ z.Coprime a := by
  obtain ⟨w,hw,hwroot⟩ := root_of_unit_totient a p _ ha hp hpφ hc
  let z := Nat.chineseRemainder hab w (v ^ 3)
  have hza := z.property.1
  have hzb := z.property.2
  have left := (hza.pow p).trans hwroot
  have zero : x ^ 5 ≡ 0 [MOD b] := by
    simpa using hxb.modEq_zero_nat.pow 5
  have reorder : (v ^ 3) ^ p = (v ^ p) ^ 3 := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have right : z.val ^ p ≡ x ^ 5 + (v ^ p) ^ 3 [MOD b] := by
    apply (hzb.pow p).trans
    rw [reorder]
    simpa using zero.symm.add (Nat.ModEq.refl ((v ^ p) ^ 3))
  refine ⟨z.val,(Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨left,right⟩,hzb,?_⟩
  apply Nat.coprime_of_dvd
  intro q pr hqz hqa
  exact (pr.coprime_iff_not_dvd.mp (hw.coprime_dvd_right hqa).symm)
    ((hza.dvd_iff hqa).mp hqz)

#print axioms root_of_unit_totient
#print axioms glue_fifth_cube_root
end BealCM
