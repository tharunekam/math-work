import BinaryResidualFermat
import Mathlib.FieldTheory.Finite.Basic

namespace BinaryResidualFermat

/-- All eight normalized factors at the two prime and the two triple indices are composite. -/
theorem eight_not_prime {c : ℕ} (hc : c ∈ allResiduals) : ¬c.Prime := by
  obtain ⟨h3, fails⟩ := eight_fermat_failures hc
  intro hp
  have cop : Nat.Coprime 3 c := Nat.Coprime.symm (hp.coprime_iff_not_dvd.mpr
    (fun h => (Nat.not_le_of_gt h3) (Nat.le_of_dvd (by decide : 0 < 3) h)))
  have fermat := Nat.ModEq.pow_totient cop
  rw [Nat.totient_prime hp] at fermat
  apply fails
  change 3^(c-1) % c = 1 % c at fermat
  simpa [Nat.mod_eq_of_lt (by omega : 1 < c)] using fermat

theorem four_not_prime {c : ℕ} (hc : c ∈ residuals) : ¬c.Prime :=
  eight_not_prime (List.mem_append_left _ hc)

end BinaryResidualFermat
