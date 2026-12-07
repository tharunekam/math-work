import H11CrossData
import H11RuzsaCore

namespace H11CrossExclusion

open H11RuzsaCore (K point fast powerTable)
open H11CrossData (exceptional lowPhase lowCode highCode invDen coord Excluded)
open H11Obstruction (mark)

set_option maxRecDepth 32000
set_option maxHeartbeats 24000000

private def invTest (k : Nat) : Bool :=
  let d : K := 1248 * ((powerTable k : K) - 1)
  let v : K := (invDen k : K)
  decide ((d = 0 ∧ v = 0) ∨ v * d = 1)

private theorem inverses_ok : (List.range 2010).all invTest = true := by decide

private theorem inv_eq (z : Nat) : (invDen (z % 2010) : K) =
    ((1248 : K) * (fast z - 1))⁻¹ := by
  let d : K := 1248 * (fast z - 1)
  let v : K := (invDen (z % 2010) : K)
  have h := List.all_eq_true.mp inverses_ok (z % 2010)
    (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hp : (d = 0 ∧ v = 0) ∨ v * d = 1 := of_decide_eq_true h
  change v = d⁻¹
  rcases hp with ⟨hd,hv⟩ | hm
  · rw [hd,hv,inv_zero]
  · have hn : d ≠ 0 := by
      intro hd
      rw [hd,mul_zero] at hm
      exact zero_ne_one hm
    calc
      v = (v*d)*d⁻¹ := by rw [mul_assoc,mul_inv_cancel₀ hn,mul_one]
      _ = d⁻¹ := by rw [hm,one_mul]

/-- A difference of two distinct core marks determines both actual endpoint codes. -/
theorem core_difference_codes {u v : Fin 1988} {z : Nat}
    (huv : u ≠ v) (hz : point v = point u + z) :
    lowCode z = point u + 1 ∧ highCode z = point v + 1 := by
  have hl : fast (point u) = lowPhase z := by
    rw [H11RuzsaCore.lower_phase_of_difference huv hz, lowPhase, div_eq_mul_inv, inv_eq]
  have hh : fast (point v) = lowPhase z * fast z :=
    (H11RuzsaCore.upper_phase_of_difference hz).trans (by rw [hl])
  have h1 : lowCode z = point u + 1 := by
    unfold lowCode
    rw [← hl, H11CrossData.coord_point]
  have h2 : highCode z = point v + 1 := by
    unfold highCode
    rw [← hh, H11CrossData.coord_point]
  exact ⟨h1, h2⟩

/-- A positive difference between distinct core marks passes both endpoint lookups. -/
theorem core_difference_not_excluded {u v : Fin 1988} {z : Nat}
    (huv : u ≠ v) (hz : point v = point u + z) : ¬ Excluded z := by
  obtain ⟨h1, h2⟩ := core_difference_codes huv hz
  unfold Excluded
  rw [h1, h2]
  omega

/-- None of the positive differences involving an exceptional mark belongs
to an ordered pair of marks in the 1,988-element Ruzsa core. -/
theorem cross_exclusion (i k : Nat) (hi : i < 61) (hk : k < 2049)
    (hne : exceptional[i]! ≠ mark k) (u v : Fin 1988) :
    point v ≠ point u + (max exceptional[i]! (mark k) - min exceptional[i]! (mark k)) := by
  intro hz
  have pos : 0 < max exceptional[i]! (mark k) - min exceptional[i]! (mark k) := by omega
  have huv : u ≠ v := by
    intro he
    subst v
    omega
  apply core_difference_not_excluded huv hz
  exact (H11CrossData.exceptional_check i k hi hk).resolve_left hne

end H11CrossExclusion
