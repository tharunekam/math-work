import OMAStatements.S_oeis_a401119
import FleetResearch.W23.A401119.TwentyLogChecksC
import FleetResearch.W23.A401119.TwentyCRT
import Mathlib

namespace MathFleet.W23.A401119

open OMA.S_oeis_a401119

def twentyLogIndexCheck (i : ℕ) : Bool :=
  match twentyLogGroups[i/64]? with
  | none => false
  | some g =>
    match g[i%64]? with
    | none => false
    | some row => row.1 == twentyRefExponent i

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem twenty_log_indices_certified :
    (List.range 1288).all twentyLogIndexCheck=true := by decide +kernel

theorem twenty_first_1288_excluded {i : ℕ} (hi : i<1288) : diffUnif 20 (twentyRefExponent i)≠4 := by
  have h := List.all_eq_true.mp twenty_log_indices_certified i (List.mem_range.mpr hi)
  unfold twentyLogIndexCheck at h
  cases hg : twentyLogGroups[i/64]? with
  | none => simp [hg] at h
  | some g =>
    cases hp : g[i%64]? with
    | none => simp [hg,hp] at h
    | some p =>
      obtain ⟨d,b,ps⟩ := p
      simp only [hg,hp,beq_iff_eq] at h
      have hv := twenty_logged_negative_bound (List.mem_of_getElem? hg) (List.mem_of_getElem? hp)
      change 6≤diffUnif 20 d at hv
      change d=twentyRefExponent i at h
      exact (ne_of_gt ((by decide : 4<6).trans_le hv)) ∘ (fun h' => (congrArg (diffUnif 20) h).trans h')

end MathFleet.W23.A401119
