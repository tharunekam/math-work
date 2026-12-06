import TubeOriginal
import TubeProfiles
import TubeScheduleCensus

open scoped BigOperators
namespace VegaCycleTubes
open W113Vega13
noncomputable section

/-- Right endpoint of the first closed cell containing t in the increasing
sequence 0, 13/38, 13/28, 13/18, 1. -/
def parameterCut (t : ℝ) : Fin 5 :=
  if t ≤ 0 then 0 else if t ≤ 13/38 then 1 else if t ≤ 13/28 then 2 else if t ≤ 13/18 then 3 else 4

private theorem numerator_past_last (j : Nat) (h : 5 ≤ j) : numerator j = 13 := by
  unfold numerator
  split <;> omega

private theorem denominator_past_last (j : Nat) (h : 5 ≤ j) : denominator j = 1 := by
  unfold denominator
  split <;> omega

private theorem cut_compare (t : ℝ) (ht : t ≤ 1) (j : Nat) :
    t ≤ slotValue j ↔ (parameterCut t).val ≤ j := by
  by_cases high : 5 ≤ j
  · constructor
    · intro _
      have bound := (parameterCut t).isLt
      omega
    · intro _
      rw [slotValue, numerator_past_last j high, denominator_past_last j high]
      norm_num <;> linarith only [ht]
  · have cases5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases5 with h | h | h | h | h <;> subst j <;>
      unfold parameterCut <;> split_ifs <;>
      norm_num [slotValue, numerator, denominator] at * <;> linarith

private theorem target_at_cut (t : ℝ) (ht : t ≤ 1) (xs : List Span) :
    selectedTarget slotValue t xs =
      selectedTarget (fun j : Nat => j) (parameterCut t).val xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [selectedTarget,cut_compare t ht x.hi,ih]

/-- The five explicit power-basis polynomials with the documented two interior
profile breakpoints, in unordered edge-weight units. -/
def profileCost (m : Nat) (t : ℝ) : ℝ :=
  polarizedTarget (profileTarget m (parameterCut t).val) t t

theorem directionalCost_profile (k : Fin 66) (t : ℝ) (ht : t ≤ 1) :
    directionalCost k t = profileCost (schedule k).1 t := by
  unfold directionalCost profileCost
  rw [target_at_cut t ht, schedule_profile_table k (parameterCut t)]

/-- A theorem on every original induced pentagon, quantified by its mask, and
on every normalized weighting in its closed parameter-dependent L1 tube. -/
theorem every_induced_pentagon_tube (m : Nat) (small : m<8192)
    (five : ScheduleCensus.bitCount m=5) (hc : VegaCycleCensus.inducedCycle m=true)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) (w : W113Vega13.Vertex → ℝ)
    (w0 : ∀ v,0 ≤ w v) (wm : (∑ v,w v)=1)
    (hd : (∑ v, |curve m t (FlatVega.flatten v) - w v|) ≤ 4*(1/50-profileCost m t)) :
    W113Vega13.SparseHalf w := by
  obtain ⟨row,hm,eq⟩ := (ScheduleCensus.original_cycle_iff_scheduled m small five).mp hc
  obtain ⟨i,hi,ih⟩ := List.mem_iff_getElem.mp hm
  let k : Fin 66 := ⟨i,by simpa only [support_count] using hi⟩
  have hrow : schedule k = row := ih
  have hmask : (schedule k).1 = m := (congrArg Prod.fst hrow).trans eq
  apply all_original_tubes k t h0 h1 w w0 wm
  simpa only [originalCurve,directionalCost_profile k t h1,hmask] using hd

end
end VegaCycleTubes
#print axioms VegaCycleTubes.directionalCost_profile
#print axioms VegaCycleTubes.every_induced_pentagon_tube
