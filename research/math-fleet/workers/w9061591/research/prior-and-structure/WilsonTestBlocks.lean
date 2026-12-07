import WilsonActualMovingLimits
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact

namespace W9061591.WilsonTestBlocks
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open Set MeasureTheory
open scoped Topology

abbrev Ball (r : ℕ) := ↥(Metric.closedBall (0 : Points 2) (r : ℝ))
abbrev Test := WilsonFamily.SeparatedTest 2

def Supported (r : ℕ) (t : Test) : Prop := ∀ x, t x ≠ 0 → ‖x‖ ≤ (r:ℝ)

noncomputable def restrictTest (r : ℕ) (t : Test) : C(Ball r,ℂ) :=
  ⟨fun x => t x.val,(map_continuous t).comp continuous_subtype_val⟩

abbrev Block (r : ℕ) := ↥(Set.range (fun t : {q : Test // Supported r q} => restrictTest r t.val))

noncomputable def representative {r : ℕ} (f : Block r) : {q : Test // Supported r q} := f.property.choose

theorem agree {r : ℕ} (f : Block r) (x : Ball r) : (representative f).val x = f.val x :=
  congrArg (fun u : C(Ball r,ℂ) => u x) f.property.choose_spec

noncomputable def pack (r : ℕ) (t : Test) (h : Supported r t) : Block r := ⟨restrictTest r t,⟨⟨t,h⟩,rfl⟩⟩

theorem pack_repr (r : ℕ) (t : Test) (h : Supported r t) : (representative (pack r t h)).val = t := by
  ext x
  by_cases hx : ‖x‖ ≤ (r:ℝ)
  · exact agree (pack r t h) ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx⟩
  · have left : (representative (pack r t h)).val x = 0 := by
      by_contra ne
      exact hx ((representative _).property x ne)
    have right : t x = 0 := by by_contra ne; exact hx (h x ne)
    rw [left,right]

theorem difference_bound {r : ℕ} (f h : Block r) (x : Points 2) :
    ‖(representative f).val x-(representative h).val x‖ ≤ dist f h := by
  by_cases hx : ‖x‖ ≤ (r:ℝ)
  · let a : Ball r := ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx⟩
    have d := ContinuousMap.dist_apply_le_dist (f := f.val) (g := h.val) a
    rw [← agree f a,← agree h a,dist_eq_norm] at d
    exact d
  · have away (q : Block r) : (representative q).val x = 0 := by
      by_contra ne
      exact hx ((representative q).property x ne)
    rw [away f,away h,sub_zero,norm_zero]
    exact dist_nonneg

theorem difference_support {r : ℕ} (f h : Block r) :
    Supported r ((representative f).val-(representative h).val) := by
  intro x ne
  by_contra hx
  have away (q : Block r) : (representative q).val x = 0 := by
    by_contra he
    exact hx ((representative q).property x he)
  apply ne
  change (representative f).val x-(representative h).val x=0
  rw [away f,away h,sub_zero]

theorem dense_set (r : ℕ) : ∃ d : Set (Block r), d.Countable ∧ Dense d :=
  TopologicalSpace.exists_countable_dense _

end W9061591.WilsonTestBlocks
