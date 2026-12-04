import Main
import Mathlib.Tactic.IntervalCases

namespace W01MO364725.TwoComponent

theorem admissible_type (x y : Int) : (x,y) ∈ types.toList ↔
    (0 < x ∨ x = 0 ∧ 0 < y) ∧ |x| + |y| ≤ 3 := by
  have hs : types.toList = [(0,1),(0,2),(0,3),(1,-2),(1,-1),(1,0),(1,1),(1,2),
      (2,-1),(2,0),(2,1),(3,0)] := by decide
  rw [hs]
  constructor
  · intro h
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · intro ⟨hpos,hxy⟩
    have hx : 0 ≤ x := by omega
    have hX : x ≤ 3 := by linarith [le_abs_self x,abs_nonneg y]
    have hY : -3 ≤ y := by linarith [neg_le_abs y,abs_nonneg x]
    have hY' : y ≤ 3 := by linarith [le_abs_self y,abs_nonneg x]
    interval_cases x <;> interval_cases y <;> first | decide | norm_num at *

theorem distinct_types : types.toList.Nodup ∧ types.size = 12 := by decide +kernel

theorem excluded_count :
    ((List.range 4096).filter (fun m => candidate m && m != survivor)).length = 332 := by
  have hf : (List.range 4096).filter (fun m => candidate m && m != survivor) =
      (List.range 4096).filter (fun m => expected.testBit m && m != survivor) := by
    apply List.filter_congr
    intro m hm
    have h := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (all_maskChecks m (List.mem_range.mp hm))).1
    rw [h]
  rw [hf]
  set_option maxRecDepth 100000 in decide +kernel

/-- The alternating four physical face vectors always sum to zero. -/
theorem actual_physical_kernel (a b c d e f : Fin 5) :
    ((tetra a b c d e f).map decode).sum = (0,0) := by
  have h : patterns.toList.all (fun t => (t.map decode).sum == (0,0)) = true := by decide +kernel
  have hs := beq_iff_eq.mp (List.all_eq_true.mp h _ (actual_mem a b c d e f))
  have hp := List.perm_insertionSort (· ≤ ·) (tetra a b c d e f)
  exact ((hp.map decode).sum_eq).symm.trans hs

#print axioms admissible_type
#print axioms distinct_types
#print axioms excluded_count
#print axioms actual_physical_kernel
end W01MO364725.TwoComponent
