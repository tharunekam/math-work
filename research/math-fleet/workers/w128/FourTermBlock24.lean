import Std.Tactic.BVDecide
import Lean.Elab.Tactic.BVDecide

set_option maxHeartbeats 0
namespace FourTermBlock24

/-- Bit i marks the integer i + 1. For each positive difference, at least one of
the four translated masks must miss every starting bit. -/
def free (x : BitVec 24) : Prop :=
  (x &&& (x >>> 1) &&& (x >>> 2) &&& (x >>> 3)) = 0 ∧
  (x &&& (x >>> 2) &&& (x >>> 4) &&& (x >>> 6)) = 0 ∧
  (x &&& (x >>> 3) &&& (x >>> 6) &&& (x >>> 9)) = 0 ∧
  (x &&& (x >>> 4) &&& (x >>> 8) &&& (x >>> 12)) = 0 ∧
  (x &&& (x >>> 5) &&& (x >>> 10) &&& (x >>> 15)) = 0 ∧
  (x &&& (x >>> 6) &&& (x >>> 12) &&& (x >>> 18)) = 0 ∧
  (x &&& (x >>> 7) &&& (x >>> 14) &&& (x >>> 21)) = 0

/-- Sum of all 24 membership bits. The 5-bit result represents every integer from 0 through 24. -/
def count (x : BitVec 24) : BitVec 5 :=
  (((((if x.getLsbD 0 then 1 else 0) + ((if x.getLsbD 1 then 1 else 0) + (if x.getLsbD 2 then 1 else 0))) + ((if x.getLsbD 3 then 1 else 0) + ((if x.getLsbD 4 then 1 else 0) + (if x.getLsbD 5 then 1 else 0)))) + (((if x.getLsbD 6 then 1 else 0) + ((if x.getLsbD 7 then 1 else 0) + (if x.getLsbD 8 then 1 else 0))) + ((if x.getLsbD 9 then 1 else 0) + ((if x.getLsbD 10 then 1 else 0) + (if x.getLsbD 11 then 1 else 0))))) + ((((if x.getLsbD 12 then 1 else 0) + ((if x.getLsbD 13 then 1 else 0) + (if x.getLsbD 14 then 1 else 0))) + ((if x.getLsbD 15 then 1 else 0) + ((if x.getLsbD 16 then 1 else 0) + (if x.getLsbD 17 then 1 else 0)))) + (((if x.getLsbD 18 then 1 else 0) + ((if x.getLsbD 19 then 1 else 0) + (if x.getLsbD 20 then 1 else 0))) + ((if x.getLsbD 21 then 1 else 0) + ((if x.getLsbD 22 then 1 else 0) + (if x.getLsbD 23 then 1 else 0))))))

theorem upper (x : BitVec 24) (h : free x) : count x ≤ 14 := by
  unfold free at h
  unfold count
  bv_decide (config := { timeout := 240 })

theorem attained : ∃ x, free x ∧ count x = 14 := by
  refine ⟨11961271, ?_⟩
  unfold free count
  decide

#print axioms upper
#print axioms attained

end FourTermBlock24
