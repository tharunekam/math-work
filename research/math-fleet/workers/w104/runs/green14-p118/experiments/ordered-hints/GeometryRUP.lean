import RUPArchive
import SplitPins

namespace Green14Unit

open Green14Packed.Sweep Green14Packed.Sweep.Iteration

structure Row where
  redWitness : Bool
  start : Nat
  distance : Nat

def Row.clause (r : Row) : Clause :=
  let a := r.start
  let d := r.distance
  if r.redWitness then
    if 0 < d ∧ a+14*d < 218 then (List.range 15).map (fun i => ⟨a+i*d,true⟩) else tautology
  else
    if 0 < d ∧ a+2*d < 218 then [⟨a,false⟩,⟨a+d,false⟩,⟨a+2*d,false⟩] else tautology

theorem row_true {board : Nat → Bool} (nr : NoRedTriples board) (nb : NoBlueRuns board)
    (r : Row) : TrueClause board r.clause := by
  rcases r with ⟨t,a,d⟩
  cases t with
  | true =>
    by_cases valid : 0 < d ∧ a + 14*d < 218
    · obtain ⟨i,hit⟩ := nb a d valid.1 valid.2
      refine ⟨⟨a+i.val*d,true⟩,?_,hit⟩
      simp only [Row.clause, if_true, if_pos valid, List.mem_map]
      exact ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
    · simpa [Row.clause,valid] using tautology_true board
  | false =>
    by_cases valid : 0 < d ∧ a+2*d < 218
    · rw [Row.clause]
      simp only [Bool.false_eq_true,if_false,if_pos valid]
      cases ha : board a with
      | false => exact ⟨⟨a,false⟩,by simp,ha⟩
      | true =>
        cases hb : board (a+d) with
        | false => exact ⟨⟨a+d,false⟩,by simp,hb⟩
        | true =>
          cases hc : board (a+2*d) with
          | false => exact ⟨⟨a+2*d,false⟩,by simp,hc⟩
          | true => exact False.elim (nr a d valid.1 valid.2 ⟨ha,hb,hc⟩)
    · simpa [Row.clause,valid] using tautology_true board

def pinLits (ps : List (Fin 218 × Bool)) : List Literal :=
  ps.map (fun z => ⟨z.1.val,z.2⟩)

def rowPool (ps : List (Fin 218 × Bool)) (rs : List Row) : Array Clause :=
  (rs.map (fun r => live (pinLits ps) r.clause)).toArray

theorem archive_solves (ps : List (Fin 218 × Bool)) (rs : List Row) (es : List Entry)
    (pass : archive (rowPool ps rs) es = true) : SolvedPins ps := by
  intro board nr nb good
  apply archive_reject (b := board) _ es pass
  intro cl member
  have mem : cl ∈ rs.map (fun r => live (pinLits ps) r.clause) := by simpa [rowPool] using member
  obtain ⟨r,_,eq⟩ := List.mem_map.mp mem
  subst cl
  apply live_true _ (row_true nr nb r)
  intro l h
  obtain ⟨pin,member,eq⟩ := List.mem_map.mp h
  subst l
  exact good pin member

#print axioms archive_solves
end Green14Unit
