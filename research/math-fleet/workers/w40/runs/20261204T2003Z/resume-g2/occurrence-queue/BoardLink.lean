import PCheck
import RankedRows

namespace W40ReflectBoard
open W40Coloring W40Rules W40Reflection W40GuardedRows W40PairCheck
abbrev BLit := W40PackedBoard.Lit
def bidx (p : BLit) := 2*p.1+p.2.toNat
def mask : List BLit → Nat
  | [] => 0
  | l::ls => 2^(bidx l) ||| mask ls

theorem btrue (v : Nat → Bool) (p : BLit) : W40MaskSolver.truth v (bidx p) ↔ v p.1 = p.2 := by
  rcases p with ⟨n,b⟩
  cases b <;> simp [W40MaskSolver.truth,bidx,Nat.mul_comm,Bool.toNat]
  apply congrArg v
  omega

theorem decode_model {v : Nat → Bool} (cs : List BLit) (hm : W40MaskSolver.Models v (mask cs)) :
    W40PackedBoard.modelsClause v cs := by
  obtain ⟨i,hi,ht⟩ := hm
  induction cs with
  | nil => simp [mask] at hi
  | cons x xs ih =>
    simp only [mask,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at hi
    rcases hi with rfl | other
    · exact ⟨x,List.mem_cons_self ..,(btrue v x).mp ht⟩
    · obtain ⟨l,hl,hv⟩ := ih other
      exact ⟨l,List.mem_cons_of_mem _ hl,hv⟩

def unitRow (l : Lit) := if ordered l.1 then 2^(address l) else 3

theorem unit_model {h : Coloring} (l : Lit) (holds : atomValue h l.1 = l.2) :
    W40MaskSolver.Models (fun n => atomValue h (decode n)) (unitRow l) := by
  unfold unitRow
  split
  next order =>
    refine ⟨address l,by simp,?_⟩
    apply (address_truth _ _).mpr
    change atomValue h (decode (index l.1)) = l.2
    rw [inverse order]
    exact holds
  next => exact taut _

def eligible (p q : Cube) (ids : List Nat) := (given p q).map unitRow ++ ids.map rankedRow

theorem modeled {h : Coloring} {p q : Cube} {ids : List Nat} {r : Nat} (pk : Packet h) (hn : ¬ Outcome h)
    (hu : UnitsHold h fixedUnits) (hp : Holds h p) (hq : Holds (mirror h) q) (hr : r ∈ eligible p q ids) :
    W40MaskSolver.Models (fun n => atomValue h (decode n)) r := by
  rcases List.mem_append.mp hr with hg | hg
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hg
    apply unit_model
    rcases List.mem_append.mp hl with x | x
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp x
      exact hp e he
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp x
      exact hq e he
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
    exact ranked_models pk hn hu i

def liftVar (domain : Array Nat) (l : BLit) : BLit := ((domain[l.1]?).getD 0,l.2)

def aligned (domain : Array Nat) (formula : List (List BLit)) (p q : Cube) (ids : List Nat) :=
  formula.all fun c => (eligible p q ids).contains (mask (c.map (liftVar domain)))

theorem target (domain : Array Nat) (formula : List (List BLit)) {p q : Cube} {ids : List Nat}
    (ok : aligned domain formula p q ids = true)
    (refuted : ∀ v : Nat → Bool,(∀ c ∈ formula,W40PackedBoard.modelsClause v c) → False)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro hn
  apply refuted (fun j => atomValue h (decode ((domain[j]?).getD 0)))
  intro c hc
  have cert := List.contains_iff_mem.mp (List.all_eq_true.mp ok c hc)
  have sat := decode_model (c.map (liftVar domain)) (modeled pk hn (fixedUnits_hold c1 c2 c3 c4) hp hq cert)
  obtain ⟨l,hl,hv⟩ := sat
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  exact ⟨k,hk,hv⟩

end W40ReflectBoard
#print axioms W40ReflectBoard.target
