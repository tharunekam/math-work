import Common
import PCheck
namespace W40BoardCodec
open W40Coloring W40Rules W40Reflection W40PairCheck W40PairData W40GuardedRows W40PackedBoard

def fallback : List W40PackedBoard.Lit := [(0,false),(0,true)]

theorem fallback_ok (v : Nat → Bool) : modelsClause v fallback := by
  cases h : v 0
  · exact ⟨(0,false),by simp [fallback],h⟩
  · exact ⟨(0,true),by simp [fallback],h⟩

def project (ls : List W40PairCheck.Lit) : List W40PackedBoard.Lit :=
  if ls.all (fun x => ordered x.1) then ls.map (fun x => (index x.1,x.2)) else fallback

theorem project_ok {h : Coloring} {ls : List W40PairCheck.Lit}
    (hc : ∃ l ∈ ls, atomValue h l.1 = l.2) : modelsClause (fun n => atomValue h (decode n)) (project ls) := by
  unfold project
  split
  next ok =>
    obtain ⟨l,hl,hv⟩ := hc
    refine ⟨(index l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,?_⟩
    change atomValue h (decode (index l.1))=l.2
    rw [inverse (List.all_eq_true.mp ok l hl)]
    exact hv
  next => exact fallback_ok _

def rule (i : Nat) := match row i with | some ls => project ls | none => fallback
theorem rule_ok {h : Coloring} (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h fixedUnits)
    (i : Nat) : modelsClause (fun n => atomValue h (decode n)) (rule i) := by
  unfold rule row
  cases hr : fromRecord (W40Ordinal.ruleAt true true i) with
  | none => exact fallback_ok _
  | some r =>
    by_cases hv : r.Valid fixedUnits
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_pos hv]
      apply project_ok
      obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp (W40Rules.clause_sound hp hn hu hv)
      exact ⟨l,hl,eq_of_beq hv⟩
    · change modelsClause _ (match (if r.Valid fixedUnits then some r.clause else none) with | some ls => project ls | none => fallback)
      rw [if_neg hv]
      exact fallback_ok _

def tree : W40ExactCodec.Tree → W40PackedBoard.Tree
  | .leaf => .leaf
  | .fork z a b =>
    if z%2=0 then .split (z/2-1) (tree a) (tree b) else .split (z/2-1) (tree b) (tree a)

def clauses (p q : Cube) (ids : List Nat) :=
  (given p q).map (fun l => project [l]) ++ ids.map rule

def full (i rounds : Nat) := match W40ExactCodec.plan i with
  | none => false
  | some t =>
    let a := W40ExactCodec.key i
    check (tree t) (clauses (cube (left a)) (cube (right a)) (W40ExactCodec.core i)) 1040 rounds

theorem target {i rounds : Nat} (ok : full i rounds = true) {h : Coloring}
    (hp : Holds h (cube (left (W40ExactCodec.key i)))) (hq : Holds (mirror h) (cube (right (W40ExactCodec.key i)))) :
    Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro hn
  unfold full at ok
  cases e : W40ExactCodec.plan i with
  | none => simp [e] at ok
  | some t =>
    simp only [e] at ok
    apply check_sound _ _ _ _ ok (fun n => atomValue h (decode n))
    intro c hc
    rcases List.mem_append.mp hc with seed | r
    · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp seed
      apply project_ok
      refine ⟨l,by simp,?_⟩
      rcases List.mem_append.mp hl with a | b
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
        exact hp x hx
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
        exact hq x hx
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp r
      exact rule_ok pk hn (fixedUnits_hold c1 c2 c3 c4) j
end W40BoardCodec
#print axioms W40BoardCodec.target
