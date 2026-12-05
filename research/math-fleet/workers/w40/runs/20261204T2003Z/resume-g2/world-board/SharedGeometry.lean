import Shared
import RankedRows
namespace W40SharedGeometry
open W40Coloring W40Rules W40Reflection W40PairCheck W40PairData W40GuardedRows W40PackedBoard W40SharedWorlds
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


def region (p q : Cube) (t : Tree) : Region :=
  ⟨t,((given p q).filter (fun l => ordered l.1)).map (fun l => (index l.1,l.2))⟩

theorem compatible {h : Coloring} {p q : Cube} (t : Tree) (hp : Holds h p) (hq : Holds (mirror h) q) :
    holds (fun n => atomValue h (decode n)) (region p q t) := by
  intro l hl
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hl
  obtain ⟨belongs,ord⟩ := List.mem_filter.mp hk
  change atomValue h (decode (index k.1)) = k.2
  rw [inverse ord]
  rcases List.mem_append.mp belongs with a | b
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp a
    exact hp x hx
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp b
    exact hq x hx

theorem target {p q : Cube} {t : Tree} (regions : List Region) (ids : List Nat) (vars rounds : Nat)
    (in_group : region p q t ∈ regions) (ok : W40SharedWorlds.check regions (ids.map rule) vars rounds = true)
    {h : Coloring} (hp : Holds h p) (hq : Holds (mirror h) q) : Target h := by
  intro pk c1 c2 c3 c4
  apply Classical.byContradiction
  intro hn
  apply W40SharedWorlds.impossible regions (ids.map rule) vars rounds ok _ _ in_group (compatible t hp hq)
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact rule_ok pk hn (fixedUnits_hold c1 c2 c3 c4) i
end W40SharedGeometry
#print axioms W40SharedGeometry.target
