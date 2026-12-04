import DirectInput
import PCheck
import RuleOrdinal
import ClusterGroups

namespace W40Grouped
open W40Coloring W40Rules W40Bridge W40PackedBoard

private def tautology : List Lit := [(0,false),(0,true)]

/-- The guard keeps the geometry-to-clause implication unconditional in the ordinal.
A failed lookup or invalid record contributes a tautology. -/
def clause (first second : Bool) (i : Nat) : List Lit :=
  match W40Direct.fromRecord (W40Ordinal.ruleAt first second i) with
  | some r => if admissible (W40Cases.unitsFor first second) r then denseClause r else tautology
  | none => tautology

private theorem models_tautology (v : Nat → Bool) : modelsClause v tautology := by
  cases e : v 0 with
  | false => exact ⟨(0,false),by simp [tautology],e⟩
  | true => exact ⟨(0,true),by simp [tautology],e⟩

theorem clause_sound {h : Coloring} {first second : Bool}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h (W40Cases.unitsFor first second))
    (i : Nat) : modelsClause (denseValue h) (clause first second i) := by
  unfold clause
  split
  next r =>
    split
    next ha =>
      obtain ⟨l,hm,hv⟩ := List.any_eq_true.mp (dense_clause_sound hp hn hu ha)
      exact ⟨l,hm,by simpa using hv⟩
    next => exact models_tautology _
  next => exact models_tautology _

def pages (first second : Bool) (group : Nat) (cube : List Lit) : List (List (List Lit)) :=
  ((W40ClusterGroups.pieces group).map (List.map (clause first second))) ++ [cube.map fun l => [l]]

def formula (first second : Bool) (group : Nat) (cube : List Lit) : List (List Lit) :=
  (pages first second group cube).flatten

theorem formula_sound {h : Coloring} {first second : Bool} {group : Nat} {cube : List Lit}
    (hp : Packet h) (hn : ¬ Outcome h) (hu : UnitsHold h (W40Cases.unitsFor first second))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2)
    (c : List Lit) (hc : c ∈ formula first second group cube) : modelsClause (denseValue h) c := by
  obtain ⟨page,hm,hc⟩ := List.mem_flatten.mp hc
  rcases List.mem_append.mp hm with hs | hs
  · obtain ⟨ids, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hc
    exact clause_sound hp hn hu i
  · obtain rfl := List.mem_singleton.mp hs
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hc
    exact ⟨l, List.mem_singleton_self _, path l hl⟩

theorem outcome_of_refuted {h : Coloring} {first second : Bool} {group : Nat} {cube : List Lit}
    (hp : Packet h) (hu : UnitsHold h (W40Cases.unitsFor first second))
    (path : ∀ l ∈ cube, denseValue h l.1 = l.2)
    (refuted : ∀ v, ¬ ∀ c ∈ formula first second group cube, modelsClause v c) : Outcome h := by
  apply Classical.byContradiction
  intro hn
  exact refuted (denseValue h) (formula_sound hp hn hu path)

/-- Glue independently checked windows without reducing a complete database in one kernel call. -/
theorem eq_drop_of_chunk {α : Type} (xs ys : List α) (i k : Nat)
    (heads : (xs.drop i).take k = (ys.drop i).take k)
    (tails : xs.drop (i+k) = ys.drop (i+k)) : xs.drop i = ys.drop i := by
  have h : ((xs.drop i).take k ++ (xs.drop i).drop k) =
      ((ys.drop i).take k ++ (ys.drop i).drop k) := by
    rw [heads, List.drop_drop, List.drop_drop, tails]
  simpa only [List.take_append_drop] using h

end W40Grouped

#print axioms W40Grouped.formula_sound
#print axioms W40Grouped.outcome_of_refuted
