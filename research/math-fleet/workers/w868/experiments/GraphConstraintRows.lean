prelude
import Std.Sat.CNF.Basic
import Init.Data.List.Lemmas
import Init.Classical
import Init.RCases
import Init.TacticsExtra

namespace W868.GraphConstraintRows

open Std.Sat

universe u
variable {V : Type u}
abbrev Edge (V : Type u) := V × V

def colorRow (edges : List (Edge V)) (var : Edge V → Nat)
    (fixed : Edge V → Option Bool) (f : V → Fin 4) : CNF.Clause Nat :=
  ((edges.filter fun e => decide (f e.1 = f e.2) && (fixed e != some false)).map
    fun e => (var e, true))

/-- Every supplied candidate coloring contributes a satisfied positive clause
on a non-four-colorable graph, also after all fixed-false edges are removed.
The list may store either orientation of an edge. -/
theorem color_row_holds (R : V → V → Bool) (symm : ∀ x y, R x y = R y x)
    (hard : ¬ ∃ f : V → Fin 4, ∀ x y, R x y = true → f x ≠ f y)
    (edges : List (Edge V)) (listed : ∀ x y, R x y = true → (x,y) ∈ edges ∨ (y,x) ∈ edges)
    (var : Edge V → Nat) (fixed : Edge V → Option Bool)
    (fixed_ok : ∀ e b, fixed e = some b → R e.1 e.2 = b)
    (a : Nat → Bool) (agrees : ∀ e ∈ edges, a (var e) = R e.1 e.2)
    (f : V → Fin 4) : (colorRow edges var fixed f).eval a = true := by
  classical
  have witness : ∃ x y, R x y = true ∧ f x = f y := by
    apply Classical.byContradiction
    intro none
    exact hard ⟨f, fun x y edge same => none ⟨x,y,edge,same⟩⟩
  obtain ⟨x,y,adj,same⟩ := witness
  have accept (e : Edge V) (he : e ∈ edges) (ha : R e.1 e.2 = true) (hs : f e.1 = f e.2) :
      (colorRow edges var fixed f).eval a = true := by
    have notFalse : fixed e ≠ some false := by
      intro h
      exact Bool.noConfusion ((fixed_ok e false h).symm.trans ha)
    apply List.any_eq_true.mpr
    refine ⟨(var e,true), List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,?_⟩,rfl⟩,?_⟩
    · simp [hs,notFalse]
    · simpa using (agrees e he).trans ha
  rcases listed x y adj with he | he
  · exact accept (x,y) he adj same
  · exact accept (y,x) he ((symm y x).trans adj) same.symm

def cliqueEdges (p q r s : V) : List (Edge V) :=
  [(p,q),(p,r),(p,s),(q,r),(q,s),(r,s)]

def cliqueRow (p q r s : V) (var : Edge V → Nat) (fixed : Edge V → Option Bool) :
    CNF.Clause Nat :=
  (((cliqueEdges p q r s).filter fun e => (fixed e).isNone).map fun e => (var e,false))

/-- A four-clique clause retained by the encoder is true. Its fixed-true
literals are omitted, and a fixed-false edge makes the entire clause redundant. -/
theorem clique_row_holds (R : V → V → Bool)
    (free : ∀ p q r s, R p q = true → R p r = true → R p s = true →
      R q r = true → R q s = true → R r s = true → False)
    (p q r s : V) (var : Edge V → Nat) (fixed : Edge V → Option Bool)
    (fixed_ok : ∀ e b, fixed e = some b → R e.1 e.2 = b)
    (retained : ∀ e ∈ cliqueEdges p q r s, fixed e ≠ some false)
    (a : Nat → Bool) (agrees : ∀ e ∈ cliqueEdges p q r s, a (var e) = R e.1 e.2) :
    (cliqueRow p q r s var fixed).eval a = true := by
  classical
  have witness : ∃ e ∈ cliqueEdges p q r s, R e.1 e.2 = false := by
    apply Classical.byContradiction
    intro lack
    have yes (e : Edge V) (he : e ∈ cliqueEdges p q r s) : R e.1 e.2 = true := by
      cases h : R e.1 e.2 with
      | false => exact (lack ⟨e,he,h⟩).elim
      | true => rfl
    exact free p q r s (yes (p,q) (by simp [cliqueEdges])) (yes (p,r) (by simp [cliqueEdges]))
      (yes (p,s) (by simp [cliqueEdges])) (yes (q,r) (by simp [cliqueEdges]))
      (yes (q,s) (by simp [cliqueEdges])) (yes (r,s) (by simp [cliqueEdges]))
  obtain ⟨e,he,nonedge⟩ := witness
  have unknown : fixed e = none := by
    cases h : fixed e with
    | none => rfl
    | some b =>
      cases b with
      | false => exact (retained e he h).elim
      | true => exact Bool.noConfusion ((fixed_ok e true h).symm.trans nonedge)
  apply List.any_eq_true.mpr
  refine ⟨(var e,false), List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨he,by simp [unknown]⟩,rfl⟩,?_⟩
  simpa using (agrees e he).trans nonedge

end W868.GraphConstraintRows

#print axioms W868.GraphConstraintRows.color_row_holds
#print axioms W868.GraphConstraintRows.clique_row_holds
