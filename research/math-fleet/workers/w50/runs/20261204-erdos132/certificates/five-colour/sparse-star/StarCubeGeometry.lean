import StarCube
import CoverageCore
import SparseCircleRestriction

namespace Erdos132.StarCubeGeometry
open Erdos132.StarDecision Erdos132.StarQuota Erdos132.StarCube
open Erdos132.PatternRestriction Erdos132.Coverage

private theorem symmetric (root : Nat) (r : Row) (i j : Fin 9) :
    fullEdge root r i j = fullEdge root r j i := by
  by_cases a : i.val<8 <;> by_cases b : j.val<8 <;>
    simp [fullEdge,a,b,oldEdge,smallEdge,min_comm,max_comm]

private theorem full_label (root : Nat) (r : Row) (i j : Fin 9) :
    label (fullEdge root r) i j = fullEdge root r i j := by
  rcases le_total i j with h|h
  · simp only [label,min_eq_left h,max_eq_right h]
  · simpa only [label,min_eq_right h,max_eq_left h] using symmetric root r j i

private theorem small_label {n : Nat} (code : Nat) (i j : Fin n) :
    label (packed n code) i j = smallEdge n code i j := by
  apply Fin.ext
  rcases le_total i j with h|h
  · have a : i.val ≤ j.val := h
    simp [label,min_eq_left h,max_eq_right h,packed,edgePos,smallEdge,pos,min_eq_left a,max_eq_right a]
  · have a : j.val ≤ i.val := h
    simp [label,min_eq_right h,max_eq_left h,packed,edgePos,smallEdge,pos,min_eq_right a,max_eq_left a]

abbrev Sources := ∀ t : Fin 20, ¬ Realizable (packed (seedN t) (seedWord t))

private theorem same_edge {root : Nat} {cells : List Cell} {r : Row} (agree : Matches cells r)
    {a b x y : Fin 9} (h : Same (partialEdge root cells a b) (partialEdge root cells x y)) :
    fullEdge root r a b = fullEdge root r x y := by
  cases eq : partialEdge root cells a b with
  | none => simp [Same,eq] at h
  | some c =>
    have right := h.2.symm.trans eq
    exact (fixed_sound agree eq).trans (fixed_sound agree right).symm

theorem excludes (sources : Sources) (root : Nat) (cells : List Cell) (r : Row)
    (evidence : Evidence) (valid : Valid root cells evidence) (agree : Matches cells r) :
    ¬ Realizable (fullEdge root r) := by
  cases evidence with
  | circle w =>
    rcases valid with ⟨inj,a3,a4,b3,b4⟩
    apply SparseCircleRestriction.no_column (fullEdge root r)
      ⟨fun i : Fin 5 => StarCube.site w i,fun {_ _} h => inj _ _ h⟩
    all_goals simp only [full_label]
    · exact same_edge agree a3
    · exact same_edge agree a4
    · exact same_edge agree b3
    · exact same_edge agree b4
  | obstruction t v p =>
    rcases valid with ⟨sites,colours,edges⟩
    apply forbidden_subpattern ?_ (sources t)
    refine ⟨⟨StarCube.site v,fun {_ _} h => sites _ _ h⟩,
      ⟨StarCube.col p,fun {_ _} h => colours _ _ h⟩,?_⟩
    intro i j ne
    change label (fullEdge root r) (StarCube.site v i) (StarCube.site v j) =
      StarCube.col p (label (packed (seedN t) (seedWord t)) i j)
    rw [full_label,small_label]
    exact fixed_sound agree (edges i j ne)

/-- Combine the full numerical row cover and all induced geometric obstructions. -/
theorem all_reject (sources : Sources) (root : Nat) (base : Mass) (bank : Array (List Cell))
    (tree : Tree) (hsearch : check bank (possible base) [] tree = true)
    (cert : Fin bank.size → Evidence)
    (valid : ∀ j : Fin bank.size, Valid root bank[j.val] (cert j))
    (r : Row) (candidate : Candidate base r) : ¬ Realizable (fullEdge root r) := by
  obtain ⟨id,c,member,fits⟩ := Erdos132.StarQuota.covered candidate bank tree hsearch
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp member
  let j : Fin bank.size := ⟨id,lt⟩
  exact excludes sources root bank[id] r (cert j) (valid j) (eq.symm ▸ fits)

end Erdos132.StarCubeGeometry
#print axioms Erdos132.StarCubeGeometry.excludes
#print axioms Erdos132.StarCubeGeometry.all_reject
