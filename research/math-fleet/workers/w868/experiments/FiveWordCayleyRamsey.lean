import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.List.OfFn
import W868Draft.FiveWordGraphRamsey

namespace W868.FiveWordRamsey

/-- The direct sum of countably many copies of the ternary cyclic group. -/
abbrev Vertex := ℕ →₀ Fin 3

def initial (n : ℕ) (x : Vertex) : List (Fin 3) := List.ofFn (fun i : Fin n => x i)

/-- The finite-coordinate criterion for a positively oriented generator. Outside
the indicated initial segment the coordinates agree; within it, their nonzero
differences from left to right are exactly +1,+1,-1,+1,+1. -/
def PositiveVector (x y : Vertex) : Prop :=
  ∃ n : ℕ, (∀ i, n ≤ i → x i = y i) ∧
    differences (initial n x) (initial n y) = [1,1,2,1,1]

noncomputable def pad (w : Word) : Vertex :=
  Finsupp.onFinset (Finset.range (FreeMonoid.toList w).length)
    (fun i => if h : i < (FreeMonoid.toList w).length then (FreeMonoid.toList w)[i] else 0)
    (by
      intro i nonzero
      by_cases h : i < (FreeMonoid.toList w).length
      · exact Finset.mem_range.mpr h
      · exact (nonzero (by simp [h])).elim)

private theorem initial_pad (w : Word) :
    initial (FreeMonoid.toList w).length (pad w) = FreeMonoid.toList w := by
  simp [initial,pad]

private theorem pad_beyond (w : Word) {i : ℕ} (hi : (FreeMonoid.toList w).length ≤ i) :
    pad w i = 0 := by
  simp [pad,Nat.not_lt.mpr hi]

theorem positive_pad {x y : Word} (xy : Positive x y) : PositiveVector (pad x) (pad y) := by
  obtain ⟨len,diff⟩ := xy
  refine ⟨(FreeMonoid.toList x).length,?_,?_⟩
  · intro i hi
    rw [pad_beyond x hi,pad_beyond y (len ▸ hi)]
  · rw [initial_pad,show initial (FreeMonoid.toList x).length (pad y) = FreeMonoid.toList y by
          rw [len,initial_pad]]
    exact diff

theorem positiveVector_irrefl (x : Vertex) : ¬ PositiveVector x x := by
  rintro ⟨n,_,h⟩
  have same (l : List (Fin 3)) : differences l l = [] := by
    induction l with
    | nil => rfl
    | cons a l ih => simp [differences,ih]
  rw [same] at h
  contradiction

/-- Every finite edge palette forces a triangle in the (++−++) Cayley graph
on the countable ternary direct sum. The three orientations used are positive. -/
theorem finite_cayley_ramsey {K : Type} [Finite K] (paint : Vertex → Vertex → K) :
    ∃ x y z : Vertex, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      PositiveVector x y ∧ PositiveVector y z ∧ PositiveVector x z ∧
      paint x y = paint y z ∧ paint y z = paint x z := by
  obtain ⟨x,y,z,hxy,hyz,hxz,cxy,cyz⟩ :=
    finite_word_graph_ramsey (fun u v => paint (pad u) (pad v))
  have distinct {u v : Vertex} (h : PositiveVector u v) : u ≠ v := by
    rintro rfl
    exact positiveVector_irrefl u h
  exact ⟨pad x,pad y,pad z,distinct (positive_pad hxy),distinct (positive_pad hyz),
    distinct (positive_pad hxz),positive_pad hxy,positive_pad hyz,positive_pad hxz,cxy,cyz⟩

end W868.FiveWordRamsey

#print axioms W868.FiveWordRamsey.finite_cayley_ramsey
