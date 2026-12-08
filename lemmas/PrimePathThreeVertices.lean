prelude
import PrimePathClassification
import PrimePathVertexBridge

/-! Classification of all forward multiplier and vertex lists for prime paths
that satisfy the formal Euler identity. -/
namespace PrimePathThreeVertices

open BranchPathGain BranchMultiplierInterval BranchPathTail PrimePathBarrier PrimePathCyclotomic

private theorem parameters {L q : Nat} (ss : List Step) (hL : 1 ≤ L)
    (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor (2 * 2^L - 1) ss) :
    (let X := 2^L
     eulerNumerator (2*X-1) ss * (X^q+1) =
       eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) →
      (L=1 ∧ (q=3 ∨ q=5 ∨ q=7)) ∨ (L=2 ∧ q=3) :=
  fun identity => (PrimePathClassification.classified hL hq odd).mp ⟨ss,hall,identity⟩

/-- For an admissible path the Euler identity is equivalent to one of four
exact choices of the scale, exponent and forward multiplier word. -/
theorem all_multiplier_words_iff {L q : Nat} (ss : List Step) (hL : 1 ≤ L)
    (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor (2 * 2^L - 1) ss) :
    (let X := 2^L
     eulerNumerator (2*X-1) ss * (X^q+1) =
       eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) ↔
      (L=1 ∧ ((q=3 ∧ ss.map factor=[]) ∨
              (q=5 ∧ ss.map factor=[4]) ∨ (q=7 ∧ ss.map factor=[4,4]))) ∨
      (L=2 ∧ q=3 ∧ ss.map factor=[2]) :=
  PrimePathVertexBridge.all_multiplier_words_iff ss hall (parameters ss hL hq odd hall)

/-- The four forward vertex lists, including the start and the final vertex. -/
theorem all_vertex_lists {L q : Nat} (ss : List Step) (hL : 1 ≤ L)
    (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor (2 * 2^L - 1) ss)
    (identity : let X := 2^L
        eulerNumerator (2*X-1) ss * (X^q+1) =
          eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) :
    let vs := (ss.map factor).scanl (fun v m => m*v-1) (2*2^L-1)
    (L=1 ∧ ((q=3 ∧ vs=[3]) ∨ (q=5 ∧ vs=[3,11]) ∨ (q=7 ∧ vs=[3,11,43]))) ∨
      (L=2 ∧ q=3 ∧ vs=[7,13]) :=
  PrimePathVertexBridge.all_vertex_lists ss hall (parameters ss hL hq odd hall) identity

/-- At scale two, the specified exponent forces an exact multiplier word. -/
theorem three_vertices_iff {q : Nat} (ss : List Step) (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor 3 ss) :
    eulerNumerator 3 ss * (2^q+1) = eulerDenominator 3 ss * (3*2^(q-1)) ↔
      (q=3 ∧ ss.map factor=[]) ∨ (q=5 ∧ ss.map factor=[4]) ∨ (q=7 ∧ ss.map factor=[4,4]) := by
  have all := all_multiplier_words_iff (L:=1) ss (by decide) hq odd hall
  constructor
  · intro identity
    rcases all.mp identity with ⟨_, cases⟩ | ⟨bad,_⟩
    · exact cases
    · omega
  · intro cases
    exact all.mpr (Or.inl ⟨rfl,cases⟩)

/-- The three scale-two vertex lists, including both endpoints. -/
theorem three_vertex_lists {q : Nat} (ss : List Step) (hq : 3 ≤ q) (odd : q % 2 = 1)
    (hall : AllVertices NoProperDivisor 3 ss)
    (identity : eulerNumerator 3 ss * (2^q+1) = eulerDenominator 3 ss * (3*2^(q-1))) :
    let vs := (ss.map factor).scanl (fun v m => m*v-1) 3
    (q=3 ∧ vs=[3]) ∨ (q=5 ∧ vs=[3,11]) ∨ (q=7 ∧ vs=[3,11,43]) := by
  rcases (three_vertices_iff ss hq odd hall).mp identity with ⟨rfl,w⟩ | ⟨rfl,w⟩ | ⟨rfl,w⟩ <;>
    rw [w] <;> decide

end PrimePathThreeVertices
