prelude
import BranchPathTail
import PrimePathBarrier
import PrimePathWordClassification
import Init.Data.List.Scan.Basic

/-! Recover all forward multiplier and vertex lists from the parameter
classification for a single prime path. -/
namespace PrimePathVertexBridge
open BranchPathGain BranchMultiplierInterval BranchPathTail PrimePathBarrier

private theorem admissible (ss : List Step) : PrimePathEndpointWords.admissible (ss.map factor) := by
  intro m hm
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hm
  exact two_le_factor s

private theorem prime_terminal (ss : List Step) {p : Nat}
    (hall : AllVertices (fun v => ∀ d, 1 < d → d < v → ¬d ∣ v) p ss) :
    PrimePathWordEuler.terminalIsPrime (PrimePathEndpointWords.terminal p (ss.map factor)) := by
  induction ss generalizing p with
  | nil => exact hall
  | cons s ss ih => exact ih hall.2

private theorem products (ss : List Step) (p : Nat) :
    eulerNumerator p ss = PrimePathWordEuler.numerator p (ss.map factor) ∧
    eulerDenominator p ss = PrimePathWordEuler.denominator p (ss.map factor) := by
  induction ss generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨hn,hd⟩ := ih (next s p)
    exact ⟨congrArg ((p+1) * ·) hn, congrArg (p * ·) hd⟩

/-- For an admissible path the Euler identity is equivalent to one of four
exact choices of the scale, exponent and forward multiplier word. -/
theorem all_multiplier_words_iff {L q : Nat} (ss : List Step)
    (hall : AllVertices (fun v => ∀ d, 1 < d → d < v → ¬d ∣ v) (2 * 2^L - 1) ss)
    (parameters : (let X := 2^L
      eulerNumerator (2*X-1) ss * (X^q+1) =
        eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) →
      (L=1 ∧ (q=3 ∨ q=5 ∨ q=7)) ∨ (L=2 ∧ q=3)) :
    (let X := 2^L
     eulerNumerator (2*X-1) ss * (X^q+1) =
       eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) ↔
      (L=1 ∧ ((q=3 ∧ ss.map factor=[]) ∨
              (q=5 ∧ ss.map factor=[4]) ∨ (q=7 ∧ ss.map factor=[4,4]))) ∨
      (L=2 ∧ q=3 ∧ ss.map factor=[2]) := by
  obtain ⟨num,den⟩ := products ss (2*2^L-1)
  dsimp only
  rw [num,den]
  apply PrimePathWordClassification.classify (admissible ss) (prime_terminal ss hall)
  intro identity
  apply parameters
  simpa only [num,den] using identity

/-- The four forward vertex lists, including the start and the final vertex. -/
theorem all_vertex_lists {L q : Nat} (ss : List Step)
    (hall : AllVertices (fun v => ∀ d, 1 < d → d < v → ¬d ∣ v) (2 * 2^L - 1) ss)
    (parameters : (let X := 2^L
      eulerNumerator (2*X-1) ss * (X^q+1) =
        eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) →
      (L=1 ∧ (q=3 ∨ q=5 ∨ q=7)) ∨ (L=2 ∧ q=3))
    (identity : let X := 2^L
        eulerNumerator (2*X-1) ss * (X^q+1) =
          eulerDenominator (2*X-1) ss * ((X+1)*X^(q-1))) :
    let vs := (ss.map factor).scanl (fun v m => m*v-1) (2*2^L-1)
    (L=1 ∧ ((q=3 ∧ vs=[3]) ∨ (q=5 ∧ vs=[3,11]) ∨ (q=7 ∧ vs=[3,11,43]))) ∨
      (L=2 ∧ q=3 ∧ vs=[7,13]) := by
  rcases (all_multiplier_words_iff ss hall parameters).mp identity with
    ⟨rfl,(⟨rfl,w⟩ | ⟨rfl,w⟩ | ⟨rfl,w⟩)⟩ | ⟨rfl,rfl,w⟩ <;> rw [w] <;> decide

end PrimePathVertexBridge
