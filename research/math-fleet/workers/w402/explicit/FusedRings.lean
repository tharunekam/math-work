import ExplicitGraphCore
import VertexLists

namespace Erdos64BoundedCycles

/-- Check the next endpoint, its edge and its freshness in a single pass. -/
def freshTrail (limit : ℕ) (adj : ℕ → ℕ → Bool) (last : ℕ) :
    ℕ → ℕ → List ℕ → Bool
  | _, previous, [] => previous == last
  | seen, previous, x :: xs =>
    decide (x < limit) && decide (seen.testBit x = false) && adj previous x &&
      freshTrail limit adj last (seen ||| 2^x) x xs

theorem freshTrail_eq (limit : ℕ) (adj : ℕ → ℕ → Bool) (last seen first : ℕ) (xs : List ℕ) :
    freshTrail limit adj last seen first xs =
      (W402.VertexLists.boundedFresh limit seen xs && followsWith adj last first xs) := by
  induction xs generalizing seen first with
  | nil => simp only [freshTrail,W402.VertexLists.boundedFresh,followsWith,Bool.true_and]
  | cons x xs ih =>
    simp only [freshTrail,W402.VertexLists.boundedFresh,followsWith,ih]
    ac_rfl

private theorem followsWith_spec (adj : ℕ → ℕ → Bool) (last first : ℕ) (xs : List ℕ) :
    followsWith adj last first xs = true ↔
      (first::xs).IsChain (fun a b => adj a b = true) ∧ (first::xs).getLast? = some last := by
  induction xs generalizing first with
  | nil => simp [followsWith]
  | cons x xs ih =>
    have tailLast : (first::x::xs).getLast? = (x::xs).getLast? := by rfl
    rw [followsWith,Bool.and_eq_true,ih,List.isChain_cons_cons,tailLast]
    exact and_assoc.symm

def trailRing (limit : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs =>
    decide ((x::xs).length = 4 ∨ (x::xs).length = 8 ∨ (x::xs).length = 16) &&
      decide (x = i) && decide (x < limit) && adj j i &&
      freshTrail limit adj j (2^x) x xs

theorem trailRing_sound (limit : ℕ) (adj : ℕ → ℕ → Bool) (i j : ℕ) (xs : List ℕ)
    (checked : trailRing limit adj i j xs = true) : closedWith limit adj i j xs = true := by
  cases xs with
  | nil => simp only [trailRing,Bool.false_eq_true] at checked
  | cons x xs =>
    simp only [trailRing,Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨length,first⟩,inside⟩,close⟩,visited⟩ := checked
    rw [freshTrail_eq,Bool.and_eq_true] at visited
    have full : W402.VertexLists.boundedFresh limit 0 (x::xs) = true := by
      simpa [W402.VertexLists.boundedFresh,inside] using visited.1
    have shape := (W402.VertexLists.boundedFresh_spec limit 0 (x::xs)).mp full
    obtain ⟨chain,last⟩ := (followsWith_spec adj j x xs).mp visited.2
    simp only [closedWith,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    exact ⟨⟨⟨⟨⟨⟨length,shape.1⟩,shape.2.1⟩,chain⟩,congrArg some first⟩,last⟩,close⟩

end Erdos64BoundedCycles

#print axioms Erdos64BoundedCycles.freshTrail_eq
#print axioms Erdos64BoundedCycles.trailRing_sound
