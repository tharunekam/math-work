import ChunkFrequency

namespace Erdos132.CensusHistogram

open Erdos132.ExtensionCensus (occurrences rareCount)
open Erdos132.ChunkFrequency (fast fast_correct)

def fastOctal (w : Nat) : Nat :=
  ((List.range 8).filter fun c =>
    let k := fast c 26 w
    decide (0 < k ∧ k ≤ 13)).length

/-- Keep the list and both predicates explicit. Reducing the equality of the
two lengths by generic congruence can normalize every symbolic 78-edge word. -/
theorem fast_eq (w : Nat) : fastOctal w=rareCount 13 8 w := by
  let good (n : Nat) : Bool := decide (0 < n ∧ n ≤ 13)
  let p (c : Nat) : Bool := good (fast c 26 w)
  let q (c : Nat) : Bool := good (occurrences c (13*(13-1)/2) w)
  have predicate (c : Nat) (hc : c ∈ List.range 8) : p c = q c := by
    have lim : c < 8 := by have := List.mem_range.mp hc; omega
    have edges : 3*26 = 13*(13-1)/2 := by decide
    exact congrArg good ((fast_correct ⟨c,lim⟩ 26 w).trans
      (congrArg (fun n : Nat => occurrences c n w) edges))
  have filtered : (List.range 8).filter p = (List.range 8).filter q :=
    List.filter_congr (p := p) (q := q) (l := List.range 8) predicate
  unfold fastOctal rareCount
  exact congrArg (fun l : List Nat => l.length) filtered


theorem map_fast (words : List Nat) :
    words.map (rareCount 13 8) = words.map fastOctal :=
  congrArg (fun f : Nat → Nat => words.map f) (funext fast_eq).symm

def hits (r : Nat) (words : List Nat) : Nat := (words.map (rareCount 13 8)).count r

theorem hits_append (r : Nat) (xs ys : List Nat) :
    hits r (xs ++ ys) = hits r xs + hits r ys := by
  simp [hits,List.count_append]

theorem hits_nil (r : Nat) : hits r [] = 0 := rfl

end Erdos132.CensusHistogram
#print axioms Erdos132.CensusHistogram.fast_eq
#print axioms Erdos132.CensusHistogram.hits_append
