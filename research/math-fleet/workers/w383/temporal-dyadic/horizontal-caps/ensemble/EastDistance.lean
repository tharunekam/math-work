prelude
import CapTemporal
import CapBalance

namespace Rule30EastDistance
open Rule30BlackWitness (Orbit Law)
open Rule30HorizontalCaps (White)
open Rule30CapFront (evolve)
open Rule30CapBalance (Anchored distance)

private theorem white_at (x : Orbit) (law : Law x) (a j : Nat) (z : Int)
    (white : White x a z j) : x (a+j) z = false := by
  induction j generalizing z with
  | zero => simpa only [Nat.add_zero] using white z (by omega) (by omega)
  | succ j ih =>
    rw [Nat.add_succ, law, ih (z-1) (fun i lo hi => white i (by omega) (by omega)),
      ih z (fun i lo hi => white i (by omega) (by omega)),
      ih (z+1) (fun i lo hi => white i (by omega) (by omega))]
    rfl

/-- A centered vacant interval is recovered from its eastern half and the
consecutive white observations at its center. -/
theorem white_iff_east_and_future (x : Orbit) (law : Law x) (a r : Nat) :
    White x a 0 r ↔ (∀ z : Int, 1 ≤ z → z ≤ (r:Int) → x a z = false) ∧
      ∀ j : Nat, j ≤ r → x (a+j) 0 = false := by
  constructor
  · intro white
    refine ⟨fun z lo hi => white z (by omega) (by omega), ?_⟩
    intro j hj
    exact white_at x law a j 0 (fun i lo hi => white i (by omega) (by omega))
  · rintro ⟨east,future⟩
    let row := fun z : Int => if z ≤ (r:Int) then false else x a z
    let y := evolve row
    have hy : Law y := by intro t z; rfl
    have atZero : x a 0 = false := by simpa only [Nat.add_zero] using future 0 (Nat.zero_le _)
    have base (z : Int) (lo : 0 ≤ z) : x a z = y 0 z := by
      change x a z = (if z ≤ (r:Int) then false else x a z)
      by_cases small : z ≤ (r:Int)
      · rw [if_pos small]
        by_cases zero : z=0
        · rwa [zero]
        · exact east z (by omega) small
      · rw [if_neg small]
    have whole : White y 0 0 r := by
      intro z _ hi
      change (if z ≤ (r:Int) then false else x a z) = false
      rw [if_pos (by omega)]
    have trace (j : Nat) (hj : j ≤ r) : x (a+j) 0 = y (0+j) 0 :=
      (future j hj).trans (white_at y hy 0 j 0 (fun i lo hi =>
        whole i (by omega) (by omega))).symm
    have recovered := Rule30CapTemporal.recover x y law hy a 0 base r trace
    intro i lo hi
    exact (recovered i (by omega)).trans (whole i lo hi)

/-- The left anchored seed makes the nearest-black distance finite. This
equivalence is its exact temporal and positive-half threshold description. -/
theorem distance_threshold (x : Orbit) (law : Law x) (anchor : Anchored x) (a r : Nat) :
    r < distance x a ↔ (∀ z : Int, 1 ≤ z → z ≤ (r:Int) → x a z = false) ∧
      ∀ j : Nat, j ≤ r → x (a+j) 0 = false :=
  (Rule30CapBalance.distance_spec x anchor a r).symm.trans (white_iff_east_and_future x law a r)

end Rule30EastDistance
#print axioms Rule30EastDistance.white_iff_east_and_future
#print axioms Rule30EastDistance.distance_threshold
