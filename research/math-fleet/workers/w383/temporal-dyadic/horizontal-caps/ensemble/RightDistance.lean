prelude
import BlackWitness

namespace Rule30RightDistance
open Rule30BlackWitness (Orbit Law)

/-- d is the coordinate of the first black strictly to the right of the origin. -/
def FirstPositive (x : Orbit) (a : Nat) (d : Int) : Prop :=
  1 ≤ d ∧ x a d = true ∧ ∀ z : Int, 1 ≤ z → z < d → x a z = false

/-- The initial black run ends immediately before L. The center is black. -/
def BlackRun (x : Orbit) (a : Nat) (L : Int) : Prop :=
  1 ≤ L ∧ x a L = false ∧ ∀ z : Int, 0 ≤ z → z < L → x a z = true

/-- After a black center, the next positive distance is L or L+1,
depending only on the bit immediately beyond the first white. -/
theorem reset_after_black (x : Orbit) (law : Law x) (a : Nat) (L : Int)
    (run : BlackRun x a L) :
    FirstPositive x (a+1) (if x a (L+1) then L+1 else L) := by
  obtain ⟨pos,white,black⟩ := run
  have earlier (z : Int) (lo : 1 ≤ z) (hi : z < L) : x (a+1) z = false := by
    rw [law, black (z-1) (by omega) (by omega), black z (by omega) hi] <;> rfl
  cases e : x a (L+1) with
  | false =>
    change FirstPositive x (a+1) L
    refine ⟨pos,?_ ,earlier⟩
    rw [law, black (L-1) (by omega) (by omega), white, e] <;> rfl
  | true =>
    change FirstPositive x (a+1) (L+1)
    have last : x (a+1) L = false := by
      rw [law, black (L-1) (by omega) (by omega), white, e] <;> rfl
    refine ⟨by omega,?_,?_⟩
    · rw [law, show L+1-1=L by omega, white, e] <;> rfl
    · intro z lo hi
      by_cases equals : z=L
      · rwa [equals]
      · exact earlier z lo (by omega)

/-- A white center moves an existing positive black front towards site one,
which remains pinned if the front has already arrived there. -/
theorem countdown_after_white (x : Orbit) (law : Law x) (a : Nat) (d : Int)
    (center : x a 0 = false) (first : FirstPositive x a d) :
    FirstPositive x (a+1) (if d=1 then 1 else d-1) := by
  obtain ⟨pos,on,off⟩ := first
  have below (z : Int) (lo : 0 ≤ z) (hi : z < d) : x a z = false := by
    by_cases zero : z=0
    · rwa [zero]
    · exact off z (by omega) hi
  by_cases eq : d=1
  · subst d
    rw [if_pos rfl]
    refine ⟨by omega,?_,fun z l h => False.elim (by omega)⟩
    rw [law, show (1:Int)-1=0 by decide, center, on] <;> rfl
  · rw [if_neg eq]
    refine ⟨by omega,?_,?_⟩
    · rw [law, below (d-1-1) (by omega) (by omega), below (d-1) (by omega) (by omega),
        show d-1+1=d by omega, on] <;> rfl
    · intro z lo hi
      rw [law, below (z-1) (by omega) (by omega), below z (by omega) (by omega),
        below (z+1) (by omega) (by omega)] <;> rfl

end Rule30RightDistance
#print axioms Rule30RightDistance.reset_after_black
#print axioms Rule30RightDistance.countdown_after_white
