prelude
import RowReturnDensity
import BlackSingleton

namespace Rule30SingletonRowReturns
open Rule30SharpFlipTransfer (Orbit Law bit)
open Rule30BlackSingleton (Seed)
open Rule30RowReturns (row near gap prior3 face rankAt)

def whole (t : Nat) (f : Int → Nat) := row f (-(t:Int)-3) (2*t+7)

private theorem exterior (x : Orbit) (law : Law x) (seed : Seed x) (t : Nat) (z : Int)
    (out : z < -(t:Int) ∨ (t:Int)<z) : x t z=false := by
  induction t generalizing z with
  | zero => rw [seed,decide_eq_false (by omega)]
  | succ t ih =>
    rw [law,ih (z-1) (by omega),ih z (by omega),ih (z+1) (by omega)]
    rfl

private theorem empty_rank (x : Orbit) (law : Law x) (seed : Seed x) (t : Nat) (w : Int)
    (outside : w+5 < -(t:Int) ∨ (t:Int) < w) : rankAt x t w=1 := by
  unfold rankAt
  rw [exterior x law seed t _ (by omega),exterior x law seed t _ (by omega),
    exterior x law seed t _ (by omega),exterior x law seed t _ (by omega),
    exterior x law seed t _ (by omega),exterior x law seed t _ (by omega)]
  decide

private theorem empty_face (x : Orbit) (law : Law x) (seed : Seed x) (t : Nat) (w : Int)
    (outside : w < -(t:Int) ∨ (t:Int) < w-1) : face x t w=1 := by
  unfold face
  rw [exterior x law seed t _ (by omega),exterior x law seed t _ (by omega)]
  rfl

/-- In every positive-age row of the true single seed, three times the number
of black sites which were already black equals the black population plus two
times the number of intervening one-cell white gaps in the preceding row. -/
theorem consecutive (x : Orbit) (law : Law x) (seed : Seed x) (t : Nat) :
    whole (t+1) (fun z=>bit (x (t+1) z))+2*whole (t+1) (gap x t)
      = 3*whole (t+1) (near x t) := by
  let w := -((t+1:Nat):Int)-3
  let len:=2*(t+1)+7
  have h:=Rule30RowReturns.one_tick x law t w len
  rw [empty_face x law seed t (w+len) (by dsimp [w,len]; omega),
    empty_face x law seed t w (by dsimp [w]; omega)] at h
  change row _ w len + 2*row _ w len = 3*row _ w len
  omega

/-- At least one half of every entire genuine row after age two is black at
some common spatial position at one of the preceding three ticks, among the
black observations in the terminal row. -/
theorem within_three (x : Orbit) (law : Law x) (seed : Seed x) (t : Nat) :
    whole (t+3) (fun z=>bit (x (t+3) z)) ≤ 2*whole (t+3) (prior3 x t) := by
  let w := -((t+3:Nat):Int)-6
  let len:=2*(t+3)+7
  have h:=Rule30RowReturns.three_ticks x law t w len
  rw [empty_rank x law seed t (w+len) (by dsimp [w,len]; omega),
    empty_rank x law seed t w (by dsimp [w]; omega)] at h
  have shift : w+3= -((t+3:Nat):Int)-3 := by dsimp [w]; omega
  rw [shift] at h
  change row _ _ len ≤ 2*row _ _ len
  omega

end Rule30SingletonRowReturns
#print axioms Rule30SingletonRowReturns.consecutive
#print axioms Rule30SingletonRowReturns.within_three
