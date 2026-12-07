module
prelude
public import RankBalancedQuartets

@[expose] public section
namespace Erdos41.TwoClockTransport
open RankBalancedQuartets

def up (f : Nat → Nat) (i : Nat) := f (i+1) - f i
def down (f : Nat → Nat) (i : Nat) := f i - f (i+1)

/-- Positive and negative increments differ exactly by the boundary flux. -/
theorem line (f : Nat → Nat) (s n : Nat) :
    block (up f) s n + f s = block (down f) s n + f (s+n) := by
  induction n with
  | zero => simp [block]
  | succ n ih =>
    change block (up f) s n + (f (s+n+1)-f (s+n)) + f s =
      block (down f) s n + (f (s+n)-f (s+n+1)) + f (s+n+1)
    omega

/-- Transport an exact row identity across an arbitrary number of rows. -/
theorem rows {a b u v : Nat → Nat} (eq : ∀ j, a j+u j=b j+v j) (s n : Nat) :
    block a s n + block u s n = block b s n + block v s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have atEnd := eq (s+n)
    simp only [block]
    omega

theorem square (f : Nat → Nat → Nat) (s t n : Nat) :
    block (fun j => block (up (f j)) t n) s n + block (fun j => f j t) s n =
    block (fun j => block (down (f j)) t n) s n + block (fun j => f j (t+n)) s n :=
  rows (fun j => line (f j) t n) s n

/-- A macroscopic sum of absolute increments and a bounded signed flux
force macroscopic increments of each sign in the same direction. -/
theorem both_signs {plus minus left right cost flux : Nat}
    (tel : plus+left=minus+right) (bl : left≤flux) (br : right≤flux)
    (energy : 2*cost+flux ≤ plus+minus) : cost≤plus ∧ cost≤minus := by
  omega

end Erdos41.TwoClockTransport
