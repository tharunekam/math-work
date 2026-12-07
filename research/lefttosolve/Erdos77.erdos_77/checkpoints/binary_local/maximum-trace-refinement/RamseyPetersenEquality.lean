prelude
import Init.Prelude

/-! The Petersen graph as the disjointness graph on the ten 2-subsets of
a five-element set. Every finite check below is closed kernel reduction.
The two loops in the mixed-count check cover all one hundred ordered
pairs, including the ten diagonals. -/

namespace Erdos77Petersen

def endpoints : Nat → Nat × Nat
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (0,4)
  | 4 => (1,2)
  | 5 => (1,3)
  | 6 => (1,4)
  | 7 => (2,3)
  | 8 => (2,4)
  | _ => (3,4)

def red (u v : Nat) : Bool :=
  let a := endpoints u
  let b := endpoints v
  !(a.1 == b.1 || a.1 == b.2 || a.2 == b.1 || a.2 == b.2)

def blue (u v : Nat) : Bool := !(u == v) && !(red u v)

def count (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => count p n + (if p n then 1 else 0)

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every p n && p n

def mixed (u v : Nat) : Nat := count (fun x => red u x && blue v x) 10
def commonRed (u v : Nat) : Nat := count (fun x => red u x && red v x) 10

set_option maxRecDepth 24000 in
theorem degrees :
    every (fun u => count (red u) 10 == 3 && count (blue u) 10 == 6) 10 = true := rfl

set_option maxRecDepth 24000 in
theorem opposite_intersections :
    every (fun u => every (fun v => mixed u v == (if u == v then 0 else 2)) 10) 10 = true := rfl

set_option maxRecDepth 24000 in
theorem same_color_parameters :
    every (fun u => every (fun v => (u == v) ||
      (commonRed u v == (if red u v then 0 else 1))) 10) 10 = true := rfl

theorem biased_density_equality :
    (10*3)*(10*6) = 10*10*9*2 ∧ 4*2 < 9 := ⟨rfl, Nat.le_refl 9⟩

end Erdos77Petersen

#print axioms Erdos77Petersen.degrees
#print axioms Erdos77Petersen.opposite_intersections
#print axioms Erdos77Petersen.same_color_parameters
#print axioms Erdos77Petersen.biased_density_equality
