import Orientation139
import HalfDisjunction

/-! Reflection exchanges the even and odd 139-cell halves of the original coloring. -/

namespace Green17ParityBound
open Green17Prefix204 Green17Tight139

def reflect (f : Nat → Bool) (i : Nat) := f (277-i)

theorem reflect_model (f : Nat → Bool) (m : Original278 f) : Original278 (reflect f) where
  free a d pos fit x y z := by
    apply m.free (277-(a+2*d)) d pos (by omega) z
    · simpa only [reflect,show 277-(a+2*d)+d=277-(a+d) by omega] using y
    · simpa only [reflect,show 277-(a+2*d)+2*d=277-a by omega] using x
  hit a d pos fit := by
    obtain ⟨j,lt,red⟩ := m.hit (277-(a+16*d)) d pos (by omega)
    have bound := Nat.mul_le_mul_right d (show j≤16 by omega)
    have mul := Nat.sub_mul 16 j d
    exact ⟨16-j,by omega,by simpa only [reflect,show 277-(a+(16-j)*d)=277-(a+16*d)+j*d by omega] using red⟩

theorem count_congr (f g : Nat → Bool) (n : Nat) (eqn : ∀ i : Nat, i<n → f i=g i) :
    count f 0 n=count g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [count,Nat.zero_add,ih (fun i h => eqn i (by omega)),eqn n (by omega)]

theorem reflect_even (f : Nat → Bool) :
    count (fun i => reflect f (2*i)) 0 139=count (fun i => f (2*i+1)) 0 139 := by
  let g := fun i => f (2*i+1)
  have a : count (fun i => reflect f (2*i)) 0 139=count (Green17Orientation139.mirror g) 0 139 := by
    apply count_congr
    intro i hi
    change f (277-2*i)=f (2*(138-i)+1)
    congr 1
    omega
  have b := Green17Orientation139.reverse_count g 0 139 (by decide)
  exact a.trans b

theorem both_of_even (k : Nat) (even : ∀ f : Nat → Bool, Original278 f → k≤count (fun i => f (2*i)) 0 139)
    (f : Nat → Bool) (m : Original278 f) :
    (k≤count (fun i => f (2*i)) 0 139 ∧ k≤count (fun i => f (2*i+1)) 0 139) ∧
      2*k≤count f 0 278 := by
  have a := even f m
  have b := even (reflect f) (reflect_model f m)
  rw [reflect_even] at b
  have sum := parity_count f 139
  change count f 0 278=_ at sum
  exact ⟨⟨a,b⟩,by omega⟩

#print axioms reflect_model
#print axioms reflect_even
#print axioms both_of_even
end Green17ParityBound
