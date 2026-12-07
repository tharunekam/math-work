prelude
import BinaryFibers

namespace Erdos77CubeWalk

open Erdos77Binary (Cube origin add)

def flip : (m : Nat) → Cube m → Cube m
  | 0,_ => ()
  | m+1,(b,x) => (!b,flip m x)

def distance : (m : Nat) → Cube m → Cube m → Nat
  | 0,_,_ => 0
  | m+1,(b,x),(c,y) => (if b=c then 0 else 1)+distance m x y

private def firstOnes : (m : Nat) → Nat → Cube m
  | 0,_ => ()
  | m+1,0 => (false,origin m)
  | m+1,i+1 => (true,firstOnes m i)

private def toggle : (m : Nat) → Nat → Cube m → Cube m
  | 0,_,_ => ()
  | _+1,0,(b,x) => (!b,x)
  | m+1,i+1,(b,x) => (b,toggle m i x)

/-- Flip coordinates in increasing order and continue from the beginning. -/
def walk (m : Nat) : Nat → Cube m
  | 0 => origin m
  | i+1 => toggle m (i%m) (walk m i)

theorem flip_flip (m : Nat) (x : Cube m) : flip m (flip m x)=x := by
  induction m with
  | zero => cases x; rfl
  | succ m ih => rcases x with ⟨b,x⟩; cases b <;> simp [flip,ih] <;> rfl

theorem add_flip (m : Nat) (x y : Cube m) : add m x (flip m y)=flip m (add m x y) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    cases b <;> cases c <;> simp [add,flip,ih] <;> rfl

theorem distance_flip_right (m : Nat) (x y : Cube m) :
    distance m x (flip m y)+distance m x y=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨b,x⟩; rcases y with ⟨c,y⟩
    have h:=ih x y
    cases b <;> cases c <;> simp [distance,flip] <;> omega

theorem distance_add_left (m : Nat) (x u v : Cube m) :
    distance m (add m x u) (add m x v)=distance m u v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨b,x⟩; rcases u with ⟨c,u⟩; rcases v with ⟨d,v⟩
    cases b <;> cases c <;> cases d <;> simp [distance,add,ih]

private theorem prefix_zero (m : Nat) : firstOnes m 0=origin m := by cases m <;> rfl

private theorem prefix_full (m : Nat) : firstOnes m m=flip m (origin m) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [firstOnes,flip,origin,ih] <;> rfl

private theorem toggle_prefix (m i : Nat) (h : i<m) : toggle m i (firstOnes m i)=firstOnes m (i+1) := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [toggle,firstOnes, prefix_zero] <;> rfl
    | succ i => exact congrArg (fun x => (true,x)) (ih i (by omega))

private theorem toggle_flip (m i : Nat) (x : Cube m) : toggle m i (flip m x)=flip m (toggle m i x) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rcases x with ⟨b,x⟩
    cases i with
    | zero => rfl
    | succ i => exact congrArg (fun z => (!b,z)) (ih i x)

private theorem first_walk (m i : Nat) (h : i≤m) : walk m i=firstOnes m i := by
  induction i with
  | zero => exact (prefix_zero m).symm
  | succ i ih =>
    rw [walk,ih (by omega),Nat.mod_eq_of_lt (by omega : i<m),toggle_prefix m i (by omega)]

/-- Advancing by m flips every bit, including when the starting position
already lies in a later traversal of the coordinate cycle. -/
theorem walk_antipode (m i : Nat) : walk m (i+m)=flip m (walk m i) := by
  induction i with
  | zero => rw [Nat.zero_add,first_walk m m (Nat.le_refl _),prefix_full]; rfl
  | succ i ih =>
    rw [Nat.succ_add,walk,walk,ih,Nat.add_mod_right,toggle_flip]

private theorem distance_self (m : Nat) (x : Cube m) : distance m x x=0 := by
  induction m with
  | zero => rfl
  | succ m ih => rcases x with ⟨b,x⟩; simp [distance,ih]

private theorem triangle (m : Nat) (u v w : Cube m) :
    distance m u w≤distance m u v+distance m v w := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rcases u with ⟨a,u⟩; rcases v with ⟨b,v⟩; rcases w with ⟨c,w⟩
    have h:=ih u v w
    cases a <;> cases b <;> cases c <;> simp [distance] <;> omega

private theorem one_step (m i : Nat) (x : Cube m) : distance m x (toggle m i x)≤1 := by
  induction m generalizing i with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    rcases x with ⟨b,x⟩
    cases i with
    | zero => cases b <;> simp [distance,toggle,distance_self]
    | succ i => simpa [distance,toggle] using ih i x

theorem walk_distance (m i j : Nat) (h : i≤j) : distance m (walk m i) (walk m j)≤j-i := by
  induction j with
  | zero => have eq : i=0 := by omega
            subst i
            simp [distance_self]
  | succ j ih =>
    by_cases last : i=j+1
    · subst i; simp [distance_self]
    · have t:=triangle m (walk m i) (walk m j) (walk m (j+1))
      have a:=ih (by omega)
      have b:=one_step m (j%m) (walk m j)
      change distance m (walk m j) (walk m (j+1))≤1 at b
      omega

end Erdos77CubeWalk

#print axioms Erdos77CubeWalk.walk_antipode
#print axioms Erdos77CubeWalk.walk_distance
