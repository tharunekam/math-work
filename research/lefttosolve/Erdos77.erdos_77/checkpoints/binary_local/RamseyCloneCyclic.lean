prelude
import RamseyCloneIncidence

namespace Erdos77CloneBarrier

open Erdos77ExtensionRows (Table Mask size size_congr Monochrome)
open Erdos77Pivot (split_size offset)

def circularIndex (n a i : Nat) := if a+i<n then a+i else a+i-n
def rotateMask (n a : Nat) (e : Mask) (i : Nat) := e (circularIndex n a i)

def rotations (n : Nat) (e : Mask) : Nat → List Mask
  | 0 => []
  | j+1 => rotateMask n j e :: rotations n e j

private theorem rot_card (n a : Nat) (e : Mask) (ha:a≤n) :
    size n (rotateMask n a e)=size n e := by
  let b:=n-a
  have ab:a+b=n:=by dsimp [b];omega
  have ba:b+a=n:=by omega
  have front:size b (rotateMask n a e)=size b (offset a e) := by
    apply size_congr
    intro i hi
    have ok:a+i<n:=by omega
    simp [rotateMask,circularIndex,offset,ok]
  have back:size a (offset b (rotateMask n a e))=size a e := by
    apply size_congr
    intro i _
    have no:¬a+(b+i)<n:=by omega
    have sub:a+(b+i)-n=i:=by omega
    simp [offset,rotateMask,circularIndex,no,sub]
  calc
    size n (rotateMask n a e)=size (b+a) (rotateMask n a e) := congrArg (fun t => size t (rotateMask n a e)) ba.symm
    _ = size b (offset a e)+size a e := by rw [split_size,front,back]
    _ = size (a+b) e := by rw [split_size,Nat.add_comm]
    _ = size n e := congrArg (fun t => size t e) ab

private theorem frequency_rotations (n j i : Nat) (e : Mask) :
    frequency (rotations n e j) i=size j (rotateMask n i e) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (if rotateMask n j e i then 1 else 0)+frequency (rotations n e j) i=_
    rw [ih,size,Nat.add_comm]
    have swap:rotateMask n j e i=rotateMask n i e j := by simp [rotateMask,circularIndex,Nat.add_comm]
    rw [swap]

theorem cyclic_uniform (n : Nat) (e : Mask) (i : Nat) (hi:i<n) :
    frequency (rotations n e n) i=size n e := by
  rw [frequency_rotations,rot_card n i e (Nat.le_of_lt hi)]

/-- Invariance of the undirected lower-triangular coloring under all translations. -/
def Circulant (n : Nat) (G : Table) :=
  ∀a,a<n → ∀i,i<n → ∀j,j<i →
    G i j=G (max (circularIndex n a i) (circularIndex n a j))
            (min (circularIndex n a i) (circularIndex n a j))

private theorem rot_mono (n a : Nat) (G : Table) (e : Mask) (c : Bool) (ha:a<n)
    (cyclic : Circulant n G) (mono : Monochrome n G c e) :
    Monochrome n G c (rotateMask n a e) := by
  intro i hi j hj ei ej
  let x:=circularIndex n a i
  let y:=circularIndex n a j
  have hx:x<n:=by dsimp [x,circularIndex];split <;> omega
  have hy:y<n:=by dsimp [y,circularIndex];split <;> omega
  have ne:x≠y:=by
    dsimp [x,y,circularIndex];split <;> split <;> omega
  rw [cyclic a ha i hi j hj]
  change G (max x y) (min x y)=c
  by_cases lt:y<x
  · rw [Nat.max_eq_left (Nat.le_of_lt lt),Nat.min_eq_right (Nat.le_of_lt lt)]
    exact mono x hx y lt ei ej
  · have lt':x<y:=by omega
    rw [Nat.max_eq_right (Nat.le_of_lt lt'),Nat.min_eq_left (Nat.le_of_lt lt')]
    exact mono y hy x lt' ej ei

private theorem rot_family (n j k : Nat) (G : Table) (e : Mask) (c : Bool) (le:j≤n)
    (cyclic : Circulant n G) (mono : Monochrome n G c e) (sz:size n e=k) :
    ∀v, v∈rotations n e j → Monochrome n G c v ∧ size n v=k := by
  induction j with
  | zero => simp [rotations]
  | succ j ih =>
    intro v hv
    rcases List.mem_cons.mp hv with head|tail
    · subst v
      exact ⟨rot_mono n j G e c (by omega) cyclic mono,(rot_card n j e (by omega)).trans sz⟩
    · exact ih (by omega) v tail

/-- A positive k-clique in each color of a circulant graph rules out
multiplicative one-step growth by twins beyond 1+2/k. -/
theorem circulant_gain (n k : Nat) (G : Table) (A B p d : Mask) (pos : 0<k)
    (cyclic : Circulant n G)
    (red : Monochrome n G true A) (ra : size n A=k)
    (blue : Monochrome n G false B) (bb : size n B=k)
    (Rs : SafeLift n k G p d true) (Bs : SafeLift n k G p d false) :
    k*size n p≤n+n := by
  apply uniform_two_color_gain n k k k G p d (rotations n A n) (rotations n B n)
    pos pos (fun i hi => (cyclic_uniform n A i hi).trans ra)
    (fun i hi => (cyclic_uniform n B i hi).trans bb)
  · exact rot_family n n k G A true (Nat.le_refl n) cyclic red ra
  · exact rot_family n n k G B false (Nat.le_refl n) cyclic blue bb
  · exact Rs
  · exact Bs

end Erdos77CloneBarrier

#print axioms Erdos77CloneBarrier.cyclic_uniform
#print axioms Erdos77CloneBarrier.circulant_gain
