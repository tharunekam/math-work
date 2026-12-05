import Rank83Base
import Gap17

/-! The eight extremal 83-cell patterns each prevent an extension by two cells on one side. -/
namespace Green17Ranks83
open Green17Three62 Green17RedRanks

def missEven (xs : List Nat) (start : Nat) : Bool :=
  (List.range 16).all (fun j => decide (start+2*j∉xs))

def rightSide (xs : List Nat) : Prop := 50∈xs ∧ 67∈xs ∧ missEven xs 52=true
def leftSide (xs : List Nat) : Prop := 15∈xs ∧ 32∈xs ∧ missEven xs 0=true

instance (xs : List Nat) : Decidable (rightSide xs) := by unfold rightSide; infer_instance
instance (xs : List Nat) : Decidable (leftSide xs) := by unfold leftSide; infer_instance

theorem sides (xs : List Nat) (h : xs∈known) : rightSide xs ∨ leftSide xs := by
  have table : known.all (fun v => decide (rightSide v ∨ leftSide v))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp table xs h)

theorem avoid {xs : List Nat} {s : Nat} (h : missEven xs s=true) {j : Nat} (hj : j<16) : s+2*j∉xs := by
  exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_range.mpr hj))

theorem no_centered {f : Nat → Bool} {n s : Nat} (free : Free f n) (hit : Hit f n)
    (leftRoom : 2≤s) (rightRoom : s+84<n) {xs : List Nat} (mem : xs∈known)
    (shape : Matches (fun j => f (s+j)) 83 xs) : False := by
  obtain good|good := sides xs mem
  · obtain ⟨r50,r67,miss⟩ := good
    have f50 := (shape 50 (by decide)).mpr r50
    have f67 := (shape 67 (by decide)).mpr r67
    obtain ⟨j,hj,red⟩ := Green17Gap17.right free hit (s+50) 1 (by decide) (by omega)
      f50 (by simpa only [show s+50+17*1=s+67 by omega] using f67)
    have fit : 52+2*j<83 := by omega
    apply avoid miss hj
    apply (shape (52+2*j) fit).mp
    simpa only [show s+50+2*1+j*(2*1)=s+(52+2*j) by omega] using red
  · obtain ⟨r15,r32,miss⟩ := good
    have f15 := (shape 15 (by decide)).mpr r15
    have f32 := (shape 32 (by decide)).mpr r32
    obtain ⟨j,hj,red⟩ := Green17Gap17.left free hit (s-2) 1 (by decide) (by omega)
      (by simpa only [show s-2+17*1=s+15 by omega] using f15)
      (by simpa only [show s-2+34*1=s+32 by omega] using f32)
    apply avoid miss hj
    apply (shape (0+2*j) (by omega)).mp
    simpa only [show s-2+2*1+j*(2*1)=s+(0+2*j) by omega] using red

#print axioms sides
#print axioms no_centered
end Green17Ranks83
