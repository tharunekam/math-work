import Canonical231To84

/-! Application of the sharp 69-point parity rule to the four exceptional twelve-red census entries. -/
namespace Green17BoundaryCatalogue
open Green17Prefix204 Green17Dyadic

def agrees (f : Nat → Bool) (side : Nat) (points : List Nat) : Prop :=
  ∀ i : Nat, i<139 → f (2*i+side)=decide (i∈points)

theorem count_congr_before (f g : Nat → Bool) (n : Nat)
    (same : ∀ i : Nat, i<n → f i=g i) : count f 0 n=count g 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prefix := ih (fun i hi => same i (by omega))
    have last := same n (by omega)
    simp only [count,Nat.zero_add,prefix,last]

theorem exclude_sparse_window (f : Nat → Bool) (allWindows : AllParityWindows69 f)
    (side off : Nat) (points : List Nat) (sideOK : side≤1) (room : off+69≤139)
    (sparse : count (fun i => decide (off+i∈points)) 0 69=4) : ¬agrees f side points := by
  intro pattern
  have atLeast := allWindows (2*off+side) (by omega)
  have equal : count (fun i => f ((2*off+side)+2*i)) 0 69 =
      count (fun i => decide (off+i∈points)) 0 69 := by
    apply count_congr_before
    intro i hi
    rw [show 2*off+side+2*i=2*(off+i)+side by omega]
    exact pattern _ (by omega)
  rw [equal,sparse] at atLeast
  omega

def fourExceptional : List (Nat × List Nat) := [
  (69,[15,17,22,37,54,56,67,68,83,100,105,122]),
  (0,[15,32,37,54,69,70,81,83,100,115,120,122]),
  (70,[16,18,23,38,55,57,68,69,84,101,106,123]),
  (0,[16,33,38,55,70,71,82,84,101,116,121,123])]

theorem table : fourExceptional.all (fun x =>
    decide (x.1+69≤139 ∧ count (fun i => decide (x.1+i∈x.2)) 0 69=4))=true := by decide +kernel

theorem excludes_original_four (r : Fin 278 → Bool) (hr : RedFree r) (hb : BlueFree r)
    (side : Nat) (sideOK : side≤1) (entry : Nat × List Nat) (mem : entry∈fourExceptional) :
    ¬agrees (extend139 r) side entry.2 := by
  have data : entry.1+69≤139 ∧ count (fun i => decide (entry.1+i∈entry.2)) 0 69=4 :=
    of_decide_eq_true (List.all_eq_true.mp table entry mem)
  exact exclude_sparse_window _ (original_parity_windows69 r hr hb)
    side entry.1 entry.2 sideOK data.1 data.2

#print axioms table
#print axioms excludes_original_four
end Green17BoundaryCatalogue
