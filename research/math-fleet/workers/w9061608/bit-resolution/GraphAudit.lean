import Masks
import ExtendedGeometry

namespace W9061608.GraphResolution.Masks
open SimpleGraph W402.LongestPath W402.LongestPath.Fixed
open W9061608.GraphResolution.ExtendedGeometry

def RangeTrue (test : Nat → Bool) (first limit : Nat) : Prop :=
  ∀ i, first ≤ i → i < limit → test i = true

def slice (test : Nat → Bool) (first count : Nat) : Bool :=
  (List.range count).all fun k => test (first+k)

theorem of_slice {test : Nat → Bool} {first count : Nat}
    (checked : slice test first count = true) : RangeTrue test first (first+count) := by
  intro i lo hi
  have small : i-first < count := by omega
  have h := List.all_eq_true.mp checked (i-first) (List.mem_range.mpr small)
  have same : first+(i-first) = i := by omega
  rw [same] at h
  exact h

theorem join {test : Nat → Bool} {a b c : Nat}
    (left : RangeTrue test a b) (right : RangeTrue test b c) : RangeTrue test a c := by
  intro i lo hi
  by_cases middle : i < b
  · exact left i lo middle
  · exact right i (by omega) hi

theorem graph_obstruction {n : Nat} (decode : Nat → Feature) (db : Nat → Clause)
    (steps : Nat → List Step) (reason : Nat → Reason n) (base stop : Nat)
    (empty : pack (db stop) = ⟨0,0⟩)
    (initial : RangeTrue (fun i => (reason i).check ⟨decode,db i⟩) 0 base)
    (derived : RangeTrue (fun i => checkRow (fun j => pack (db j)) i (steps i)) base (stop+1)) :
    LongestObstruction n := by
  intro V _ G _ real z a b rules maximal
  let σ := fun x => observe G real z (decode x)
  apply refutation (fun i => pack (db i)) steps base stop empty _ σ
  · intro i low high
    exact derived i low (by omega)
  · intro i less
    apply pack_sound
    exact reason_sound G real z rules maximal ⟨decode,db i⟩ (reason i) (initial i (Nat.zero_le _) less)

end W9061608.GraphResolution.Masks
