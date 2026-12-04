/- SPDX-License-Identifier: Apache-2.0 -/
import W19AlignedPhysicalTrees
import W19TableEnumeration

/-! Read the actual adjacent heights of a positive physical table. The
leading root marker is discarded and the remaining word is height-typed. -/
namespace W19SixTableAnalysis
open W19PhysicalRecordTable W19AlignedPhysicalTrees W19GapTableDecoder W19GapSchedule

private def block (h : Height) : ℕ → List Height
  | 0 => []
  | n+1 => h :: List.replicate n .one

private def group : List ℕ → List Height
  | [] => []
  | n::ns => block .three n ++ ns.flatMap (block .two)

private def word (t : Table) : List Height := t.flatMap group

def heights (t : Table) : List Height := (word t).tail

private theorem block_values (h : Height) (n : ℕ) : (block h n).map val = blockWord (val h) n := by
  cases n <;> simp [block,blockWord,val]

private theorem group_values (ns : List ℕ) : (group ns).map val = groupWord ns := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    simp only [group,groupWord,List.map_append,List.map_flatMap,block_values]
    rfl

private theorem word_values (t : Table) : (word t).map val = fullWord t := by
  simp only [word,fullWord,List.map_flatMap,group_values]

private theorem block_length (h : Height) (n : ℕ) : (block h n).length = n := by
  cases n <;> simp [block]

private theorem group_length (ns : List ℕ) : (group ns).length = ns.sum := by
  cases ns with
  | nil => rfl
  | cons n ns =>
    simp only [group,List.length_append,block_length,List.length_flatMap,List.sum_cons]
    simp

theorem lengths (t : Table) : (heights t).length = leafCount t - 1 := by
  simp only [heights,word,List.length_tail,List.length_flatMap,leafCount,List.sum_flatten]
  simp [group_length]

theorem values (t : Table) : (heights t).map val = (fullWord t).tail := by
  rw [heights,← word_values t]
  cases word t <;> rfl

theorem record (t : Table) (pos : Positive t) (nonempty : t ≠ []) :
    digits t = architectRecord (true,(heights t).map val) := by
  obtain ⟨gaps,head⟩ := starts t pos nonempty
  have restored : restore (true,(heights t).map val) = fullWord t := by
    rw [values,head]
    rfl
  exact (congrArg digits ((congrArg decode restored).trans (decodeWord t pos))).symm

theorem record_of_positive_count (t : Table) (pos : Positive t) (hc : 0 < leafCount t) :
    digits t = architectRecord (true,(heights t).map val) :=
  record t pos (fun e => by subst t; exact Nat.lt_irrefl _ hc)

end W19SixTableAnalysis
