import TruthSelections

namespace Erdos142Interval90.TruthColumns

open FourTermInterval FourTermInterval.Extrema

/-- A catalogue indexes a sparse subset of the binary words. A branch splits
the range of plain words at a relative offset. The compressed indices place
all entries of its left child before the entries of its right child. -/
inductive Catalogue where
  | empty
  | item (word : Nat)
  | branch (cut : Nat) (left right : Catalogue)

namespace Catalogue

def size : Catalogue → Nat
  | .empty => 0
  | .item _ => 1
  | .branch _ left right => left.size + right.size

def entry : Catalogue → Nat → Nat
  | .empty, _ => 0
  | .item word, _ => word
  | .branch _ left right, i =>
    if i < left.size then left.entry i else right.entry (i-left.size)

def raw : Catalogue → Nat → Nat
  | .empty, _ => 0
  | .item word, base => if base ≤ word then 2^(word-base) else 0
  | .branch cut left right, base => append (left.raw base) (right.raw (base+cut)) cut

def bits : Catalogue → Nat → Nat
  | .empty, _ => 0
  | .item word, j => if word.testBit j then 1 else 0
  | .branch _ left right, j => append (left.bits j) (right.bits j) left.size

theorem raw_sound (tree : Catalogue) (base pos : Nat)
    (live : (tree.raw base).testBit pos = true) :
    ∃ i < tree.size, tree.entry i = base+pos := by
  induction tree generalizing base pos with
  | empty => simp [raw] at live
  | item word =>
    by_cases h : base ≤ word
    · have same : word-base = pos := by
        simpa only [raw, if_pos h, Nat.testBit_two_pow, decide_eq_true_eq] using live
      exact ⟨0, by decide, by simp only [entry]; omega⟩
    · simp [raw, h] at live
  | branch cut left right ihl ihr =>
    rw [raw, append_get] at live
    by_cases low : pos < cut
    · rw [if_pos low] at live
      obtain ⟨i, bound, eq⟩ := ihl base pos live
      exact ⟨i, by simp only [size]; omega, by simpa only [entry, if_pos bound] using eq⟩
    · rw [if_neg low] at live
      obtain ⟨i, bound, eq⟩ := ihr (base+cut) (pos-cut) live
      refine ⟨left.size+i, by simp only [size]; omega, ?_⟩
      have high : ¬left.size+i < left.size := by omega
      simp only [entry, if_neg high, Nat.add_sub_cancel_left]
      omega

theorem bits_at (tree : Catalogue) (i j : Nat) (inside : i < tree.size) :
    (tree.bits j).testBit i = (tree.entry i).testBit j := by
  induction tree generalizing i with
  | empty => simp [size] at inside
  | item word =>
    have z : i = 0 := by simpa only [size, Nat.lt_one_iff] using inside
    subst i
    cases h : word.testBit j <;> simp [bits, entry, h]
  | branch cut left right ihl ihr =>
    simp only [size] at inside
    by_cases low : i < left.size
    · simpa only [entry, bits, append_get, if_pos low] using ihl i low
    · have tail : i-left.size < right.size := by omega
      simpa only [entry, bits, append_get, if_neg low] using ihr (i-left.size) tail

/-- A bitwise cover of the uncompressed valid words gives an index for every
actual free set of the specified cardinality. -/
theorem represents {s : Nat → Bool} {n k : Nat} (tree : Catalogue)
    (cover : validMasks n k &&& tree.raw 0 = validMasks n k)
    (hf : Free s n) (number : count s 0 n = k) :
    ∃ i < tree.size, tree.entry i = mask s 0 n := by
  have included := congrArg (fun t : Nat => t.testBit (mask s 0 n)) cover
  have hit := valid_member hf number
  simp only [Nat.testBit_and, hit, Bool.true_and] at included
  simpa only [Nat.zero_add] using tree.raw_sound 0 (mask s 0 n) included

end Catalogue
end Erdos142Interval90.TruthColumns
