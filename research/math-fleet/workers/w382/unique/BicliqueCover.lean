import Extrema

namespace Erdos142Interval90.BicliqueCover

open FourTermInterval FourTermInterval.Extrema

/-- All selected coordinates in this interval occur in the allowed bit mask. -/
def Contained (width word : Nat) (s : Nat → Bool) : Prop :=
  ∀ j, j < width → s j = true → word.testBit j = true

/-- A sound upper bound for every four-term-progression-free subset of each allowed mask. -/
def SoundCaps (width : Nat) (cap : Nat → Nat) : Prop :=
  ∀ (m : Nat) (s : Nat → Bool), Free s width → Contained width m s → count s 0 width ≤ cap m

/-- Intersect precisely the neighborhoods of the selected left points. -/
def common (chosen : Nat → Bool) (neighbors : Nat → Nat) (full : Nat) : List Nat → Nat
  | [] => full
  | i :: xs =>
      if chosen i then common chosen neighbors full xs &&& neighbors i
      else common chosen neighbors full xs

private theorem common_bit (chosen : Nat → Bool) (neighbors : Nat → Nat) (full j : Nat)
    (xs : List Nat) : (common chosen neighbors full xs).testBit j = true ↔
    full.testBit j = true ∧ ∀ i ∈ xs, chosen i = true → (neighbors i).testBit j = true := by
  induction xs with
  | nil => simp [common]
  | cons i xs ih =>
    cases choice : chosen i <;>
      simp [common, choice, Nat.testBit_and, Bool.and_eq_true, ih, and_left_comm, and_comm]

private theorem family_contains (chosen : Nat → Bool) (neighbors : Nat → Nat) (full : Nat)
    (family : Nat → Prop) (base : family full) (xs : List Nat)
    (closed : ∀ i ∈ xs, ∀ m, family m → family (m &&& neighbors i)) :
    family (common chosen neighbors full xs) := by
  induction xs with
  | nil => exact base
  | cons i xs ih =>
    have tail := ih (fun j hj m hm => closed j (List.mem_cons_of_mem i hj) m hm)
    cases choice : chosen i with
    | false => simpa only [common, choice, Bool.false_eq_true, if_false] using tail
    | true => simpa only [common, choice, if_true] using
        closed i (by simp) (common chosen neighbors full xs) tail

/-- The left points compatible with every allowed right point. -/
def leftMask (widthL widthR : Nat) (neighbors : Nat → Nat) (m : Nat) : Nat :=
  mask (fun i => (List.range widthR).all (fun j => !(m.testBit j) || (neighbors i).testBit j)) 0 widthL

/-- Every compatible selected pair is contained in a maximal compatible pair from the checked family. -/
theorem exists_cover {widthL widthR full : Nat} {neighbors : Nat → Nat}
    {left right : Nat → Bool}
    (compatible : ∀ i, i < widthL → ∀ j, j < widthR →
      left i = true → right j = true → (neighbors i).testBit j = true)
    (wide : ∀ j, j < widthR → full.testBit j = true)
    {family : Nat → Prop} (base : family full)
    (closed : ∀ i, i < widthL → ∀ m, family m → family (m &&& neighbors i)) :
    ∃ m, family m ∧ Contained widthL (leftMask widthL widthR neighbors m) left ∧ Contained widthR m right := by
  let xs := List.range widthL
  let m := common left neighbors full xs
  have hm : family m := family_contains left neighbors full family base xs
    (fun i hi => closed i (List.mem_range.mp hi))
  have describes (j : Nat) : m.testBit j = true ↔
      full.testBit j = true ∧ ∀ i ∈ xs, left i = true → (neighbors i).testBit j = true :=
    common_bit left neighbors full j xs
  have rightIn : Contained widthR m right := by
    intro j hj picked
    exact (describes j).2 ⟨wide j hj, fun i hi selected => compatible i (List.mem_range.mp hi) j hj selected picked⟩
  have leftIn : Contained widthL (leftMask widthL widthR neighbors m) left := by
    intro i hi chosen
    unfold leftMask
    rw [mask_testBit _ 0 widthL i hi, Nat.zero_add]
    apply List.all_eq_true.mpr
    intro j _
    cases present : m.testBit j with
    | false => simp
    | true =>
      have neighbor := ((describes j).1 present).2 i (List.mem_range.mpr hi) chosen
      simp [neighbor]
  exact ⟨m, hm, leftIn, rightIn⟩

/-- Every compatible pair lies in a closed neighborhood pair, so upper bounds for those pairs suffice. -/
theorem upper_of_bicliques {widthL widthR b full : Nat} {neighbors capL capR : Nat → Nat}
    {left right : Nat → Bool} (freeL : Free left widthL) (freeR : Free right widthR)
    (compatible : ∀ i, i < widthL → ∀ j, j < widthR →
      left i = true → right j = true → (neighbors i).testBit j = true)
    (wide : ∀ j, j < widthR → full.testBit j = true)
    {family : Nat → Prop} (base : family full)
    (closed : ∀ i, i < widthL → ∀ m, family m → family (m &&& neighbors i))
    (soundL : SoundCaps widthL capL) (soundR : SoundCaps widthR capR)
    (checked : ∀ m, family m → capL (leftMask widthL widthR neighbors m) + capR m ≤ b) :
    count left 0 widthL + count right 0 widthR ≤ b := by
  obtain ⟨m, hm, leftIn, rightIn⟩ := exists_cover compatible wide base closed
  exact Nat.le_trans (Nat.add_le_add (soundL _ _ freeL leftIn) (soundR _ _ freeR rightIn)) (checked m hm)

/-- A few residual pairs may use an additional original progression after the separate quarter bounds. -/
theorem upper_with_exceptions {widthL widthR b full : Nat} {neighbors capL capR : Nat → Nat}
    {left right : Nat → Bool} (freeL : Free left widthL) (freeR : Free right widthR)
    (compatible : ∀ i, i < widthL → ∀ j, j < widthR →
      left i = true → right j = true → (neighbors i).testBit j = true)
    (wide : ∀ j, j < widthR → full.testBit j = true)
    {family : Nat → Prop} (base : family full)
    (closed : ∀ i, i < widthL → ∀ m, family m → family (m &&& neighbors i))
    (soundL : SoundCaps widthL capL) (soundR : SoundCaps widthR capR)
    {exceptional : Nat → Prop}
    (checked : ∀ m, family m → capL (leftMask widthL widthR neighbors m) + capR m ≤ b ∨ exceptional m)
    (extra : ∀ m, exceptional m → Contained widthL (leftMask widthL widthR neighbors m) left →
      Contained widthR m right → count left 0 widthL + count right 0 widthR ≤ b) :
    count left 0 widthL + count right 0 widthR ≤ b := by
  obtain ⟨m, hm, leftIn, rightIn⟩ := exists_cover compatible wide base closed
  rcases checked m hm with cap | exception
  · exact Nat.le_trans (Nat.add_le_add (soundL _ _ freeL leftIn) (soundR _ _ freeR rightIn)) cap
  · exact extra m exception leftIn rightIn

#print axioms exists_cover
#print axioms upper_of_bicliques
#print axioms upper_with_exceptions

end Erdos142Interval90.BicliqueCover
