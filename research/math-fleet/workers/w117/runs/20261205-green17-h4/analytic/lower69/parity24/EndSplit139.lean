import End37
import Affine138
import Qualified139

/-! Split an entire 139-term sparse coloring into its eight-red long intervals or two classified ends. -/
namespace Green17End37
open Green17Prefix204 Green17Prefix138 Green17Tight139

def EndPair (f : Nat → Bool) (s : Nat) : Prop :=
  ∃ a b : Nat, Sites a b ∧ ∀ i : Nat, i<37 → (f (s+i)=true ↔ i=a ∨ i=b)

theorem interval_pair (f : Nat → Bool) (m : Original f) (s : Nat)
    (fit : s+37≤139) (cap : count f s 37≤2) : EndPair f s := by
  let g := fun i => f (s+i)
  have hit : Hit g := by
    intro u d hd lim
    obtain ⟨k,hk,red⟩ := m.hit (s+u) d hd (by omega)
    exact ⟨k,hk,by simpa only [g,Nat.add_assoc] using red⟩
  have small : count g 0 37≤2 := by simpa only [g,translated,Nat.add_zero] using cap
  exact shape g hit small

theorem sparse_cases (f : Nat → Bool) (m : Original f) (cap : count f 0 139≤11) :
    count f 0 102=8 ∨ count f 37 102=8 ∨ (EndPair f 0 ∧ EndPair f 102) := by
  have a := Green17Affine138.eight f m.free m.hit 0 (by decide)
  have b := Green17Affine138.eight f m.free m.hit 37 (by decide)
  by_cases left8 : count f 0 102=8
  · exact Or.inl left8
  by_cases right8 : count f 37 102=8
  · exact Or.inr (Or.inl right8)
  have lo := count_join f 0 37 102
  have hi := count_join f 0 102 37
  simp only [Nat.zero_add,Nat.reduceAdd] at lo hi
  exact Or.inr (Or.inr ⟨interval_pair f m 0 (by decide) (by omega),
    interval_pair f m 102 (by decide) (by omega)⟩)

theorem early_pairs : (pairs.filter fun q => decide (q.1≤8)).length=12 := by decide +kernel

#print axioms interval_pair
#print axioms sparse_cases
#print axioms early_pairs
end Green17End37
