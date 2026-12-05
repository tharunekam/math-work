import UniqueCases24
import DigitCover
import Dual32
import SuffixSearch
import FullPatterns
import WindowBound90

namespace FourTermInterval.DensitySweep.ExactExtrema24
open Extrema AffineCover

abbrev Outcome (s : Nat → Bool) :=
  count s 0 45 ≤ 23 ∨ mask s 0 45=31804531573431 ∨ mask s 0 45=32608170874599

abbrev Branch (yes no : List Nat) :=
  ∀ s : Nat → Bool, Free s 45 → (∀ i∈yes,s i=true) → (∀ i∈no,s i=false) → Outcome s

theorem standard {yes no d z} (ws : DigitCover.Weighted 45 bankWith32)
    (h : DigitCover.checkPacked 23 d z ws yes no=true) : Branch yes no :=
  fun s hf hy hn => Or.inl (DigitCover.checked ws h (bankWith32_sound (fun _ => Dual32.upperBound)) s hf hy hn)

theorem exceptional0 {yes no} (h : UniqueCompletion.support0.all yes.contains = true) : Branch yes no := by
  intro s hf hy hn
  by_cases small : count s 0 45 ≤ 23
  · exact Or.inl small
  exact Or.inr (Or.inl (UniqueCompletion.unique0 hf
    (fun i hi => hy i (List.contains_iff_mem.mp (List.all_eq_true.mp h i hi))) (by omega)))

theorem exceptional1 {yes no} (h : UniqueCompletion.support1.all yes.contains = true) : Branch yes no := by
  intro s hf hy hn
  by_cases small : count s 0 45 ≤ 23
  · exact Or.inl small
  exact Or.inr (Or.inr (UniqueCompletion.unique1 hf
    (fun i hi => hy i (List.contains_iff_mem.mp (List.all_eq_true.mp h i hi))) (by omega)))

theorem split {yes no} (i : Nat) (on : Branch (i::yes) no) (off : Branch yes (i::no)) :
    Branch yes no := by
  intro s hf hy hn
  cases h : s i with
  | true => exact on s hf (by simpa [h] using hy) hn
  | false => exact off s hf hy (by simpa [h] using hn)

private theorem count_by_mask {s : Nat → Bool} {m : Nat} (h : mask s 0 45=m) :
    count s 0 45=count m.testBit 0 45 := by
  rw [← count_range,← count_range]
  apply List.countP_congr
  intro i hi
  have bits := mask_testBit s 0 45 i (by simpa using hi)
  rw [h] at bits
  simp only [Nat.zero_add] at bits
  rw [bits]

theorem width45 (classification : Branch [] []) {s : Nat → Bool} (hf : Free s 45) :
    count s 0 45 ≤ 24 := by
  rcases classification s hf (by simp) (by simp) with h | h | h
  · omega
  · rw [count_by_mask h]; decide +kernel
  · rw [count_by_mask h]; decide +kernel

theorem density24 (classification : Branch [] []) {s : Nat → Bool} (free : Free s 90)
    (size : count s 0 45=24) : count s 45 45 ≤ 16 := by
  have first : Free s 45 := by
    intro a d hd hend; exact free a d hd (by omega)
  have sum := count_append s 0 45 45
  change count s 0 90 = count s 0 45 + count s 45 45 at sum
  rcases classification s first (by simp) (by simp) with h | h | h
  · omega
  · have := Half24.fullPattern0 free h; omega
  · have := Half24.fullPattern1 free h; omega

#print axioms width45
#print axioms density24
end FourTermInterval.DensitySweep.ExactExtrema24
