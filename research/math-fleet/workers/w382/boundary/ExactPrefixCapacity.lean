import GroupedMask
import IntervalPartition

namespace Erdos142Interval90.Boundary.ExactPrefix
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema FourTermInterval.GroupedMask

def availability (left : Nat) := allowed left ||| ((2^23-1) <<< 22)

theorem early_available {s : Nat → Bool} (free : Free s 90) {i : Nat} (small : i < 45)
    (chosen : s (45+i) = true) : (availability (mask s 0 45)).testBit i = true := by
  simp only [availability,Nat.testBit_or,Bool.or_eq_true_iff]
  by_cases early : i < 22
  · exact Or.inl (allowed_at free early chosen)
  · right
    simp only [Nat.testBit_shiftLeft,Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq]
    omega

theorem upper {s : Nat → Bool} {cs : List Nat} {leftPrice tailPrice cut : Nat}
    (known : CapsValid cs) (free : Free s 90) (within : cut ≤ 45)
    (early : Local 45 (block (availability (mask s 0 45)) 0 cut) leftPrice)
    (later : leftPrice + bound cs (45-cut) ≤ tailPrice) :
    count s 0 90 ≤ count s 0 45 + tailPrice := by
  let t := fun j => s (45+j)
  have front : Free t 45 := free_translate free (by decide : 45+45≤90)
  have first : count t 0 cut ≤ leftPrice :=
    block_of_local (word:=availability (mask s 0 45)) early front (by omega) within
      (fun i _ hi on => early_available free (by omega) on)
  have last := bound_sound known front cut (45-cut) (by omega)
  have sums := count_append t 0 cut (45-cut)
  rw [show cut+(45-cut)=45 by omega,Nat.zero_add] at sums
  have right : count t 0 45 = count s 45 45 := by simp only [t,count_translate,Nat.add_zero]
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.Boundary.ExactPrefix
