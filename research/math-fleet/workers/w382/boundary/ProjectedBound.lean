import BoundarySites
import ForwardCappedSearch
import WindowBound90

namespace Erdos142Interval90.Boundary.ProjectedBound
open FourTermInterval FourTermInterval.Capped FourTermInterval.Extrema

def excluded (a : Nat) := (2^22-1) ^^^ (a % 2^22)

def Upper (a b : Nat) : Prop := ∀ u : Nat → Bool, Free u 45 →
  (∀ i < 22, u i = true → a.testBit i = true) → count u 0 45 ≤ b

theorem excluded_absent {u : Nat → Bool} {a : Nat}
    (supported : ∀ i < 22, u i = true → a.testBit i = true) :
    ∀ i, (excluded a).testBit i = true → u i = false := by
  intro i bit
  apply Bool.eq_false_iff.mpr
  intro chosen
  by_cases early : i < 22
  · have permitted := supported i early chosen
    simp [excluded,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,
      early,permitted] at bit
  · simp [excluded,Nat.testBit_xor,Nat.testBit_two_pow_sub_one,Nat.testBit_mod_two_pow,early] at bit

theorem from_rejection {cs : List Nat} {a b : Nat} (known : CapsValid cs)
    (table : Nat → List (ForwardCapped.Rule 45))
    (rejected : ForwardCapped.search (bound cs) table 45 0 0 (excluded a) (b+1) = false) :
    Upper a b := by
  intro u free supported
  apply Nat.le_of_not_lt
  intro many
  have found := ForwardCapped.complete table free (bound_sound known free)
    45 0 0 (excluded a) (b+1) (by decide) (by simp) (excluded_absent supported) (by omega)
  rw [rejected] at found
  contradiction

theorem transfer {s : Nat → Bool} {a b : Nat} (free : Free s 90) (upper : Upper a b)
    (included : allowed (mask s 0 45) &&& a = allowed (mask s 0 45)) :
    count s 0 90 ≤ count s 0 45 + b := by
  let u := fun i => s (45+i)
  have ok : Free u 45 := free_translate free (by decide : 45+45≤90)
  have supporting (i : Nat) (inside : i < 22) (on : u i = true) : a.testBit i = true := by
    have actual := allowed_at free inside on
    have bits := congrArg (fun m : Nat => m.testBit i) included
    change (allowed (mask s 0 45) &&& a).testBit i = (allowed (mask s 0 45)).testBit i at bits
    simpa only [Nat.testBit_and,actual,Bool.true_and] using bits
  have right := upper u ok supporting
  have same : count u 0 45 = count s 45 45 := by simp only [u,count_translate,Nat.add_zero]
  have whole : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

end Erdos142Interval90.Boundary.ProjectedBound
