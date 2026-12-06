import ImplicitMatrix
import PackedFree

namespace Erdos142Interval90.CrossingMatrix
open FourTermInterval FourTermInterval.Extrema Erdos142Interval90.TruthColumns

/-- Points present in every remaining physical word, shifted into the original
90-site board along with the chosen left points. -/
def shared (e : Encoding) (candidates prior : Nat) :=
  append prior (mask (fun j => decide (candidates &&& e.column j = candidates)) 0 45) 45

theorem shared_sound {e : Encoding} {s : Nat → Bool} {candidates prior index : Nat}
    (live : candidates.testBit index = true)
    (cols : ∀ j < 45, (e.column j).testBit index = s (45+j))
    (picked : ∀ i, prior.testBit i = true → s i = true) :
    ∀ i, (shared e candidates prior).testBit i = true → i < 90 ∧ s i = true := by
  intro i hit
  rw [shared,append_get] at hit
  by_cases early : i < 45
  · exact ⟨by omega, picked i (by simpa only [if_pos early] using hit)⟩
  · simp only [if_neg early] at hit
    let f : Nat → Bool := fun j => decide (candidates &&& e.column j = candidates)
    change (mask f 0 45).testBit (i-45) = true at hit
    have inside : i-45 < 45 := by
      apply Nat.lt_of_not_ge
      intro outside
      have a := Nat.ge_two_pow_of_testBit hit
      have b := Nat.pow_le_pow_right Nat.zero_lt_two (show 45 ≤ i-45 by omega)
      have c := mask_bounded f 0 45
      omega
    rw [mask_testBit f 0 45 _ inside,Nat.zero_add] at hit
    have h : candidates &&& e.column (i-45) = candidates := of_decide_eq_true hit
    have atIndex := congrArg (fun u : Nat => u.testBit index) h
    simp only [Nat.testBit_and,live,Bool.true_and] at atIndex
    have actual := (cols (i-45) inside).symm.trans atIndex
    exact ⟨by omega, by simpa only [show 45+(i-45)=i by omega] using actual⟩

def implied (known d : Nat) :=
  ((known >>> d) &&& (known >>> (2*d))) &&& (known >>> (3*d))

def unavailable (known : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => unavailable known k ||| implied known (k+1)

theorem unavailable_sound {s : Nat → Bool} (free : Free s 90) (known : Nat)
    (present : ∀ i, known.testBit i = true → i < 90 ∧ s i = true) (k i : Nat)
    (hit : (unavailable known k).testBit i = true) : s i = false := by
  induction k with
  | zero => simp [unavailable] at hit
  | succ k ih =>
    rw [unavailable,Nat.testBit_or,Bool.or_eq_true] at hit
    rcases hit with prev | here
    · exact ih prev
    · simp only [implied,Nat.testBit_and,Bool.and_eq_true,PackedFree.shift_at] at here
      obtain ⟨⟨h1,h2⟩,h3⟩ := here
      have p1 := present _ h1
      have p2 := present _ h2
      have p3 := present _ h3
      exact Bool.eq_false_iff.mpr (fun on => free i (k+1) (by omega) p3.1 on p1.2 p2.2 p3.2)

def strengthen (e : Encoding) (prior banned candidates : Nat) :=
  banned ||| unavailable (shared e candidates prior) 29

theorem strengthen_sound {e : Encoding} {s : Nat → Bool} (free : Free s 90)
    {prior banned candidates index : Nat} (live : candidates.testBit index = true)
    (cols : ∀ j < 45, (e.column j).testBit index = s (45+j))
    (picked : ∀ i, prior.testBit i = true → s i = true)
    (omitted : ∀ i, banned.testBit i = true → s i = false) :
    ∀ i, (strengthen e prior banned candidates).testBit i = true → s i = false := by
  intro i hit
  rw [strengthen,Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with prev | newer
  · exact omitted i prev
  · exact unavailable_sound free _ (shared_sound live cols picked) 29 i newer

end Erdos142Interval90.CrossingMatrix
