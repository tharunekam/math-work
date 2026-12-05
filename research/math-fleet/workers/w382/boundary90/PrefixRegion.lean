import WideBase
import IntervalMonotone

namespace Erdos142Interval90.PrefixRegion
open FourTermInterval FourTermInterval.Endpoint FourTermInterval.Extrema
open Erdos142Interval90.Orientation Erdos142Interval90.Wide

private theorem mask_join (s : Nat → Bool) (i a b : Nat) :
    mask s i (a+b) = mask s i a + 2^a * mask s (i+a) b := by
  induction a generalizing i with
  | zero => simp [mask]
  | succ a ih =>
    simp only [Nat.succ_add,mask,ih,Nat.mul_add,Nat.pow_succ,
      show i+1+a = i+(a+1) by omega]
    ac_rfl

private theorem count_join (s : Nat → Bool) (i a b : Nat) :
    count s i (a+b) = count s i a + count s (i+a) b := by
  induction b with
  | zero => simp [count]
  | succ b ih =>
    rw [Nat.add_succ,count_snoc,ih,count_snoc,Nat.add_assoc i a b,Nat.add_assoc]

def PrefixBound (depth code : Nat) : Prop :=
  ∀ s : Nat → Bool, Free s 90 → mask s 0 depth = code → 21 ≤ count s 0 45 → count s 0 90 ≤ 40

theorem from_safe {depth remaining size code need : Nat} {prior : List Nat}
    (length_eq : depth+remaining=45)
    (mass : count code.testBit 0 depth = size) (enough : need ≤ 21-size)
    (sites : prior.all (fun i => decide (i < depth) && code.testBit i) = true)
    (cert : Safe 45 remaining depth prior code need) : PrefixBound depth code := by
  intro s free matched large
  have flags (i : Nat) (inside : i < depth) : s i = code.testBit i := by
    have bit := mask_testBit s 0 depth i inside
    rw [matched,Nat.zero_add] at bit
    exact bit.symm
  have fixed : count s 0 depth = size := by
    rw [←mass]
    apply count_agree
    intro i _ hi
    exact flags i (by omega)
  have sum := count_join s 0 depth remaining
  rw [length_eq,Nat.zero_add] at sum
  apply cert s free
  · intro i member
    obtain ⟨small,chosen⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp sites i member)
    exact (flags i (of_decide_eq_true small)).trans chosen
  · omega
  · have join := mask_join s 0 depth remaining
    rw [length_eq,matched,Nat.zero_add] at join
    exact join

theorem two_ends {d₁ d₂ c₁ c₂ : Nat} (front : PrefixBound d₁ c₁) (back : PrefixBound d₂ c₂)
    {s : Nat → Bool} (free : Free s 90) (left : mask s 0 d₁ = c₁)
    (right : mask (reflect 90 s) 0 d₂ = c₂) : count s 0 90 ≤ 40 := by
  apply Nat.le_of_not_lt
  intro large
  by_cases dense : 21 ≤ count s 0 45
  · exact (Nat.not_le_of_lt large) (front s free left dense)
  · have sum := count_join s 0 45 45
    change count s 0 90 = count s 0 45 + count s 45 45 at sum
    have flip := count_reflect s 90 0 45 (by decide)
    have whole := count_reflect s 90 0 90 (by decide)
    change count (reflect 90 s) 0 45 = count s 45 45 at flip
    change count (reflect 90 s) 0 90 = count s 0 90 at whole
    have bound := back (reflect 90 s) (free_reflect free) right (by omega)
    omega

#print axioms from_safe
#print axioms two_ends
end Erdos142Interval90.PrefixRegion
