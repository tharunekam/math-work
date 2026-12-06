import UnitCover
import WindowBound90

namespace Erdos142Interval90.UnitCover
open FourTermInterval

private theorem count_same_on {s t : Nat → Bool} (i n : Nat)
    (same : ∀ j, i ≤ j → j < i+n → s j = t j) : count s i n = count t i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [count]
    rw [same i (by omega) (by omega), ih (i+1) (fun j lo hi => same j (by omega) (by omega))]

/-- A physical proof at a sparse lower-half mask bounds the upper half of every
free selection retaining those lower-half points. -/
theorem suffix_of_positive {m b : Nat}
    (cert : Upper (initial m) (absent m) (count m.testBit 0 45 + b))
    {s : Nat → Bool} (free : Free s 90)
    (retain : ∀ i < 45, m.testBit i = true → s i = true) : count s 45 45 ≤ b := by
  let v (i : Nat) := if i < 45 then m.testBit i else s i
  have chosen_sub (i : Nat) (h : v i = true) : s i = true := by
    by_cases lo : i < 45
    · exact retain i lo (by simpa only [v,if_pos lo] using h)
    · simpa only [v,if_neg lo] using h
  have vf : Free v 90 := by
    intro a d hd within p q r t
    exact free a d hd within (chosen_sub _ p) (chosen_sub _ q) (chosen_sub _ r) (chosen_sub _ t)
  have positive (i : Nat) (_ : i < 90) (h : (initial m).testBit i = true) : v i = true := by
    simp only [initial,Nat.testBit_and,Nat.testBit_two_pow_sub_one,Bool.and_eq_true_iff,
      decide_eq_true_eq] at h
    simpa only [v,if_pos h.2] using h.1
  have negative (i : Nat) (_ : i < 90) (h : (absent m).testBit i = true) : v i = false := by
    by_cases lo : i < 45
    · cases q : m.testBit i with
      | false => simp only [v,if_pos lo,q]
      | true =>
        simp only [absent,initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
        simp [lo,q] at h
    · simp only [absent,initial,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_two_pow_sub_one] at h
      simp [lo] at h
  have bound := cert v vf positive negative
  have left : count v 0 45 = count m.testBit 0 45 :=
    count_same_on 0 45 (fun j _ hi => by simp only [v,if_pos (by omega : j<45)])
  have right : count v 45 45 = count s 45 45 :=
    count_same_on 45 45 (fun j lo _ => by simp only [v,if_neg (by omega : ¬ j<45)])
  have both : count v 0 90 = count v 0 45 + count v 45 45 := count_append v 0 45 45
  omega

theorem total_of_positive {m b k : Nat}
    (cert : Upper (initial m) (absent m) (count m.testBit 0 45+b))
    {s : Nat → Bool} (free : Free s 90)
    (retain : ∀ i < 45, m.testBit i = true → s i = true)
    (small : count s 0 45 ≤ k) : count s 0 90 ≤ k+b := by
  have suffix := suffix_of_positive cert free retain
  have both : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

def SuffixCase (a : Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 90 → (∀ i < 45, a.testBit i = true → s i = true) → count s 45 45 ≤ 19

def SuffixBank (words : List Nat) : Prop := ∀ a ∈ words, SuffixCase a

theorem bank_nil : SuffixBank [] := by
  intro a h
  exact (List.not_mem_nil h).elim

theorem bank_cons {a : Nat} {as : List Nat} (one : SuffixCase a) (more : SuffixBank as) :
    SuffixBank (a::as) := by
  intro x hx s free retain
  rcases List.mem_cons.mp hx with h | h
  · subst x
    exact one free retain
  · exact more x h free retain

theorem bank_append {xs ys : List Nat} (left : SuffixBank xs) (right : SuffixBank ys) :
    SuffixBank (xs++ys) := by
  intro x hx s free retain
  rcases List.mem_append.mp hx with h | h
  · exact left x h free retain
  · exact right x h free retain

def ForMasks (ms : List Nat) : Prop :=
  ∀ {s : Nat → Bool}, Free s 90 → FourTermInterval.Extrema.mask s 0 45 ∈ ms →
    count s 0 90 ≤ 40

def acceptsWord (a m : Nat) : Bool := decide (m &&& a = a ∧ count m.testBit 0 45 = 21)

theorem for_masks_of_anchor {a : Nat} {ms : List Nat} (one : SuffixCase a)
    (checked : ms.all (acceptsWord a) = true) : ForMasks ms := by
  intro s free member
  let m := FourTermInterval.Extrema.mask s 0 45
  have good : acceptsWord a m = true := List.all_eq_true.mp checked m member
  have pair : m &&& a = a ∧ count m.testBit 0 45 = 21 := of_decide_eq_true good
  have same (i : Nat) (hi : i<45) : m.testBit i = s i := by
    simpa only [m,Nat.zero_add] using FourTermInterval.Extrema.mask_testBit s 0 45 i hi
  have retain (i : Nat) (hi : i<45) (ha : a.testBit i = true) : s i = true := by
    have eql := congrArg (fun n : Nat => n.testBit i) pair.1
    change (m &&& a).testBit i = a.testBit i at eql
    rw [Nat.testBit_and,ha,Bool.and_true] at eql
    exact (same i hi).symm.trans eql
  have upper := one free retain
  have left : count m.testBit 0 45 = count s 0 45 :=
    count_same_on 0 45 (fun j _ hi => same j (by omega))
  have both : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  omega

theorem for_masks_append {xs ys : List Nat} (left : ForMasks xs) (right : ForMasks ys) :
    ForMasks (xs++ys) := by
  intro s free member
  rcases List.mem_append.mp member with h | h
  · exact left free h
  · exact right free h

end Erdos142Interval90.UnitCover
