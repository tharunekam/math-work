import TruthSelections

namespace Erdos142Interval90.SupersetPlanes
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.TruthColumns

/-- Expand one truth plane along coordinate j of its physical word index. -/
def grow (width j plane : Nat) : Nat :=
  plane ||| ((plane <<< 2^j) &&& column width j)

def closure (width source : Nat) : Nat → Nat
  | 0 => source
  | j+1 => grow width j (closure width source j)

private theorem mask_congr (s t : Nat → Bool) (a n : Nat)
    (same : ∀ i < n, s (a+i) = t (a+i)) : mask s a n = mask t a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have h := same 0 (by omega)
    simp only [Nat.add_zero] at h
    have tail := ih (a+1) (fun i hi => by
      simpa only [Nat.add_assoc] using same (1+i) (by omega))
    simp only [mask,h,tail]

private theorem mask_insert (s t : Nat → Bool) (a n j : Nat) (room : j < n)
    (same : ∀ i < n, i ≠ j → s (a+i) = t (a+i))
    (off : s (a+j) = false) (on : t (a+j) = true) :
    mask t a n = mask s a n + 2^j := by
  induction n generalizing a j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero] at off on
      have tail := mask_congr s t (a+1) n (fun i hi => by
        simpa only [Nat.add_assoc] using same (1+i) (by omega) (by omega))
      simp [mask,off,on,tail,Nat.add_comm]
    | succ j =>
      have first := same 0 (by omega) (by omega)
      simp only [Nat.add_zero] at first
      have plus (i : Nat) : a+1+i=a+(i+1) := by omega
      have step := ih (a+1) j (by omega) (fun i hi different => by
        simpa only [plus] using same (i+1) (by omega) (by omega))
        (by simpa only [plus] using off) (by simpa only [plus] using on)
      rw [mask,mask,first,step,Nat.pow_succ]
      omega

/-- First k sites of the support, remaining sites of the original witness. -/
private def mix (s : Nat → Bool) (m k i : Nat) : Bool := if i < k then m.testBit i else s i

private theorem partial_hit {s : Nat → Bool} (n m source : Nat)
    (supported : ∀ i < n, s i = true → m.testBit i = true)
    (initial : source.testBit (mask s 0 n) = true) (k : Nat) (room : k ≤ n) :
    (closure n source k).testBit (mask (mix s m k) 0 n) = true := by
  induction k with
  | zero => simpa [closure,mix] using initial
  | succ k ih =>
    have step : k < n := by omega
    have old := ih (by omega)
    have other (i : Nat) (ne : i ≠ k) :
        mix s m k i = mix s m (k+1) i := by
      by_cases lo : i < k
      · simp [mix,lo,show i<k+1 by omega]
      · simp [mix,lo,show ¬i<k+1 by omega]
    simp only [closure,grow,Nat.testBit_or,Bool.or_eq_true]
    by_cases equal : s k = m.testBit k
    · left
      have agrees : mix s m k = mix s m (k+1) := by
        funext i
        by_cases e : i=k
        · subst i
          simpa [mix] using equal
        · exact other i e
      simpa only [agrees] using old
    · right
      have off : s k = false := by
        cases h : s k
        · rfl
        · exact False.elim (equal (h.trans (supported k step h).symm))
      have on : m.testBit k = true := by
        cases h : m.testBit k
        · exact False.elim (equal (off.trans h.symm))
        · rfl
      let a := mask (mix s m k) 0 n
      let b := mask (mix s m (k+1)) 0 n
      have raised : b = a + 2^k := mask_insert _ _ 0 n k step
        (fun i _ ne => by simpa only [Nat.zero_add] using other i ne)
        (by simpa [mix] using off) (by simpa [mix] using on)
      have digit : b.testBit k = true := by
        rw [show b = mask (mix s m (k+1)) 0 n from rfl,mask_testBit _ _ _ _ step]
        simp [mix,on]
      change ((closure n source k <<< 2^k) &&& column n k).testBit b = true
      rw [Nat.testBit_and,Bool.and_eq_true]
      constructor
      · rw [Nat.testBit_shiftLeft,raised]
        simpa only [Nat.add_sub_cancel,show decide (a+2^k ≥ 2^k)=true from
          decide_eq_true (by omega),Bool.true_and] using old
      · rw [column_get n k b step (mask_bounded _ _ _)]
        exact digit

/-- Every physical witness also occurs at its allowed support after the n closure sweeps. -/
theorem closure_contains {s : Nat → Bool} (n m source : Nat) (within : m < 2^n)
    (supported : ∀ i < n, s i = true → m.testBit i = true)
    (initial : source.testBit (mask s 0 n) = true) :
    (closure n source n).testBit m = true := by
  have result := partial_hit n m source supported initial n (by omega)
  have exactMask : mask (mix s m n) 0 n = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases small : i < n
    · rw [mask_testBit _ _ _ _ small]
      simp [mix,small]
    · have le : 2^n ≤ 2^i := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (mask_bounded _ _ _) le),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le within le)]
  simpa only [exactMask] using result

def rankPlane (n k : Nat) := closure n (validMasks n k) n

theorem rank_contains {s : Nat → Bool} (n m k : Nat) (within : m < 2^n)
    (free : Free s n) (size : count s 0 n = k)
    (supported : ∀ i < n, s i = true → m.testBit i = true) :
    (rankPlane n k).testBit m = true :=
  closure_contains n m _ within supported (valid_member free size)

end Erdos142Interval90.SupersetPlanes
