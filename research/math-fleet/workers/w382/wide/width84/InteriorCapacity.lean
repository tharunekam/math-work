import Extrema
import MaskCapacity
import BitPropagation

namespace Erdos142Interval90.InteriorCapacity
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.BitPropagation

def Capacity (cap : Nat → Nat) : Prop :=
  ∀ word, word < 2^20 → ∀ f : Nat → Bool, Free f 20 →
    (∀ j < 20, f j = true → word.testBit j = true) → count f 0 20 ≤ cap word

theorem of_checked {cap reason : Nat → Nat}
    (cert : ∀ w, w < 2^20 → MaskCapacity.valid 20 cap reason w = true) : Capacity cap :=
  fun w small f free support => MaskCapacity.sound cert w small f free support

private theorem mask_bound (s : Nat → Bool) (a n : Nat) : mask s a n < 2^n := by
  induction n generalizing a with
  | zero => decide
  | succ n ih =>
    have h := ih (a+1)
    rw [mask, Nat.pow_succ]
    split <;> omega

theorem sum_blocks (s : Nat → Bool) (a m n : Nat) :
    count s a (m+n) = count s a m + count s (a+m) n := by
  induction m generalizing a with
  | zero => simp [count]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [count]
    rw [ih (a+1), show a+1+m=a+(m+1) by omega]
    omega

private theorem count_agree {f g : Nat → Bool} (a n : Nat)
    (agree : ∀ i, a ≤ i → i < a+n → f i = g i) : count f a n = count g a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [count, agree a (by omega) (by omega)]
    rw [ih (a+1) (fun j lower upper => agree j (by omega) (by omega))]

def clip (s : Nat → Bool) (a m j : Nat) : Bool := decide (j < m) && s (a+j)

theorem count_clip (s : Nat → Bool) (a m : Nat) (small : m ≤ 20) :
    count (clip s a m) 0 20 = count s a m := by
  have parts := sum_blocks (clip s a m) 0 m (20-m)
  rw [show m+(20-m)=20 by omega, Nat.zero_add] at parts
  have first : count (clip s a m) 0 m = count (fun j => s (a+j)) 0 m := by
    apply count_agree
    intro i _ h
    simp [clip, show i < m by omega]
  have rest : count (clip s a m) m (20-m) = 0 := by
    have empty := count_agree (f := clip s a m) (g := fun _ => false) m (20-m)
      (fun i lo _ => by simp [clip, show ¬i<m by omega])
    have zero (k start : Nat) : count (fun _ => false) start k = 0 := by
      induction k generalizing start with
      | zero => rfl
      | succ k ih => simp [count, ih]
    exact empty.trans (zero _ _)
  simpa only [first, rest, count_translate, Nat.add_zero] using parts

private theorem clip_free {s : Nat → Bool} {n a m : Nat} (free : Free s n)
    (fits : a+m ≤ n) : Free (clip s a m) 20 := by
  intro i d positive _ a0 a1 a2 a3
  simp only [clip, Bool.and_eq_true, decide_eq_true_eq] at a0 a1 a2 a3
  exact free (a+i) d positive (by omega) a0.2 (by simpa [Nat.add_assoc] using a1.2)
    (by simpa [Nat.add_assoc] using a2.2) (by simpa [Nat.add_assoc] using a3.2)

def localMask (pool a m : Nat) : Nat := mask (clip pool.testBit a m) 0 20

theorem projected {s : Nat → Bool} {n pool a m : Nat} {cap : Nat → Nat}
    (certificate : Capacity cap) (free : Free s n) (supported : Supports s n pool)
    (fits : a+m ≤ n) (small : m ≤ 20) : count s a m ≤ cap (localMask pool a m) := by
  rw [← count_clip s a m small]
  apply certificate _ (mask_bound _ 0 20) _ (clip_free free fits)
  intro j hj selected
  have h := Bool.and_eq_true.mp selected
  have inside : j < m := of_decide_eq_true h.1
  unfold localMask
  rw [mask_testBit _ 0 20 j hj, Nat.zero_add]
  simp [clip, inside, supported (a+j) (by omega) h.2]

private theorem count_partition (s p : Nat → Bool) (a m : Nat) :
    count s a m = count (fun j => s j && p j) a m +
      count (fun j => s j && !p j) a m := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih =>
    simp only [count]
    have tail := ih (a+1)
    cases hs : s a <;> cases hp : p a <;> simp [hs,hp] <;> omega

def blockUpper (cap : Nat → Nat) (pool required a m : Nat) : Nat :=
  min (cap (localMask pool a m))
    (count required.testBit a m + cap (localMask (erase pool required) a m))

theorem block_upper {s : Nat → Bool} {n pool required a m : Nat} {cap : Nat → Nat}
    (certificate : Capacity cap) (free : Free s n) (supported : Supports s n pool)
    (fits : a+m ≤ n) (small : m ≤ 20) : count s a m ≤ blockUpper cap pool required a m := by
  have whole := projected certificate free supported fits small
  let t := fun j => s j && !required.testBit j
  have tfree : Free t n := by
    intro i d pos within h0 h1 h2 h3
    exact free i d pos within (Bool.and_eq_true.mp h0).1 (Bool.and_eq_true.mp h1).1
      (Bool.and_eq_true.mp h2).1 (Bool.and_eq_true.mp h3).1
  have ts : Supports t n (erase pool required) := by
    intro j inside on
    obtain ⟨yes, missing⟩ := Bool.and_eq_true.mp on
    have h : required.testBit j = false := by simpa using missing
    simp [erase, Nat.testBit_xor, Nat.testBit_and, supported _ inside yes,h]
  have rest := projected certificate tfree ts fits small
  have fixedPart := count_monotone (p := fun j => s j && required.testBit j)
    (q := required.testBit) (fun j on => (Bool.and_eq_true.mp on).2) a m
  have eq := count_partition s required.testBit a m
  change count s a m = _ + count t a m at eq
  exact Nat.le_min_of_le_of_le whole (by omega)

/-- The interior of either half has 39 sites after fixing its six exterior sites. -/
theorem two_blocks {s : Nat → Bool} {n pool w a : Nat} {cap : Nat → Nat}
    (certificate : Capacity cap) (free : Free s n) (supported : Supports s n pool)
    (fits : a+39 ≤ n) : count s a 39 ≤
      blockUpper cap pool w a 20 + blockUpper cap pool w (a+20) 19 := by
  have first := block_upper (required := w) (a := a) (m := 20) certificate free supported (by omega) (by decide)
  have last := block_upper (required := w) (a := a+20) (m := 19) certificate free supported (by omega) (by decide)
  have eq := sum_blocks s a 20 19
  omega
end Erdos142Interval90.InteriorCapacity
