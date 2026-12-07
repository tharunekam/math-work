module
prelude
public import ListTripleBridge
public import Init.Data.Nat.Div.Lemmas
public import Init.ByCases

@[expose] public section

namespace Erdos41.SelfChartKernel
open Erdos41.ListTripleBridge

structure Digits where
  low : Nat
  middle : Nat
  high : Nat
deriving DecidableEq

def digits (b x : Nat) : Digits :=
  ⟨x % b, x / b % b, x / b / b⟩

def readDigits (b : Nat) (d : Digits) : Nat :=
  d.low + b * (d.middle + b * d.high)

def addDigits (d e : Digits) : Digits :=
  ⟨d.low + e.low, d.middle + e.middle, d.high + e.high⟩

def digitSum (b : Nat) : List Nat → Digits
  | [] => ⟨0,0,0⟩
  | x :: xs => addDigits (digits b x) (digitSum b xs)

def reduced (p : Nat) (d : Digits) : Digits :=
  ⟨d.low % p, d.middle % p, d.high % p⟩

def small (p : Nat) (d : Digits) : Prop :=
  d.low < p ∧ d.middle < p ∧ d.high < p

theorem read_digits (b x : Nat) : readDigits b (digits b x) = x := by
  change x % b + b * (x / b % b + b * (x / b / b)) = x
  rw [Nat.mod_add_div (x / b) b, Nat.mod_add_div x b]

private theorem read_add (b : Nat) (d e : Digits) :
    readDigits b (addDigits d e) = readDigits b d + readDigits b e := by
  simp only [readDigits, addDigits, Nat.mul_add]
  omega

theorem read_sum (b : Nat) (xs : List Nat) :
    readDigits b (digitSum b xs) = xs.sum := by
  induction xs with
  | nil => simp [digitSum, readDigits]
  | cons x xs ih =>
    change readDigits b (addDigits (digits b x) (digitSum b xs)) = x + xs.sum
    rw [read_add, read_digits, ih]

private theorem small_digits {b x : Nat} (hb : 0 < b) (hx : x < b*b*b) :
    small b (digits b x) := by
  refine ⟨Nat.mod_lt _ hb, Nat.mod_lt _ hb, ?_⟩
  change x / b / b < b
  exact (Nat.div_lt_iff_lt_mul hb).2 ((Nat.div_lt_iff_lt_mul hb).2 hx)

private theorem component_bounds {b : Nat} (xs : List Nat)
    (good : ∀ x ∈ xs, small b (digits b x)) :
    (digitSum b xs).low + xs.length ≤ xs.length*b ∧
    (digitSum b xs).middle + xs.length ≤ xs.length*b ∧
    (digitSum b xs).high + xs.length ≤ xs.length*b := by
  induction xs with
  | nil => simp [digitSum]
  | cons x xs ih =>
    have hx := good x (.head _)
    have h0 := hx.1
    have h1 := hx.2.1
    have h2 := hx.2.2
    obtain ⟨s0,s1,s2⟩ := ih (fun z hz => good z (.tail _ hz))
    simp only [digitSum, addDigits, List.length_cons, Nat.succ_mul]
    exact ⟨by omega, by omega, by omega⟩

private theorem small_sum {b p : Nat} (xs : List Nat) (hn : xs.length=3)
    (bp : 3*b ≤ p) (good : ∀ x ∈ xs, small b (digits b x)) :
    small p (digitSum b xs) := by
  obtain ⟨a,c,d⟩ := component_bounds xs good
  rw [hn] at a c d
  exact ⟨by omega, by omega, by omega⟩

private theorem equal_of_reduced {p : Nat} (d e : Digits) (a : small p d)
    (b : small p e) (r : reduced p d = reduced p e) : d=e := by
  have r0 := congrArg Digits.low r
  have r1 := congrArg Digits.middle r
  have r2 := congrArg Digits.high r
  change d.low % p = e.low % p at r0
  change d.middle % p = e.middle % p at r1
  change d.high % p = e.high % p at r2
  rw [Nat.mod_eq_of_lt a.1, Nat.mod_eq_of_lt b.1] at r0
  rw [Nat.mod_eq_of_lt a.2.1, Nat.mod_eq_of_lt b.2.1] at r1
  rw [Nat.mod_eq_of_lt a.2.2, Nat.mod_eq_of_lt b.2.2] at r2
  cases d
  cases e
  cases r0
  cases r1
  cases r2
  rfl

/-- Equal modular triple-coordinate sums of the small-radix self-chart recover
the exact original multiset of sites, also for triples with repetitions. -/
theorem self_chart {P : Nat → Prop} (unique : Unique P) {b p : Nat}
    (hb : 0 < b) (bp : 3*b ≤ p) (bounded : ∀ x, P x → x < b*b*b)
    (xs ys : List Nat) (hx : ∀ x ∈ xs, P x) (hy : ∀ y ∈ ys, P y)
    (nx : xs.length=3) (ny : ys.length=3)
    (same : reduced p (digitSum b xs) = reduced p (digitSum b ys)) :
    xs.Perm ys := by
  have sx := small_sum xs nx bp (fun x h => small_digits hb (bounded x (hx x h)))
  have sy := small_sum ys ny bp (fun y h => small_digits hb (bounded y (hy y h)))
  have eq := equal_of_reduced _ _ sx sy same
  apply unique xs ys hx hy nx ny
  simpa only [read_sum] using congrArg (readDigits b) eq

/-- Inside one physical octave, the middle digit at a native site used as
radix is exactly the indicator of the corresponding upper rank tail. -/
theorem middle_cut {L b x : Nat} (hL : 2 ≤ L) (hb : L ≤ b) (hx : x < 2*L) :
    (digits b x).middle = if b ≤ x then 1 else 0 := by
  have pos : 0 < b := by omega
  change x / b % b = if b ≤ x then 1 else 0
  by_cases h : b ≤ x
  · have lo : 1 ≤ x/b := (Nat.le_div_iff_mul_le pos).2 (by simpa using h)
    have hi : x/b < 2 := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
    have d : x/b=1 := by omega
    rw [if_pos h, d, Nat.mod_eq_of_lt (by omega : 1<b)]
  · rw [if_neg h, Nat.div_eq_of_lt (by omega : x<b), Nat.zero_mod]

end Erdos41.SelfChartKernel

#print axioms Erdos41.SelfChartKernel.self_chart
#print axioms Erdos41.SelfChartKernel.middle_cut
