import Mathlib

noncomputable section
open scoped BigOperators
namespace WastlundQueueUpperAtom

/-- s is the excess row count m-k. D(s,h) is the product of the h terminal pivots. -/
def ladder (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => (s+(h+1:ℕ))*ladder s h

/-- Probability of h+l live particles falling to h before the terminal horizon. -/
def reach (s : ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => 1
  | l+1 => ((h+l+1:ℕ):ℝ)/(s+(h+l+1:ℕ))*reach s h l

/-- Product of atoms of the unvisited extra slots corresponding to
populations 1 through h, indexed in reverse order of their cumulative deaths. -/
def missing (k : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => (((k-(h+1):ℕ):ℝ)*s)/((k:ℝ)*(s+(h+1:ℕ)))*missing k s h

/-- Zero survivors means absorption. With h+1 survivors the terminal horizon
fires and precisely the h extra slots in missing are unvisited. -/
def stopPad (k : ℕ) (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | h+1 => s/(s+(h+1:ℕ))*missing k s h

theorem stop_step {k : ℕ} (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s) (h : ℕ) :
    (s+(h+1:ℕ))*stopPad k s (h+1) =
      ((k-h:ℕ):ℝ)*(s/(k:ℝ))*stopPad k s h := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hp : s+(h+1:ℕ) ≠ 0 := (show 0 < s+(h+1:ℕ) by positivity).ne'
  cases h with
  | zero =>
    simp only [stopPad,missing,Nat.sub_zero]
    field_simp [hk0,hp] <;> ring
  | succ h =>
    have h₁ : s+(h+1:ℕ) ≠ 0 := (show 0 < s+(h+1:ℕ) by positivity).ne'
    simp only [stopPad,missing]
    field_simp [hk0,hp,h₁] <;> ring

theorem stop_weight {k : ℕ} (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s) (h : ℕ) :
    ladder s h*stopPad k s h = (k.descFactorial h:ℝ)*(s/(k:ℝ))^h := by
  induction h with
  | zero => simp [ladder,stopPad]
  | succ h ih =>
    calc
      _ = ladder s h*((s+(h+1:ℕ))*stopPad k s (h+1)) := by rw [ladder]; ring
      _ = ((k-h:ℕ):ℝ)*(s/(k:ℝ))*(ladder s h*stopPad k s h) := by rw [stop_step hk s hs]; ring
      _ = _ := by rw [ih,Nat.descFactorial_succ,Nat.cast_mul,pow_succ]; ring

theorem reach_weight (s : ℝ) (hs : 0 ≤ s) (h l : ℕ) :
    ladder s (h+l)*reach s h l*(h.factorial:ℝ) =
      ladder s h*((h+l).factorial:ℝ) := by
  induction l with
  | zero => simp [reach]
  | succ l ih =>
    have hp : s+(h+l+1:ℕ) ≠ 0 := (show 0 < s+(h+l+1:ℕ) by positivity).ne'
    calc
      _ = ((h+l+1:ℕ):ℝ)*(ladder s (h+l)*reach s h l*(h.factorial:ℝ)) := by
        change ((s+(h+l+1:ℕ))*ladder s (h+l))*(_/(s+(h+l+1:ℕ))*reach s h l)*(h.factorial:ℝ) = _
        field_simp [hp] <;> ring
      _ = _ := by rw [ih,← Nat.add_assoc h l 1,Nat.factorial_succ,Nat.cast_mul]; ring

/-- The nondecreasing pivot product is also the falling factorial used in the
price-zero no-death prefix. -/
theorem ladder_nat (s k : ℕ) :
    ladder (s:ℝ) k = ((s+k).descFactorial k:ℝ) := by
  have first (a h : ℕ) : (a+1).descFactorial (h+1) = (a+1)*a.descFactorial h := by
    induction h with
    | zero => simp [Nat.descFactorial_succ]
    | succ h ih =>
      rw [Nat.descFactorial_succ,ih,Nat.descFactorial_succ]
      rw [show a+1-(h+1)=a-h by omega]
      ring
  induction k with
  | zero => simp [ladder]
  | succ k ih =>
    change _ = (((s+k+1).descFactorial (k+1):ℕ):ℝ)
    rw [ladder,ih,first,Nat.cast_mul]
    push_cast
    ring

/-- Joint zero-atom weight of a no-early-death history leaving h survivors:
actual prefix, consecutive deaths in the terminal row, and the padded exit. -/
def terminalAtom (k : ℕ) (s : ℝ) (h : ℕ) : ℝ :=
  (ladder s k/(s+(k:ℝ))^k)*reach s h (k-h)*stopPad k s h

theorem terminal_binomial {k : ℕ} (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s)
    (h : ℕ) (hh : h ≤ k) :
    terminalAtom k s h = ((k.factorial:ℝ)/(s+(k:ℝ))^k)*
      (k.choose h:ℝ)*(s/(k:ℝ))^h := by
  have hr := reach_weight s hs h (k-h)
  rw [show h+(k-h)=k by omega] at hr
  have fac : (h.factorial:ℝ) ≠ 0 := by exact_mod_cast h.factorial_ne_zero
  have hreach : ladder s k * reach s h (k-h) = ladder s h*(k.factorial:ℝ)/(h.factorial:ℝ) :=
    (eq_div_iff fac).mpr hr
  calc
    _ = (ladder s k*reach s h (k-h))*stopPad k s h/(s+(k:ℝ))^k := by unfold terminalAtom; ring
    _ = (k.factorial:ℝ)/(s+(k:ℝ))^k*(ladder s h*stopPad k s h)/(h.factorial:ℝ) := by rw [hreach]; ring
    _ = _ := by
      rw [stop_weight hk s hs,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
      field_simp [fac] <;> ring

theorem terminal_sum {k : ℕ} (hk : 0 < k) (s : ℝ) (hs : 0 ≤ s) :
    (∑ h ∈ Finset.range (k+1), terminalAtom k s h) = (k.factorial:ℝ)/(k:ℝ)^k := by
  have hk0 : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : s+(k:ℝ) ≠ 0 := (show 0 < s+(k:ℝ) by positivity).ne'
  have sumPow : (∑ h ∈ Finset.range (k+1), (k.choose h:ℝ)*(s/(k:ℝ))^h) =
      (s/(k:ℝ)+1)^k := by
    rw [add_pow]
    simp only [one_pow,mul_one,mul_comm]
  calc
    _ = ∑ h ∈ Finset.range (k+1), ((k.factorial:ℝ)/(s+(k:ℝ))^k)*
        ((k.choose h:ℝ)*(s/(k:ℝ))^h) := by
      apply Finset.sum_congr rfl
      intro h hh
      rw [terminal_binomial hk s hs h (by have := Finset.mem_range.mp hh; omega),mul_assoc]
    _ = ((k.factorial:ℝ)/(s+(k:ℝ))^k)*(s/(k:ℝ)+1)^k := by rw [← Finset.mul_sum,sumPow]
    _ = _ := by
      rw [show s/(k:ℝ)+1=(s+(k:ℝ))/(k:ℝ) by field_simp [hk0],div_pow]
      field_simp [hk0,hm]

end WastlundQueueUpperAtom
