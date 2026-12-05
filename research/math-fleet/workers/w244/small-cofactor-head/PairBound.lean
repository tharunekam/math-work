prelude
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Lemmas
import Init.Data.Nat.MinMax

namespace A093811.SmallCofactor
namespace DominantPair

/-- The maximal half prefix of length k+1, namely 4 followed by k nines. -/
def peak : Nat → Nat
  | 0 => 4
  | k+1 => 10 * peak k + 9

theorem peak_pos (k : Nat) : 0 < peak k := by
  cases k <;> simp [peak]

theorem peak_value (k : Nat) : peak k + 1 = 5 * 10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [peak, Nat.pow_succ]
    omega

variable (w : Nat → Nat) (w0 : w 0 = 1)
    (step : ∀ x, 0 < x → w x = (x%10) * w (x/10))

include step in
private theorem append_eq (x r : Nat) (hr : r<10) (hp : 0<x ∨ 0<r) :
    w (10*x+r) = r*w x := by
  rw [step (10*x+r) (by omega), show (10*x+r)%10 = r by omega,
    show (10*x+r)/10 = x by omega]

include w0 step in
private theorem digit (j : Nat) (h : j<10) (hp : 0<j) : w j = j := by
  rw [step j hp, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, w0, Nat.mul_one]

include w0 step in
private theorem peak_weights (k : Nat) :
    w (peak k) = 4*9^k ∧ w (2*peak k) = 8*9^k ∧
      w (2*peak k+1) = 9*9^k := by
  induction k with
  | zero =>
    change w 4 = 4 ∧ w 8 = 8 ∧ w 9 = 9
    exact ⟨digit w w0 step 4 (by decide) (by decide),
      digit w w0 step 8 (by decide) (by decide), digit w w0 step 9 (by decide) (by decide)⟩
  | succ k ih =>
    have a : w (10*peak k+9) = 9*w (peak k) :=
      append_eq w step _ _ (by decide) (Or.inr (by decide))
    have b : w (10*(2*peak k+1)+8) = 8*w (2*peak k+1) :=
      append_eq w step _ _ (by decide) (Or.inr (by decide))
    have c : w (10*(2*peak k+1)+9) = 9*w (2*peak k+1) :=
      append_eq w step _ _ (by decide) (Or.inr (by decide))
    rw [peak, Nat.pow_succ]
    rw [show 2*(10*peak k+9) = 10*(2*peak k+1)+8 by omega,
      show 10*(2*peak k+1)+8+1=10*(2*peak k+1)+9 by omega]
    omega

include w0 step in
private theorem even_le_odd (x : Nat) : w (2*x) ≤ w (2*x+1) := by
  by_cases h : x=0
  · subst x
    change w 0 ≤ w 1
    rw [w0, digit w w0 step 1 (by decide) (by decide)]
    exact Nat.le_refl 1
  · rw [step (2*x) (by omega), step (2*x+1) (by omega),
      show (2*x+1)/10=(2*x)/10 by omega]
    exact Nat.mul_le_mul_right _ (by omega)

include step in
private theorem drop_digit (x : Nat) : w x ≤ 9*w (x/10) := by
  by_cases hp : x=0
  · subst x
    change w 0 ≤ 9*w 0
    omega
  · rw [step x (by omega)]
    exact Nat.mul_le_mul_right _ (by omega)

include w0 step in
private theorem doubled_prefix (x c : Nat) (hc : c≤1) :
    w ((2*x+c)/10) ≤ w (2*(x/10)+1) := by
  have z : (2*x+c)/10 = 2*(x/10) ∨ (2*x+c)/10 = 2*(x/10)+1 := by omega
  rcases z with h|h
  · rw [h]
    exact even_le_odd w w0 step _
  · rw [h]
    exact Nat.le_refl _

include w0 step in
private theorem leading_deviation (k x : Nat) (hp : x/10 = peak k) (hr : x%10 ≤ 8) :
    (8*w (2*x+1) + 9*w x ≤ 88*9^(k+1)) ∧
    (w (2*x) + w x ≤ 88*9^k) := by
  obtain ⟨a,b,c⟩ := peak_weights w w0 step k
  have xpos : 0<x := by have := peak_pos k; omega
  have xx : w x = x%10 * (4*9^k) := by rw [step x xpos, hp, a]
  have even : w (2*x) = (2*x)%10 * w ((2*x)/10) := step _ (by omega)
  have odd : w (2*x+1) = (2*x+1)%10 * w ((2*x+1)/10) := step _ (by omega)
  rw [Nat.pow_succ]
  by_cases low : x%10 ≤ 4
  · rw [show (2*x)/10=2*peak k by omega, b] at even
    rw [show (2*x+1)/10=2*peak k by omega, b] at odd
    have p := Nat.mul_le_mul_right (4*9^k) low
    have q := Nat.mul_le_mul_right (8*9^k) (show (2*x)%10≤8 by omega)
    have r := Nat.mul_le_mul_right (8*9^k) (show (2*x+1)%10≤9 by omega)
    omega
  · rw [show (2*x)/10=2*peak k+1 by omega, c] at even
    rw [show (2*x+1)/10=2*peak k+1 by omega, c] at odd
    have p := Nat.mul_le_mul_right (4*9^k) hr
    have q := Nat.mul_le_mul_right (9*9^k) (show (2*x)%10≤6 by omega)
    have r := Nat.mul_le_mul_right (9*9^k) (show (2*x+1)%10≤7 by omega)
    omega

include w0 step in
private theorem nonmax_prefix (k x : Nat) (hx : x < peak k) :
    8*w (2*x+1) + 9*w x ≤ 88*9^k := by
  induction k generalizing x with
  | zero =>
    change x < 4 at hx
    change _ ≤ 88
    by_cases z : x=0
    · subst x
      simp only [Nat.mul_zero, Nat.zero_add, w0, digit w w0 step 1 (by decide) (by decide)]
      decide
    · rw [digit w w0 step x (by omega) (by omega),
        digit w w0 step (2*x+1) (by omega) (by omega)]
      omega
  | succ k ih =>
    change x < 10*peak k+9 at hx
    by_cases h : x/10 = peak k
    · exact (leading_deviation w w0 step k x h (by omega)).1
    · have old := ih (x/10) (by omega)
      have p := drop_digit w step x
      have q := drop_digit w step (2*x+1)
      have r := doubled_prefix w w0 step x 1 (by decide)
      rw [Nat.pow_succ]
      omega

include w0 step in
/-- Excluding x = 49…99, the combined digit products of x and 2x are
at most 88 times the corresponding power of 9. -/
theorem pair_bound (k x : Nat) (hx : x < peak (k+1)) :
    w (2*x) + w x ≤ 88*9^k := by
  change x < 10*peak k+9 at hx
  by_cases z : x=0
  · subst x
    change w 0 + w 0 ≤ _
    rw [w0]
    have pos : 0<9^k := Nat.pow_pos (by decide)
    omega
  by_cases h : x/10 = peak k
  · exact (leading_deviation w w0 step k x h (by omega)).2
  · have old := nonmax_prefix w w0 step k (x/10) (by omega)
    have p := drop_digit w step x
    have e := step (2*x) (by omega)
    have q := Nat.mul_le_mul_right (w ((2*x)/10)) (show (2*x)%10 ≤ 8 by omega)
    have r := doubled_prefix w w0 step x 0 (by decide)
    simp only [Nat.add_zero] at r
    omega


private theorem peak_lt_aux (x p v : Nat) (hp : p+1=5*v) (hx : 2*x < v*10-2) : x<p := by omega

include w0 step in
/-- At every even predecessor of a (k+2)-digit endpoint, the sum of the
two dominant digit products is bounded by 88/81 of the full-width scale. -/
theorem pair_decimal (k x : Nat) (h : 2*x < 10^(k+2)-2) :
    w (2*x) + w x ≤ 88*9^k := by
  apply pair_bound w w0 step k x
  have hpeak := peak_value (k+1)
  have hpow : 10^(k+2) = 10^(k+1)*10 := Nat.pow_succ _ _
  rw [hpow] at h
  exact peak_lt_aux x _ _ hpeak h

#print axioms pair_decimal

include w0 step in
private theorem prefix_envelopes (k y : Nat) (h : y ≤ peak k) :
    w y ≤ 4*9^k ∧ w (2*y) ≤ 8*9^k ∧ w (2*y+1) ≤ 9*9^k := by
  induction k generalizing y with
  | zero =>
    change y ≤ 4 at h
    change w y ≤ 4 ∧ w (2*y) ≤ 8 ∧ w (2*y+1) ≤ 9
    by_cases z : y=0
    · subst y
      change w 0 ≤ 4 ∧ w 0 ≤ 8 ∧ w 1 ≤ 9
      rw [w0, digit w w0 step 1 (by decide) (by decide)]
      decide
    · rw [digit w w0 step y (by omega) (by omega),
        digit w w0 step (2*y) (by omega) (by omega),
        digit w w0 step (2*y+1) (by omega) (by omega)]
      omega
  | succ k ih =>
    change y ≤ 10*peak k+9 at h
    obtain ⟨a,_,c⟩ := ih (y/10) (by omega)
    have py := drop_digit w step y
    have po := drop_digit w step (2*y+1)
    have cap := doubled_prefix w w0 step y 1 (by decide)
    have evenCap := doubled_prefix w w0 step y 0 (by decide)
    simp only [Nat.add_zero] at evenCap
    have pe : w (2*y) ≤ 8*w ((2*y)/10) := by
      by_cases z : y=0
      · subst y
        change w 0 ≤ 8*w 0
        omega
      · rw [step (2*y) (by omega)]
        exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_succ]
    omega

private theorem half_prefix (a p v : Nat) (hp : p+1=5*v) (h : 4*a<v*10*10) :
    2*a/10 ≤ p := by omega

include w0 step in
/-- For a multiple of four, doubling the last even half-digit yields the
sharper coefficient 86. It is attained at 10^(k+2)−4. -/
theorem pair_four_decimal (k a : Nat) (h : 4*a<10^(k+2)) :
    w (4*a) + w (2*a) ≤ 86*9^k := by
  have e : 10^(k+2) = (10 : Nat)^k*10*10 := by
    rw [Nat.pow_succ, Nat.pow_succ]
  rw [e] at h
  have b := half_prefix a (peak k) _ (peak_value k) h
  obtain ⟨small,even,odd⟩ := prefix_envelopes w w0 step k (2*a/10) b
  by_cases z : a=0
  · subst a
    change w 0+w 0 ≤ 86*9^k
    rw [w0]
    have pos : 0<9^k := Nat.pow_pos (by decide)
    omega
  have p := step (2*a) (by omega)
  have q := step (4*a) (by omega)
  by_cases low : 2*a%10≤4
  · rw [show 4*a/10=2*(2*a/10) by omega] at q
    have s := Nat.mul_le_mul_right (w (2*a/10)) low
    have t := Nat.mul_le_mul_right (w (2*(2*a/10))) (show 4*a%10≤8 by omega)
    omega
  · rw [show 4*a/10=2*(2*a/10)+1 by omega] at q
    have s := Nat.mul_le_mul_right (w (2*a/10)) (show 2*a%10≤8 by omega)
    have t := Nat.mul_le_mul_right (w (2*(2*a/10)+1)) (show 4*a%10≤6 by omega)
    omega

#print axioms pair_four_decimal

private theorem offset22_arithmetic (p v : Nat) (h : p+1=5*v) :
    v*10*10*10-22=200*p+178 := by omega

private theorem offset4_arithmetic (p v : Nat) (h : p+1=5*v) :
    v*10*10-4=20*p+16 := by omega

include w0 step in
/-- The coefficient 88 is attained at the index twenty-two before each power
of ten of width at least three. -/
theorem equality_at_minus22 (k : Nat) :
    let n := 10^(k+3)-22
    w n + w (n/2) = 88*9^(k+1) := by
  dsimp only
  obtain ⟨a,_,c⟩ := peak_weights w w0 step k
  have pow : 10^(k+3) = (10 : Nat)^k*10*10*10 := by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
  have eq := offset22_arithmetic _ _ (peak_value k)
  rw [pow, eq, show (200*peak k+178)/2=100*peak k+89 by omega,
    show 200*peak k+178 = 10*(10*(2*peak k+1)+7)+8 by omega,
    show 100*peak k+89 = 10*(10*peak k+8)+9 by omega]
  rw [append_eq w step _ 8 (by decide) (Or.inr (by decide)),
    append_eq w step _ 7 (by decide) (Or.inr (by decide)),
    append_eq w step _ 9 (by decide) (Or.inr (by decide)),
    append_eq w step _ 8 (by decide) (Or.inr (by decide)), c, a, Nat.pow_succ]
  omega

include w0 step in
/-- The coefficient 86 is attained immediately before the excluded record
endpoint, at the multiple of four 10^(k+2)−4. -/
theorem equality_at_minus4 (k : Nat) :
    let n := 10^(k+2)-4
    w n + w (n/2) = 86*9^k := by
  dsimp only
  obtain ⟨a,_,c⟩ := peak_weights w w0 step k
  have pow : 10^(k+2) = (10 : Nat)^k*10*10 := by
    rw [Nat.pow_succ, Nat.pow_succ]
  have eq := offset4_arithmetic _ _ (peak_value k)
  rw [pow, eq, show (20*peak k+16)/2=10*peak k+8 by omega,
    show 20*peak k+16 = 10*(2*peak k+1)+6 by omega]
  rw [append_eq w step _ 6 (by decide) (Or.inr (by decide)),
    append_eq w step _ 8 (by decide) (Or.inr (by decide)), c, a]
  omega

#print axioms equality_at_minus22
#print axioms equality_at_minus4




end DominantPair
end A093811.SmallCofactor
