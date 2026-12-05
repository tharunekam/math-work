prelude
import Init.Omega
import Init.Data.Nat.Div.Basic
import Init.Data.Nat.Dvd
import Init.Data.Nat.Mod
import Init.Data.Nat.MinMax
import Init.Data.Nat.Lemmas

namespace A093811.SmallCofactor.Padded

/-- Product of exactly s terminal decimal digits. Leading zeros in this
fixed-width suffix are counted even when the residue itself is shorter. -/
def product : Nat → Nat → Nat
  | 0, _ => 1
  | s+1, x => x%10 * product s (x/10)

theorem product_mod (s x : Nat) : product s (x%10^s) = product s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [Nat.pow_succ, product, product, Nat.mod_mul_left_div_self, ih]
    rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 10 (10^s))]

theorem factor (w : Nat → Nat) (step : ∀ d, 0<d → w d=d%10*w (d/10))
    (s x : Nat) (h : 10^s ≤ x) :
    w x = product s x * w (x/10^s) := by
  induction s generalizing x with
  | zero => simp [product]
  | succ s ih =>
    have hpos : 0 < x := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h
    have div : 10^s ≤ x/10 := (Nat.le_div_iff_mul_le (by decide : 0<10)).mpr (by simpa only [Nat.pow_succ] using h)
    rw [step x hpos, ih (x/10) div, product, Nat.mul_assoc,
      Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 10 (10^s)]

/-- Finite suffix maximum in a residue class of the product q·d. -/
def maximum (s r q : Nat) : Nat → Nat
  | 0 => 0
  | a+1 => max (maximum s r q a)
      (if q*a % 10^s = r then product s a else 0)

theorem mem_le_max (s r q a len : Nat) (h : a<len) (he : q*a%10^s=r) :
    product s a ≤ maximum s r q len := by
  induction len with
  | zero => omega
  | succ len ih =>
    by_cases eq : a=len
    · subst a
      simp only [maximum, he, if_true]
      exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

theorem residue_le (n q s : Nat) (hq : q ∣ n) :
    product s (n/q) ≤ maximum s (n%10^s) (q%10^s) (10^s) := by
  have cong : (q%10^s)*((n/q)%10^s)%10^s=n%10^s := by rw [← Nat.mul_mod, Nat.mul_div_cancel' hq]
  have le := mem_le_max s (n%10^s) (q%10^s) ((n/q)%10^s) (10^s)
     (Nat.mod_lt _ (Nat.pow_pos (by decide))) cong
  rwa [product_mod] at le

/-- Largest admissible trailing residue and shared leading digits of a
complementary divisor, separated by t unconstrained places. -/
theorem cofactor (w : Nat → Nat) (step : ∀ d,0<d → w d=d%10*w (d/10))
    (head : ∀ t d, w d ≤ 9^t*w (d/10^t))
    (n q s t : Nat) (hq : q∣n) (digits : 10^s≤n/q) :
    w (n/q) ≤ maximum s (n%10^s) (q%10^s) (10^s) *
      9^t * w ((n/10^(t+s))/q) := by
  have frac : (n/q/10^s)/10^t = (n/10^(t+s))/q := by
    simp only [Nat.div_div_eq_div_mul, Nat.pow_add]
    congr 1
    simp only [Nat.mul_assoc, Nat.mul_comm]
  calc
    w (n/q) = product s (n/q) * w (n/q/10^s) := factor w step s _ digits
    _ ≤ maximum s (n%10^s) (q%10^s) (10^s) * (9^t * w (n/q/10^s/10^t)) :=
      Nat.mul_le_mul (residue_le n q s hq) (head t _)
    _ = _ := by rw [frac, Nat.mul_assoc]

#print axioms cofactor

end A093811.SmallCofactor.Padded
