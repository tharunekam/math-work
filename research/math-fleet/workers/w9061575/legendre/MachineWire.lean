import Machine
import Cutoff

namespace A257926Finite.Legendre.Machine

structure Request where
  a : ℕ
  x : ℕ
  negative : Bool

def Request.sign (r : Request) : ℕ := if r.negative then 1 else 0

def Request.Valid (r : Request) : Prop := r.a < 1868 ∧ r.x < xBound

def stack : List Request → ℕ
  | [] => 0
  | r :: rs => job r.a r.x r.sign + radix * stack rs

def pack (acc : ℕ) (rs : List Request) : ℕ := acc + modulus * stack rs

theorem positive_modulus : 0 < modulus := by decide
theorem positive_radix : 0 < radix := by decide
theorem positive_xBound : 0 < xBound := by decide
theorem positive_aBound : 0 < aBound := by decide

theorem low {x b : ℕ} (h : x < b) (k : ℕ) : (x + b*k) % b = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]

theorem high {x b : ℕ} (h : x < b) (k : ℕ) : (x + b*k) / b = k := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]

theorem job_lt {r : Request} (h : r.Valid) : job r.a r.x r.sign < radix := by
  rcases r with ⟨a, x, b⟩
  obtain ⟨ha, hx⟩ := h
  change a < 1868 at ha
  change x < 536870912 at hx
  cases b <;> dsimp [job, Request.sign, xBound, aBound, radix] <;> omega

theorem job_pos (r : Request) : 0 < job r.a r.x r.sign := by
  unfold job
  omega

theorem step_eq (small : ℕ → ℕ) (w : ℕ) : step small w = unpackStep small w := by
  cases w <;> rfl

theorem step_empty (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus) :
    step small (pack acc []) = pack acc [] := by
  simp [step_eq, unpackStep, pack, stack, Nat.div_eq_of_lt ha]

theorem step_cons (small : ℕ → ℕ) {acc : ℕ} (ha : acc < modulus)
    (r : Request) (rs : List Request) (hr : r.Valid) :
    step small (pack acc (r::rs)) = transition small acc (stack rs) r.a r.x r.sign := by
  have hj := job_lt hr
  have hs : job r.a r.x r.sign + radix * stack rs ≠ 0 := by
    have hp := job_pos r
    omega
  have hA : r.a < aBound := by have h' := hr.1; unfold aBound; omega
  rw [step_eq]
  simp only [unpackStep, pack, stack, high ha, if_neg hs, low ha, low hj, high hj]
  have hu : job r.a r.x r.sign - 1 = r.x + xBound * (r.a + aBound*r.sign) := by
    unfold job
    omega
  rw [hu, low hr.2, high hr.2, low hA, high hA]

theorem pack_large {acc : ℕ} (r : Request) (rs : List Request) :
    modulus ≤ pack acc (r::rs) := by
  have hp := job_pos r
  unfold pack
  rw [stack]
  unfold modulus radix
  omega

end A257926Finite.Legendre.Machine
