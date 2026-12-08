import Init

namespace PrimitiveSelector

/-- A logarithm-free size bound for the two truncated prime chains. -/
theorem crt_budget {e k p₀ p₁ M : Nat}
    (hdepth : 100 * (k+1) ≤ e) (h₀ : 21*p₀ ≤ e+3) (h₁ : 93*p₁ ≤ e+3)
    (hM : M ≤ 72 * 5^(2*k + 1 + 4*(p₀+p₁))) : M < 3^e := by
  let t := 2*k + 1 + 4*(p₀+p₁)
  have expo : 4 + 2*t ≤ e := by dsimp [t]; omega
  have step : 5^t ≤ (3^2)^t := Nat.pow_le_pow_left (by decide) t
  have strict : 72*(5^t) < 81*(5^t) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
  calc
    M ≤ 72 * 5^t := hM
    _ < 81 * 5^t := strict
    _ ≤ 3^4 * (3^2)^t := Nat.mul_le_mul_left 81 step
    _ = 3^(4+2*t) := by rw [Nat.pow_add 3 4 (2*t), Nat.pow_mul 3 2 t]
    _ ≤ 3^e := Nat.pow_le_pow_right (by decide) expo

/-- The elementary depth condition holds at every depth 3+j. -/
theorem large_depth_budget (j : Nat) : 100*(j+4) ≤ 6250*25^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hp : 0 < 25^j := Nat.pow_pos (by decide)
    rw [Nat.pow_succ]
    omega

private theorem shell_growth (t : Nat) : 6*9^(t+2) < 25^(t+2) := by
  induction t with
  | zero => decide
  | succ t ih =>
    change 6*9^((t+2)+1) < 25^((t+2)+1)
    simp only [Nat.pow_succ _ (t+2)]
    omega

/-- The chosen CRT representative remains inside the shell that excludes large exponents. -/
theorem crt_shell {e M x y : Nat} (he : 2 ≤ e) (hM : M < 3^e)
    (hx : 3^e ≤ x) (hxx : x < 3^e + M) (hy : y < M) :
    9^e ≤ 10 + x^2 + y^2 ∧ 10 + x^2 + y^2 < 25^e := by
  have ident : (3^e)^2 = 9^e := by rw [← Nat.pow_mul, Nat.mul_comm e 2, Nat.pow_mul]
  have a : (3^e)^2 ≤ x^2 := Nat.pow_le_pow_left hx 2
  have b : x ≤ 2*(3^e) := by omega
  have c : y ≤ 3^e := by omega
  have b2 := Nat.pow_le_pow_left b 2
  have c2 := Nat.pow_le_pow_left c 2
  rw [Nat.mul_pow, ident] at b2
  rw [ident] at a c2
  have ten : 10 < 9^e := by
    have h := Nat.pow_le_pow_right (n:=9) (by decide) he
    omega
  have growth := shell_growth (e-2)
  have recover : e-2+2=e := by omega
  rw [recover] at growth
  constructor <;> omega

#print axioms crt_budget
#print axioms large_depth_budget
#print axioms crt_shell
end PrimitiveSelector
