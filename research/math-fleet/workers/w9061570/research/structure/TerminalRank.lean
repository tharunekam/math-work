prelude
import Init.Data.Nat.Lemmas
import Init.Omega

namespace OeisA67599Research

/-- Upper gain at a leading positive prime power. -/
theorem leading_block_eleven {p a da : Nat} (hp : 2 ≤ p) (ha : 0 < a)
    (hw : da ≤ 10*a) : p*da+a+1 ≤ 11*(p*a) := by
  have hprod := Nat.mul_le_mul_right a hp
  have hdigit := Nat.mul_le_mul_left p hw
  have hmul : p*(10*a) = 10*(p*a) := Nat.mul_left_comm _ _ _
  omega

/-- Rewriting a singleton middle block leaves an exact divisor equation. -/
theorem middle_singleton_division {A B r C : Nat} (h : r*A = r*B + C) :
    r*(A-B) = C := by
  rw [Nat.mul_sub, h]
  omega

theorem middle_singleton_divides {A B r C : Nat} (h : r*A = r*B + C) :
    A-B ∣ C := by
  refine ⟨r, ?_⟩
  rw [Nat.mul_comm]
  exact (middle_singleton_division h).symm

/-- Consecutive candidates already differ by more than the last digit term. -/
theorem terminal_power_gap {F q k d : Nat} (h : d < F*q^k) :
    F*q^(k+1)+d < F*(q+1)^(k+1) := by
  have hmono : q^k ≤ (q+1)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih (by omega)
  calc
    F*q^(k+1)+d < F*q^(k+1)+F*q^k := by omega
    _ = F*(q^k*(q+1)) := by
      rw [Nat.pow_succ, Nat.mul_add (q^k) q 1, Nat.mul_one, Nat.mul_add]
    _ ≤ F*((q+1)^k*(q+1)) :=
      Nat.mul_le_mul_left F (Nat.mul_le_mul_right (q+1) hmono)
    _ = F*(q+1)^(k+1) := by rw [Nat.pow_succ]

/-- Amplify a concrete terminal-rank cutoff to every subsequent arity. -/
theorem terminal_rank_tail (q k r : Nat) (hq : 100 ≤ q)
    (hg : 100*(r+1) ≤ q*r) (seed : (11*100^k)*r ≤ q^k) (t : Nat) :
    (11*100^(k+t))*(r+t) ≤ q^(k+t) := by
  induction t with
  | zero => simpa using seed
  | succ t ih =>
    have ht : 100*t ≤ q*t := Nat.mul_le_mul_right t hq
    have hlocal : 100*(r+t+1) ≤ q*(r+t) := by
      rw [show r+t+1 = (r+1)+t by omega, Nat.mul_add, Nat.mul_add]
      exact Nat.add_le_add hg ht
    calc
      (11*100^(k+(t+1)))*(r+(t+1)) =
          (11*100^(k+t))*(100*(r+t+1)) := by
            rw [show k+(t+1) = (k+t)+1 by omega,
              show r+(t+1) = r+t+1 by omega, Nat.pow_succ,
              ← Nat.mul_assoc 11 (100^(k+t)) 100, Nat.mul_assoc (11*100^(k+t)) 100 _]
      _ ≤ (11*100^(k+t))*(q*(r+t)) := Nat.mul_le_mul_left _ hlocal
      _ = ((11*100^(k+t))*(r+t))*q := by
        rw [Nat.mul_comm q (r+t)]
        exact (Nat.mul_assoc _ _ _).symm
      _ ≤ q^(k+t)*q := Nat.mul_le_mul_right _ ih
      _ = q^(k+(t+1)) := by rw [show k+(t+1) = (k+t)+1 by omega, Nat.pow_succ]

theorem terminal_rank_thirtyone (t : Nat) :
    (11*100^(30+t))*(31+t) ≤ 127^(30+t) :=
  terminal_rank_tail 127 30 31 (by decide) (by decide) (by decide +kernel) t

theorem terminal_rank_large_prime (t : Nat) :
    (11*100^(4+t))*(5+t) ≤ 273^(4+t) :=
  terminal_rank_tail 273 4 5 (by decide) (by decide) (by decide +kernel) t

/-- The half-arity exponential dominates the decimal width of the critical exponent. -/
theorem half_arity_width (s : Nat) (hs : 10 ≤ s) : 15 * (s + 1) ≤ 2 ^ s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 10 + (j + 1) = (10 + j) + 1 by omega, Nat.pow_succ]
    omega

/-- The original decimal budget above half-arity limits the largest prime to 19,999.
Here `width` is the decimal width of the first violating terminal exponent. -/
theorem terminal_half_arity_prime_cutoff {q k s width : Nat}
    (hs : 10 ≤ s) (hk : k ≤ 2 * s + 1) (hw : width ≤ 10 * (s + 1))
    (budget : 200 * q ^ s < 3 * width * 100 ^ k) : q < 20000 := by
  apply Nat.lt_of_not_ge
  intro hq
  have bound : 3 * width * 100 ^ k ≤ 200 * q ^ s := calc
    3 * width * 100 ^ k ≤ 3 * (10 * (s + 1)) * (100 ^ (2*s) * 100) := by
      rw [← Nat.pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 3 hw)
        (Nat.pow_le_pow_right (by decide : 0 < 100) hk)
    _ = (3 * 10 * 100) * ((s + 1) * 100 ^ (2*s)) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 200 * ((15 * (s + 1)) * 100 ^ (2*s)) := by
      rw [show (3 * 10 * 100 : Nat) = 200 * 15 by decide]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ 200 * (2 ^ s * 100 ^ (2*s)) :=
      Nat.mul_le_mul_left 200 (Nat.mul_le_mul_right _ (half_arity_width s hs))
    _ = 200 * 20000 ^ s := by
      rw [Nat.pow_mul, ← Nat.mul_pow]
    _ ≤ 200 * q ^ s := Nat.mul_le_mul_left 200 (Nat.pow_le_pow_left hq s)
  exact (Nat.not_lt_of_ge bound) budget

end OeisA67599Research
