prelude
import JointPeriodNormalized

namespace A154258.PeriodBound

/-- Exactly the multiples of m which leave the next ternary digit nonzero. -/
theorem ternary_shell {m : Nat} (hm : 0 < m) (n : Nat) :
    (n % (m*3) = m ∨ n % (m*3) = m*2) ↔ m ∣ n ∧ ¬m*3 ∣ n := by
  constructor
  · intro h
    constructor
    · apply (Nat.dvd_mod_iff (Nat.dvd_mul_right m 3)).mp
      rcases h with e | e
      · rw [e]; exact Nat.dvd_refl _
      · rw [e]; exact Nat.dvd_mul_right _ _
    · intro h3
      have hz := Nat.mod_eq_zero_of_dvd h3
      rcases h with e | e <;> omega
  · rintro ⟨⟨t, rfl⟩, h3⟩
    have hrem := Nat.mod_lt t (by decide : 0 < 3)
    have hn : t % 3 ≠ 0 := by
      intro hz
      exact h3 (Nat.mul_dvd_mul_left m (Nat.dvd_of_mod_eq_zero hz))
    rw [Nat.mul_mod_mul_left]
    have e : t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases e with e | e
    · left; rw [e, Nat.mul_one]
    · right; rw [e]

/-- Modulo 2m the residues zero and m are precisely the multiples of m. -/
theorem binary_tail {m : Nat} (n : Nat) :
    (n % (m*2) = 0 ∨ n % (m*2) = m) ↔ m ∣ n := by
  constructor
  · intro h
    apply (Nat.dvd_mod_iff (Nat.dvd_mul_right m 2)).mp
    rcases h with e | e <;> simp [e]
  · rintro ⟨t, rfl⟩
    rw [Nat.mul_mod_mul_left]
    have hrem := Nat.mod_lt t (by decide : 0 < 2)
    have e : t % 2 = 0 ∨ t % 2 = 1 := by omega
    rcases e with e | e <;> simp [e]

def shell (i n : Nat) : Prop :=
  n % ((3^i)*3) = 3^i ∨ n % ((3^i)*3) = (3^i)*2

def tailClasses (k n : Nat) : Prop :=
  n % ((3^k)*2) = 0 ∨ n % ((3^k)*2) = 3^k

theorem shell_iff (i n : Nat) :
    shell i n ↔ 3^i ∣ n ∧ ¬3^(i+1) ∣ n := by
  simpa only [shell, Nat.pow_succ] using ternary_shell (Nat.pow_pos (by decide : 0 < 3)) n

theorem tail_iff (k n : Nat) : tailClasses k n ↔ 3^k ∣ n := binary_tail n

/-- The periods 3,9,...,3^k,2*3^k give an explicit cover by two classes
per representative, for every k. -/
theorem ternary_cover (k n : Nat) :
    (∃ i < k, shell i n) ∨ tailClasses k n := by
  induction k with
  | zero => right; rw [tail_iff]; simp
  | succ k ih =>
    rcases ih with ⟨i, hi, h⟩ | h
    · exact Or.inl ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k), h⟩
    · by_cases bigger : 3^(k+1) ∣ n
      · exact Or.inr ((tail_iff _ _).mpr bigger)
      · exact Or.inl ⟨k, Nat.lt_succ_self k, (shell_iff _ _).mpr ⟨(tail_iff _ _).mp h, bigger⟩⟩

theorem distinct_shells {i j n : Nat} (hij : i < j) (hi : shell i n) : ¬shell j n := by
  intro hj
  have hpow : 3^(i+1) ∣ 3^j := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mpr hij
  exact ((shell_iff i n).mp hi).2 (Nat.dvd_trans hpow ((shell_iff j n).mp hj).1)

theorem shell_tail_exclusive {i k n : Nat} (hik : i < k) (hi : shell i n) : ¬tailClasses k n := by
  intro ht
  have hpow : 3^(i+1) ∣ 3^k := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mpr hik
  exact ((shell_iff i n).mp hi).2 (Nat.dvd_trans hpow ((tail_iff _ _).mp ht))

theorem shell_witness (i : Nat) : shell i (3^i) := by
  apply (shell_iff _ _).mpr
  exact ⟨Nat.dvd_refl _, fun h => by
    have absurd := (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp h
    exact Nat.not_lt_of_ge (Nat.le_refl i) absurd⟩

theorem tail_witness (k : Nat) : tailClasses k 0 :=
  (tail_iff _ _).mpr (Nat.dvd_zero _)

#print axioms ternary_cover
#print axioms distinct_shells
#print axioms shell_tail_exclusive
#print axioms shell_witness
#print axioms tail_witness

end A154258.PeriodBound
