import Mathlib

namespace MathFleet.W28.RankTwoArithmetic

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def chosenProduct (a b c d : Bool) : ℕ :=
  (if a then 5 else 1) * (if b then 17 else 1) *
  (if c then 257 else 1) * (if d then 65537 else 1)

def chosenTotient (a b c d : Bool) : ℕ :=
  (if a then 4 else 1) * (if b then 16 else 1) *
  (if c then 256 else 1) * (if d then 65536 else 1)

def parityLoss (q : ℕ) : ℚ :=
  if q % 3 = 1 then 1 / (3*((q:ℚ)-1))
  else (2*(q:ℚ)+1) / (3*((q:ℚ)^2-1))

def hasMargin (D H q : ℕ) : Prop :=
  (3*(D:ℚ)+1)/(4*(D:ℚ)) + 15808/50135805 ≤
    (H:ℚ)/(D:ℚ) * (1 - parityLoss q)

private instance (D H q : ℕ) : Decidable (hasMargin D H q) := by
  unfold hasMargin
  infer_instance

private def factors : Bool → Bool → Bool → Bool → List ℕ
  | false, false, false, false => List.replicate 2 2
  | false, false, false, true => List.replicate 2 2 ++ [13, 19, 199]
  | false, false, true, false => List.replicate 2 2 ++ [193]
  | false, false, true, true => List.replicate 2 2 ++ [11, 1148387]
  | false, true, false, false => List.replicate 2 2 ++ [13]
  | false, true, false, true => List.replicate 2 2 ++ [7, 7, 17053]
  | false, true, true, false => List.replicate 2 2 ++ [29, 113]
  | false, true, true, true => List.replicate 2 2 ++ [5, 13, 41, 61, 1321]
  | true, false, false, false => List.replicate 4 2
  | true, false, false, true => List.replicate 4 2 ++ [61441]
  | true, false, true, false => List.replicate 4 2 ++ [241]
  | true, false, true, true => List.replicate 4 2 ++ [15790321]
  | true, true, false, false => List.replicate 8 2
  | true, true, false, true => List.replicate 8 2 ++ [97, 673]
  | true, true, true, false => List.replicate 16 2
  | true, true, true, true => List.replicate 32 2

private def checkFactors (D H : ℕ) : List ℕ → Bool
  | [] => true
  | p :: tail =>
    if p.Prime ∧ (p = 2 ∨ hasMargin D H p) then checkFactors D H tail else false

private theorem table_ok (a b c d : Bool) :
    (factors a b c d).prod = 3*chosenProduct a b c d+1 ∧
    checkFactors (chosenProduct a b c d) (chosenTotient a b c d) (factors a b c d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

private theorem transfer (D H q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (xs : List ℕ) :
    checkFactors D H xs = true → q ∣ xs.prod → hasMargin D H q := by
  induction xs with
  | nil =>
    intro _ h
    have h1 : q ∣ 1 := by simpa using h
    have hle := Nat.le_of_dvd (by decide : 0 < 1) h1
    have hge := hq.two_le
    omega
  | cons p tail ih =>
    intro hc hd
    by_cases hp : p.Prime ∧ (p = 2 ∨ hasMargin D H p)
    · have ht : checkFactors D H tail = true := by simpa [checkFactors, hp] using hc
      have hprod : q ∣ p * tail.prod := by simpa using hd
      rcases hq.dvd_mul.mp hprod with h | h
      · have heq : q = p := (Nat.dvd_prime_two_le hp.1 hq.two_le).1 h
        subst p
        exact hp.2.resolve_left hq2
      · exact ih ht h
    · simp [checkFactors, hp] at hc

/-- Covers every odd prime divisor of every one of the 16 products, with the
    smallest rational margin attained by (D,q)=(5570645,97). -/
theorem all_margins (a b c d : Bool) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 3*chosenProduct a b c d+1) :
    hasMargin (chosenProduct a b c d) (chosenTotient a b c d) q := by
  obtain ⟨he,hcheck⟩ := table_ok a b c d
  apply transfer _ _ q hq hq2 _ hcheck
  rw [he]
  exact hd

/-- Repeated squaring works modulo the small witness at each of j steps. -/
private def residue (d : ℕ) : ℕ → ℕ
  | 0 => 2 % d
  | j+1 => (residue d j * residue d j) % d

private theorem residue_correct (d j : ℕ) :
    (2^(2^j) : ℕ) % d = residue d j := by
  induction j with
  | zero => simp [residue]
  | succ j ih =>
    rw [pow_succ (2:ℕ) j, pow_mul, pow_two, Nat.mul_mod, ih] <;> rfl

private def witness : ℕ → ℕ
  | 5 => 641
  | 6 => 274177
  | 7 => 59649589127497217
  | 8 => 1238926361552897
  | 9 => 2424833
  | 10 => 45592577
  | 11 => 319489
  | 12 => 114689
  | 13 => 2710954639361
  | _ => 1

private theorem witnesses_checked (j : ℕ) (hl : 5 ≤ j) (hu : j ≤ 13) :
    1 < witness j ∧ witness j ≤ 2^(min 64 (2^j)) ∧
      (residue (witness j) j + 1) % witness j = 0 := by
  interval_cases j <;> decide +kernel

theorem proper_fermat_divisors (j : ℕ) (hl : 5 ≤ j) (hu : j ≤ 13) :
    ∃ d : ℕ, 1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1 := by
  obtain ⟨h1,hsmall,hzero⟩ := witnesses_checked j hl hu
  have hpow : (2:ℕ)^(min 64 (2^j)) ≤ 2^(2^j) :=
    Nat.pow_le_pow_right (by decide) (min_le_right _ _)
  refine ⟨witness j, h1, by omega, Nat.dvd_of_mod_eq_zero ?_⟩
  rw [Nat.add_mod, residue_correct, Nat.mod_eq_of_lt h1]
  exact hzero

theorem rank_two_arithmetic :
    (∀ (a b c d : Bool) (q : ℕ), q.Prime → q ≠ 2 →
      q ∣ 3*chosenProduct a b c d+1 →
      hasMargin (chosenProduct a b c d) (chosenTotient a b c d) q) ∧
    (∀ j : ℕ, 5 ≤ j → j ≤ 13 → ∃ d : ℕ,
      1 < d ∧ d < 2^(2^j)+1 ∧ d ∣ 2^(2^j)+1) :=
  ⟨all_margins, proper_fermat_divisors⟩

end MathFleet.W28.RankTwoArithmetic
