import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace A087597.TerminalSquare

/-- Append `length` copies of a decimal digit to a prefix. -/
def appendCopies (prefix digit : ℕ) : ℕ → ℕ
  | 0 => prefix
  | n + 1 => 10 * appendCopies prefix digit n + digit

def gap (a b : ℕ) : ℕ := (a - b) + (b - a)

private theorem append_identity (r d t : ℕ) :
    9 * appendCopies r d t + d = (9*r + d) * 10^t := by
  induction t with
  | zero => simp [appendCopies]
  | succ t ih =>
    calc
      9 * appendCopies r d (t+1) + d = 10 * (9 * appendCopies r d t + d) := by
        simp only [appendCopies]
        ring
      _ = (9*r + d) * 10^(t+1) := by rw [ih, pow_succ]; ring

private theorem digit_test :
    ∀ v d : Fin 10, v ≠ d →
      (((9*v.val+d.val)%2 ≠ 0 ∧ (gap v.val d.val)%2 ≠ 0) ∨
       ((9*v.val+d.val)%5 ≠ 0 ∧ (gap v.val d.val)%5 ≠ 0)) := by decide

private theorem terminal_prime (r d w : ℕ) (hd : d < 10) (hne : r%10 ≠ d) :
    ∃ p : ℕ, (p=2 ∨ p=5) ∧ ¬p ∣ (9*r+d) ∧ ¬p ∣ (10*w+gap (r%10) d) := by
  let v : Fin 10 := ⟨r%10, Nat.mod_lt _ (by decide)⟩
  let e : Fin 10 := ⟨d, hd⟩
  have hve : v ≠ e := fun h => hne (congrArg Fin.val h)
  have ht := digit_test v e hve
  change (((9*(r%10)+d)%2 ≠ 0 ∧ (gap (r%10) d)%2 ≠ 0) ∨
          ((9*(r%10)+d)%5 ≠ 0 ∧ (gap (r%10) d)%5 ≠ 0)) at ht
  have hr : r%10 + 10*(r/10) = r := Nat.mod_add_div r 10
  rcases ht with ⟨hs, hz⟩ | ⟨hs, hz⟩
  · refine ⟨2, Or.inl rfl, ?_, ?_⟩ <;> omega
  · refine ⟨5, Or.inr rfl, ?_, ?_⟩ <;> omega

private theorem val_mul {m n : ℕ} (p : ℕ) (hm : m ≠ 0) (hn : n ≠ 0) :
    (m*n).factorization p = m.factorization p + n.factorization p := by
  simp only [Nat.factorization_mul hm hn, Finsupp.add_apply]

private theorem val_sq (n p : ℕ) : (n^2).factorization p = 2*n.factorization p := by
  simp [Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]

private theorem val_forty : (40:ℕ).factorization 2 = 3 ∧ (40:ℕ).factorization 5 = 1 := by
  simp only [← Nat.primeFactorsList_count_eq] <;> decide

private theorem cross_impossible {p m z a b : ℕ} (hp : p=2 ∨ p=5)
    (hm : ¬p ∣ m) (hz : ¬p ∣ z) (ha : a^2 ≠ 0) (hb : b^2 ≠ 0)
    (he : a^2 * z = (40*m) * b^2) : False := by
  have hm0 : m ≠ 0 := fun h => hm (h ▸ dvd_zero p)
  have hz0 : z ≠ 0 := fun h => hz (h ▸ dvd_zero p)
  have h := congrArg (fun n : ℕ => n.factorization p) he
  change (a^2*z).factorization p = ((40*m)*b^2).factorization p at h
  rw [val_mul p ha hz0, val_mul p (mul_ne_zero (by decide) hm0) hb,
      val_mul p (by decide) hm0, val_sq a p, val_sq b p,
      Nat.factorization_eq_zero_of_not_dvd hm, Nat.factorization_eq_zero_of_not_dvd hz] at h
  rcases hp with rfl | rfl
  · rw [val_forty.1] at h
    omega
  · rw [val_forty.2] at h
    omega

/-- The input ends in `k+1` copies of `d`. The preceding digit differs from `d`.
The differences preceding that boundary may have any value `w`. -/
theorem no_square_for_terminal_run (r d k w : ℕ) (hd : d < 10) (hne : r%10 ≠ d) :
    ¬ ∃ a b : ℕ,
      8 * (9 * appendCopies r d (k+1) + d) = a^2 ∧
      2 * ((10*w + gap (r%10) d) * 10^k) = b^2 := by
  rintro ⟨a, b, hA, hB⟩
  obtain ⟨p, hp, hm, hz⟩ := terminal_prime r d w hd hne
  have hm_pos : 0 < 9*r+d := Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero p))
  have hz_pos : 0 < 10*w+gap (r%10) d := Nat.pos_of_ne_zero (fun h => hz (h ▸ dvd_zero p))
  rw [append_identity, pow_succ] at hA
  have ha_pos : 0 < a^2 := by rw [← hA]; positivity
  have hb_pos : 0 < b^2 := by rw [← hB]; positivity
  apply cross_impossible hp hm hz ha_pos.ne' hb_pos.ne'
  rw [← hA, ← hB]
  ring

/-- Read the adjacent differences of the lowest `edges+1` digits, keeping zero padding. -/
def differences : ℕ → ℕ → ℕ
  | 0, _ => 0
  | edges+1, n => 10 * differences edges (n/10) + gap ((n/10)%10) (n%10)

private theorem last_digit (r d k : ℕ) (hd : d < 10) :
    appendCopies r d (k+1) % 10 = d := by
  simp only [appendCopies]
  omega

private theorem extract_terminal_run (edges n : ℕ) (hn : differences edges n ≠ 0) :
    ∃ r d k w : ℕ, d < 10 ∧ r%10 ≠ d ∧ n = appendCopies r d (k+1) ∧
      differences edges n = (10*w + gap (r%10) d) * 10^k := by
  induction edges generalizing n with
  | zero => exact (hn rfl).elim
  | succ edges ih =>
    have hlast : n%10 < 10 := Nat.mod_lt _ (by decide)
    have hsplit : n = 10*(n/10)+n%10 := by omega
    by_cases heq : (n/10)%10 = n%10
    · have hg : gap ((n/10)%10) (n%10) = 0 := by simp [heq, gap]
      have hprev : differences edges (n/10) ≠ 0 := by
        intro h
        exact hn (by simp [differences, h, hg])
      obtain ⟨r, d, k, w, hd, hne, hword, hdiff⟩ := ih (n/10) hprev
      have hlast' : n%10 = d :=
        heq.symm.trans ((congrArg (fun x : ℕ => x%10) hword).trans (last_digit r d k hd))
      refine ⟨r, d, k+1, w, hd, hne, ?_, ?_⟩
      · calc
          n = 10*(n/10)+n%10 := hsplit
          _ = 10*appendCopies r d (k+1)+d := by rw [hword, hlast']
          _ = appendCopies r d ((k+1)+1) := rfl
      · simp only [differences, hg, Nat.add_zero, hdiff, pow_succ]
        ring
    · refine ⟨n/10, n%10, 0, differences edges (n/10), hlast, heq, ?_, ?_⟩
      · exact hsplit
      · simp [differences]

/-- No nonconstant decimal difference word can have both indicated square values.
Taking `edges` to be one less than the ordinary word length reads its full transform. -/
theorem no_simultaneous_squares (edges n : ℕ) (hn : differences edges n ≠ 0) :
    ¬ ∃ a b : ℕ, 8*(9*n+n%10) = a^2 ∧ 2*differences edges n = b^2 := by
  obtain ⟨r, d, k, w, hd, hne, hword, hdiff⟩ := extract_terminal_run edges n hn
  rintro ⟨a, b, hA, hB⟩
  apply no_square_for_terminal_run r d k w hd hne
  refine ⟨a, b, ?_, ?_⟩
  · rw [hword, last_digit r d k hd] at hA
    exact hA
  · simpa only [hdiff] using hB

#print axioms no_simultaneous_squares

end A087597.TerminalSquare
