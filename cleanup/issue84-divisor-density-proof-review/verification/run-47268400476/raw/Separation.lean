import AlternatingDivisors

namespace A071324.PrimeShell

noncomputable abbrev normalizedValue (n : ℕ) : ℝ := (chi n : ℝ) / (n : ℝ)

def AgreesThrough (Z n m : ℕ) : Prop := ∀ d, 0 < d → d ≤ Z → (d ∣ n ↔ d ∣ m)

noncomputable def shellUnit (V : ℕ) : ℝ := 1 / (16 * (V : ℝ))

theorem shellUnit_pos {V : ℕ} (hV : 0 < V) : 0 < shellUnit V := by
  unfold shellUnit
  positivity

private theorem triangle (x y z : ℝ) : |x-z| ≤ |x-y| + |y-z| := by
  calc
    |x-z| = |(x-y) + (y-z)| := by ring_nf
    _ ≤ |x-y| + |y-z| := abs_add_le _ _

theorem normalized_close_of_dvd_agree {Z n s : ℕ} (hZ : 0 < Z)
    (hn : 0 < n) (hs : 0 < s) (h : AgreesThrough Z n s) :
    |normalizedValue n - normalizedValue s| ≤ 2 / (Z : ℝ) := by
  have a := cutoff_error hZ hn
  have b := cutoff_error hZ hs
  rw [cutoff_congr h] at a
  have tr := triangle (normalizedValue n) (cutoff Z s) (normalizedValue s)
  rw [abs_sub_comm (cutoff Z s) (normalizedValue s)] at tr
  change |normalizedValue n - cutoff Z s| ≤ _ at a
  change |normalizedValue s - cutoff Z s| ≤ _ at b
  calc
    _ ≤ 1 / (Z : ℝ) + 1 / (Z : ℝ) := tr.trans (add_le_add a b)
    _ = 2 / (Z : ℝ) := by ring

private theorem normalized_close_shell {V n s : ℕ} (hV : 0 < V)
    (hn : 0 < n) (hs : 0 < s) (h : AgreesThrough (32*V) n s) :
    |normalizedValue n - normalizedValue s| ≤ shellUnit V := by
  calc
    _ ≤ 2 / ((32*V : ℕ) : ℝ) :=
      normalized_close_of_dvd_agree (Nat.mul_pos (by decide) hV) hn hs h
    _ = shellUnit V := by
      have hv : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
      simp only [shellUnit, Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hv]
      ring

theorem shell_prime_gap {V s p : ℕ} (hV : 0 < V) (hs : 0 < s)
    (hp : p.Prime) (hsp : s < p) (hpV : p ≤ V) :
    8 * shellUnit V ≤ |normalizedValue (s*p) - normalizedValue s| := by
  change 8 * shellUnit V ≤ |(chi (s*p) : ℝ) / ((s*p : ℕ) : ℝ) -
    (chi s : ℝ) / (s : ℝ)|
  rw [prime_mul_separation hs hp hsp]
  have hv : (V : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hpV' : (p : ℝ) ≤ (V : ℝ) := by exact_mod_cast hpV
  calc
    8 * shellUnit V = (1/2 : ℝ) / (V : ℝ) := by
      unfold shellUnit
      field_simp [hv]
      ring
    _ ≤ (1/2 : ℝ) / (p : ℝ) := div_le_div_of_nonneg_left (by norm_num) hp' hpV'
    _ ≤ _ := div_le_div_of_nonneg_right (normalized_bounds hs).1 hp'.le

/-- One decision for the entire cell. In the second alternative the same lower
bound applies simultaneously to every eligible prime and every agreeing integer. -/
theorem select_shell_arm {V s : ℕ} (hV : 0 < V) (hs : 0 < s) (t : ℝ) :
    (∀ n, 0 < n → AgreesThrough (32*V) n s →
      3 * shellUnit V ≤ |normalizedValue n-t|) ∨
    (∀ p, p.Prime → s < p → p ≤ V → ∀ n, 0 < n → AgreesThrough (32*V) n (s*p) →
      3 * shellUnit V ≤ |normalizedValue n-t|) := by
  by_cases far : 4 * shellUnit V ≤ |normalizedValue s-t|
  · left
    intro n hn h
    have near := normalized_close_shell hV hn hs h
    have tr := triangle (normalizedValue s) (normalizedValue n) t
    rw [abs_sub_comm (normalizedValue s) (normalizedValue n)] at tr
    linarith
  · right
    intro p hp hsp hpV n hn h
    have near := normalized_close_shell hV hn (Nat.mul_pos hs hp.pos) h
    have gap := shell_prime_gap hV hs hp hsp hpV
    have t1 := triangle (normalizedValue (s*p)) t (normalizedValue s)
    have t2 := triangle (normalizedValue (s*p)) (normalizedValue n) t
    rw [abs_sub_comm t (normalizedValue s)] at t1
    rw [abs_sub_comm (normalizedValue (s*p)) (normalizedValue n)] at t2
    push_neg at far
    linarith

end A071324.PrimeShell
