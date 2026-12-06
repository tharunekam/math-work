import Mathlib

namespace FleetHelpers.FiveCoverBoxDual

def dot {n : ℕ} (a x : Fin n → ℤ) : ℤ :=
  ∑ i, a i * x i

def lower {n : ℕ} (a lo hi : Fin n → ℤ) : ℤ :=
  ∑ i, a i * (if 0 ≤ a i then lo i else hi i)

theorem box_lower {n : ℕ} (a x lo hi : Fin n → ℤ)
    (hl : ∀ i, lo i ≤ x i) (hh : ∀ i, x i ≤ hi i) :
    lower a lo hi ≤ dot a x := by
  unfold lower dot
  apply Finset.sum_le_sum
  intro i _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hl i) h
  · exact mul_le_mul_of_nonpos_left (hh i) (le_of_not_ge h)

def combined {n m : ℕ} (A : Fin m → Fin n → ℤ) (w : Fin m → ℕ)
    (i : Fin n) : ℤ :=
  ∑ j, (w j : ℤ) * A j i

def right {m : ℕ} (b : Fin m → ℤ) (w : Fin m → ℕ) : ℤ :=
  ∑ j, (w j : ℤ) * b j

theorem weighted_upper {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (b : Fin m → ℤ) (w : Fin m → ℕ) (x : Fin n → ℤ)
    (hrows : ∀ j, dot (A j) x ≤ b j) :
    dot (combined A w) x ≤ right b w := by
  calc
    dot (combined A w) x = ∑ j, (w j : ℤ) * dot (A j) x := by
      simp only [dot, combined, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      rw [Finset.sum_comm]
    _ ≤ right b w := by
      unfold right
      exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left
        (hrows j) (by positivity))

theorem impossible {n m : ℕ} (A : Fin m → Fin n → ℤ)
    (b : Fin m → ℤ) (w : Fin m → ℕ) (x lo hi : Fin n → ℤ)
    (hrows : ∀ j, dot (A j) x ≤ b j)
    (hl : ∀ i, lo i ≤ x i) (hh : ∀ i, x i ≤ hi i)
    (hbad : right b w < lower (combined A w) lo hi) : False :=
  (not_lt_of_ge ((box_lower _ _ _ _ hl hh).trans
    (weighted_upper A b w x hrows))) hbad

def setAt {n : ℕ} (a : Fin n → ℤ) (i : Fin n) (v : ℤ) : Fin n → ℤ :=
  fun j => if j = i then v else a j

inductive Certificate (n m : ℕ) where
  | leaf (weights : Fin m → ℕ)
  | split (i : Fin n) (left right : Certificate n m)

def check {n m : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ) :
    (Fin n → ℤ) → (Fin n → ℤ) → Certificate n m → Bool
  | lo, hi, .leaf w => decide (right b w < lower (combined A w) lo hi)
  | lo, hi, .split i l r =>
      check A b lo (setAt hi i 0) l && check A b (setAt lo i 1) hi r

theorem sound {n m : ℕ} (A : Fin m → Fin n → ℤ) (b : Fin m → ℤ)
    (x : Fin n → ℤ) (hrows : ∀ j, dot (A j) x ≤ b j)
    (hbin : ∀ i, x i = 0 ∨ x i = 1) (p : Certificate n m) :
    ∀ lo hi, check A b lo hi p = true →
      (∀ i, lo i ≤ x i) → (∀ i, x i ≤ hi i) → False := by
  induction p with
  | leaf w =>
    intro lo hi hc hl hh
    change decide (right b w < lower (combined A w) lo hi) = true at hc
    exact impossible A b w x lo hi hrows hl hh (of_decide_eq_true hc)
  | split i l r ihl ihr =>
    intro lo hi hc hl hh
    change (check A b lo (setAt hi i 0) l &&
      check A b (setAt lo i 1) hi r) = true at hc
    simp only [Bool.and_eq_true] at hc
    rcases hbin i with h0 | h1
    · refine ihl lo (setAt hi i 0) hc.1 hl ?_
      intro j
      by_cases hj : j = i
      · subst j
        simp [setAt, h0]
      · simpa [setAt, hj] using hh j
    · refine ihr (setAt lo i 1) hi hc.2 ?_ hh
      intro j
      by_cases hj : j = i
      · subst j
        simp [setAt, h1]
      · simpa [setAt, hj] using hl j

theorem nine_high_profile (a b c z : ℕ)
    (hsize : a + b + c + z = 39)
    (hlow : b + 2*c + 3*z = 27)
    (hpair : 72 ≤ 3*a + b) (_hz : z ≤ 1) :
    9 ≤ c + 3*z ∧ 2*c + 3*z ≤ 27 ∧ a = 12 + c + 2*z := by
  omega

end FleetHelpers.FiveCoverBoxDual
