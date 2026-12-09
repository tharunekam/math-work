import FormalConjectures.ErdosProblems.«99»

namespace W57.Rhombic

/-- Squared Euclidean length of an integer combination of two unit vectors
whose inner product is c. -/
def lengthSq (c : ℝ) (i j : ℤ) : ℝ :=
  (i : ℝ) ^ 2 + (j : ℝ) ^ 2 + 2 * c * (i : ℝ) * (j : ℝ)

private lemma one_le_sq {i : ℤ} (hi : i ≠ 0) : (1 : ℝ) ≤ (i : ℝ) ^ 2 := by
  have hnonneg := sq_nonneg i
  have hne := pow_ne_zero 2 hi
  have hb : (1 : ℤ) ≤ i ^ 2 := by omega
  exact_mod_cast hb

private lemma sq_one (i : ℤ) : (i : ℝ) ^ 2 = 1 ↔ i = 1 ∨ i = -1 := by
  constructor
  · intro h
    have hp : ((i : ℝ) - 1) * ((i : ℝ) + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hp with h₁ | h₂
    · left
      exact_mod_cast (show (i : ℝ) = 1 by linarith)
    · right
      exact_mod_cast (show (i : ℝ) = -1 by linarith)
  · rintro (rfl | rfl) <;> norm_num

private lemma mixed_gt_one {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 2)
    {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) : 1 < lengthSq c i j := by
  have hsum : (2 : ℝ) ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 :=
    by linarith [one_le_sq hi, one_le_sq hj]
  have hpos : 0 ≤ 1 - c := by linarith
  have hscaled := mul_le_mul_of_nonneg_left hsum hpos
  have hplus := mul_nonneg hc (sq_nonneg ((i : ℝ) + (j : ℝ)))
  unfold lengthSq
  nlinarith only [hscaled, hplus, hc']

theorem separated {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 2)
    {i j : ℤ} (hne : i ≠ 0 ∨ j ≠ 0) : 1 ≤ lengthSq c i j := by
  by_cases hi : i = 0
  · subst i
    have hj : j ≠ 0 := hne.resolve_left (by simp)
    simpa [lengthSq] using one_le_sq hj
  by_cases hj : j = 0
  · subst j
    simpa [lengthSq] using one_le_sq hi
  exact (mixed_gt_one hc hc' hi hj).le

theorem contact_iff {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 2) (i j : ℤ) :
    lengthSq c i j = 1 ↔
      (i = 0 ∧ (j = 1 ∨ j = -1)) ∨ ((i = 1 ∨ i = -1) ∧ j = 0) := by
  by_cases hi : i = 0
  · subst i
    have hneg : ((j : ℝ) = -1) ↔ j = -1 := by
      constructor <;> intro h <;> exact_mod_cast h
    simp [lengthSq, sq_one, hneg]
  by_cases hj : j = 0
  · subst j
    have hneg : ((i : ℝ) = -1) ↔ i = -1 := by
      constructor <;> intro h <;> exact_mod_cast h
    simp [lengthSq, sq_one, hi, hneg]
  have hh := mixed_gt_one hc hc' hi hj
  simp [hi, hj, ne_of_gt hh]

private lemma contact_parity {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 2)
    (p q : ℤ × ℤ) (hpq : lengthSq c (p.1 - q.1) (p.2 - q.2) = 1) :
    (p.1 + p.2) % 2 ≠ (q.1 + q.2) % 2 := by
  have h := (contact_iff hc hc' _ _).1 hpq
  omega

theorem no_unit_triangle {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1 / 2)
    (p q r : ℤ × ℤ)
    (hpq : lengthSq c (p.1 - q.1) (p.2 - q.2) = 1)
    (hqr : lengthSq c (q.1 - r.1) (q.2 - r.2) = 1) :
    lengthSq c (p.1 - r.1) (p.2 - r.2) ≠ 1 := by
  intro hpr
  have hp := contact_parity hc hc' p q hpq
  have hq := contact_parity hc hc' q r hqr
  have hr := contact_parity hc hc' p r hpr
  omega

end W57.Rhombic

#print axioms W57.Rhombic.separated
#print axioms W57.Rhombic.contact_iff
#print axioms W57.Rhombic.no_unit_triangle
