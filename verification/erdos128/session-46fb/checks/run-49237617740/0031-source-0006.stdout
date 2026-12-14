import E128Session1a4f.Compact.Algebra

set_option autoImplicit false

namespace E128Session1a4f.Compact

open scoped BigOperators

/-- `beta` is forty times the homogeneous right-hand side. -/
structure LinearSystem (r : ℕ) where
  row : Fin r → IVec
  beta : Fin r → ℤ

def affine40 (a : IVec) (b : ℤ) : IVec := fun i => 40 * a i - b

theorem lin_affine40 (a : IVec) (b : ℤ) (w : W) :
    lin (affine40 a b) w = 40 * lin a w - (b : ℝ) * mass w := by
  calc
    lin (affine40 a b) w =
        lin (fun i => (40 : ℤ) * a i) w - lin (fun _ => b) w :=
      lin_sub (fun i => (40 : ℤ) * a i) (fun _ => b) w
    _ = 40 * lin a w - (b : ℝ) * mass w := by
      norm_num only [lin_smul (40 : ℤ) a w, lin_const b w]

def LinearSystem.normal {r : ℕ} (s : LinearSystem r) (j : Fin r) : IVec :=
  affine40 (s.row j) (s.beta j)

def LinearSystem.Holds {r : ℕ} (s : LinearSystem r) (w : W) : Prop :=
  ∀ j, 0 ≤ lin (s.normal j) w

/-- Sparse inequality multipliers are nonnegative by type. The mass multiplier
is signed, and the positive denominator is checked explicitly. -/
structure Dual (r : ℕ) where
  den : ℕ
  massCoeff : ℤ
  terms : ℕ
  row : Fin terms → Fin r
  coeff : Fin terms → ℕ

def dualCoeff {r : ℕ} (s : LinearSystem r) (d : Dual r) : IVec :=
  fun i => d.massCoeff + ∑ t, (d.coeff t : ℤ) * s.row (d.row t) i

def dualBound40 {r : ℕ} (s : LinearSystem r) (d : Dual r) : ℤ :=
  40 * d.massCoeff + ∑ t, (d.coeff t : ℤ) * s.beta (d.row t)

def dualSlack {r : ℕ} (s : LinearSystem r) (d : Dual r) (target : IVec) : IVec :=
  fun i => (d.den : ℤ) * target i - dualCoeff s d i

def CheckDual {r : ℕ} (s : LinearSystem r) (d : Dual r)
    (target : IVec) (threshold40 : ℤ) : Prop :=
  0 < d.den ∧ (∀ i, 0 ≤ dualSlack s d target i) ∧
    0 ≤ dualBound40 s d - (d.den : ℤ) * threshold40

instance {r : ℕ} (s : LinearSystem r) (d : Dual r)
    (target : IVec) (threshold40 : ℤ) : Decidable (CheckDual s d target threshold40) := by
  unfold CheckDual
  infer_instance

theorem dual_identity {r : ℕ} (s : LinearSystem r) (d : Dual r)
    (target : IVec) (threshold40 : ℤ) :
    (fun i => (d.den : ℤ) * affine40 target threshold40 i) =
      (fun i => (∑ t, (d.coeff t : ℤ) * s.normal (d.row t) i) +
        40 * dualSlack s d target i +
        (dualBound40 s d - (d.den : ℤ) * threshold40)) := by
  funext i
  have hsum : (∑ t, (d.coeff t : ℤ) * (40 * s.row (d.row t) i - s.beta (d.row t))) =
      40 * (∑ t, (d.coeff t : ℤ) * s.row (d.row t) i) -
        ∑ t, (d.coeff t : ℤ) * s.beta (d.row t) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [LinearSystem.normal, affine40, dualSlack, dualCoeff, dualBound40]
  rw [hsum]
  ring

/-- Exact integer dual checking implies the homogeneous capacity inequality.
There is no division by `mass w`, so the zero-mass case is retained. -/
theorem dual_sound {r : ℕ} (s : LinearSystem r) (d : Dual r)
    (target : IVec) (threshold40 : ℤ) (hc : CheckDual s d target threshold40)
    (w : W) (hw : ∀ i, 0 ≤ w i) (hs : s.Holds w) :
    0 ≤ lin (affine40 target threshold40) w := by
  have hid := congrArg (fun a : IVec => lin a w) (dual_identity s d target threshold40)
  simp only [lin_smul, lin_add, lin_weighted, lin_const] at hid
  have hterms : 0 ≤ ∑ t, ((d.coeff t : ℤ) : ℝ) * lin (s.normal (d.row t)) w := by
    apply Finset.sum_nonneg
    intro t _
    exact mul_nonneg (by positivity) (hs (d.row t))
  have hslack : 0 ≤ lin (dualSlack s d target) w :=
    lin_nonneg _ _ hc.2.1 hw
  have hgap : (0 : ℝ) ≤ ((dualBound40 s d - (d.den : ℤ) * threshold40 : ℤ) : ℝ) := by
    exact_mod_cast hc.2.2
  have hproduct : 0 ≤ ((d.den : ℤ) : ℝ) * lin (affine40 target threshold40) w := by
    rw [hid]
    exact add_nonneg (add_nonneg hterms (mul_nonneg (by norm_num) hslack))
      (mul_nonneg hgap (mass_nonneg w hw))
  have hden : (0 : ℝ) < ((d.den : ℤ) : ℝ) := by exact_mod_cast hc.1
  by_contra h
  exact (not_lt_of_ge hproduct) (mul_neg_of_pos_of_neg hden (lt_of_not_ge h))

/-- Product-index normals include the fourteen coordinate facets, scaled by40. -/
def facet {r : ℕ} (s : LinearSystem r) (j : Fin (14+r)) : IVec :=
  if h : j.val < 14 then fun i => 40 * basis ⟨j.val, h⟩ i
  else s.normal ⟨j.val-14, by omega⟩

theorem facet_nonneg {r : ℕ} (s : LinearSystem r) (j : Fin (14+r))
    (w : W) (hw : ∀ i, 0 ≤ w i) (hs : s.Holds w) :
    0 ≤ lin (facet s j) w := by
  unfold facet
  split_ifs with h
  · rw [lin_smul, lin_basis]
    exact mul_nonneg (by norm_num) (hw ⟨j.val, h⟩)
  · exact hs _

end E128Session1a4f.Compact

-- Dimension-14 adaptation by sess-20261214-0603-1a4f.
-- Original compact semantics: sess-20261211-2255-82f0; original donor framework W9061604/W160/W17.
