import coordinates.FinitePoleEvaluation
import coordinates.AffineExclusion
import assembly.NormalEquations
import Mathlib.Tactic.FieldSimp

namespace MobiusAlignment

open scoped BigOperators
open Polynomial
open OMA.S_arxiv_2402_00648

noncomputable section

variable {n : ℕ}

def poleAmplitude (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  poleA (poleU x t) y / poleC (poleU x t)

def poleIntercept (x y : Fin n → ℂ) (t : ℂ) : ℂ :=
  ((∑ i, y i) - poleAmplitude x y t * (∑ i, poleU x t i)) / (n : ℂ)

theorem regular_root_avoids {x y : Fin n → ℂ} (hr : RegularCriticalData x y)
    {t : ℂ} (ht : (criticalPoly x y).eval t = 0) :
    (nodePoly x).eval t ≠ 0 ∧ (centeredNumer x y).eval t ≠ 0 ∧ (gram x).eval t ≠ 0 := by
  have hf : (forbiddenPoly x y).eval t ≠ 0 := by
    intro hf
    obtain ⟨a, b, hab⟩ := hr.1.2.2
    have he := congrArg (fun p : ℂ[X] => p.eval t) hab
    simp only [eval_add, eval_mul, ht, hf, mul_zero, add_zero, eval_one] at he
    exact zero_ne_one he
  simpa only [forbiddenPoly, eval_mul, mul_ne_zero_iff, and_assoc] using hf

theorem node_ne_implies_input_ne {x : Fin n → ℂ} {t : ℂ}
    (hp : (nodePoly x).eval t ≠ 0) : ∀ i, x i ≠ t := by
  intro i hi
  apply hp
  rw [nodePoly_factor x i]
  simp [hi]

theorem finite_critical_is_root (X Y : Fin n → ℝ) (t a b : ℂ)
    (h : coordFiniteEquations X Y t a b) :
    (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0 := by
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have he := affineObstruction_eq_zero_of_moments
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b ⟨h0, h1, h2⟩
  rw [eval_criticalPoly_at_pole _ _ _ ht]
  have he' : poleA (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleD (poleU (fun i => (X i : ℂ)) t) -
      poleE (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) *
        poleC (poleU (fun i => (X i : ℂ)) t) = 0 := by
    exact he
  rw [he', mul_zero]

theorem finite_parameters_unique (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t a b : ℂ) (h : coordFiniteEquations X Y t a b) :
    a = poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t ∧
      b = poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t := by
  have hroot := finite_critical_is_root X Y t a b h
  have hav := regular_root_avoids hr hroot
  obtain ⟨_, ht, h0, h1, h2⟩ := h
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hC : poleC (poleU (fun i => (X i : ℂ)) t) ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht, hC, mul_zero]
  have he := (residual_moments_iff_eliminated
    (poleU (fun i => (X i : ℂ)) t) (fun i => (Y i : ℂ)) a b
      (by simpa using hnC) (by simpa only [Fintype.card_fin, poleC] using hC)).mp ⟨h0, h1, h2⟩
  simpa only [poleIntercept, poleAmplitude, poleA, poleC, Fintype.card_fin] using
    And.intro he.1 he.2.1

theorem finite_of_root (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)))
    (t : ℂ) (hroot : (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0) :
    coordFiniteEquations X Y t
      (poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t)
      (poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t) := by
  let x : Fin n → ℂ := fun i => X i
  let y : Fin n → ℂ := fun i => Y i
  let u := poleU x t
  have hav := regular_root_avoids hr hroot
  have ht : ∀ i, x i ≠ t := node_ne_implies_input_ne hav.1
  have hC : poleC u ≠ 0 := by
    intro hC
    apply hav.2.2
    rw [eval_gram_at_pole _ _ ht]
    change (nodePoly x).eval t ^ 2 * poleC u = 0
    rw [hC, mul_zero]
  have hA : poleA u y ≠ 0 := by
    intro hA
    apply hav.2.1
    rw [eval_centeredNumer_at_pole _ _ _ ht]
    change -(nodePoly x).eval t * poleA u y = 0
    rw [hA, mul_zero]
  have hscalar : poleA u y * poleD u - poleE u y * poleC u = 0 := by
    have hh := hroot
    rw [eval_criticalPoly_at_pole _ _ _ ht] at hh
    apply (mul_eq_zero.mp hh).resolve_left
    exact mul_ne_zero (by norm_num) (pow_ne_zero 3 hav.1)
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨div_ne_zero hA hC, ht, ?_⟩
  apply (residual_moments_iff_eliminated u y _ _ (by simpa using hnC)
    (by simpa only [Fintype.card_fin, poleC] using hC)).mpr
  simp only [Fintype.card_fin]
  refine ⟨rfl, rfl, ?_⟩
  simpa only [poleA, poleC, poleD, poleE, Fintype.card_fin] using
    (sub_eq_zero.mp hscalar).symm

noncomputable def finiteCriticalEquivRoots (hn : 4 ≤ n) (X Y : Fin n → ℝ)
    (hr : RegularCriticalData (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))) :
    {p : ℂ × ℂ × ℂ // coordFiniteEquations X Y p.1 p.2.1 p.2.2} ≃
      {t : ℂ // (criticalPoly (fun i => (X i : ℂ)) (fun i => (Y i : ℂ))).eval t = 0} where
  toFun p := ⟨p.1.1, finite_critical_is_root X Y p.1.1 p.1.2.1 p.1.2.2 p.2⟩
  invFun t := ⟨(t.1,
    poleIntercept (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1,
    poleAmplitude (fun i => (X i : ℂ)) (fun i => (Y i : ℂ)) t.1),
      finite_of_root hn X Y hr t.1 t.2⟩
  left_inv := by
    rintro ⟨⟨t, a, b⟩, h⟩
    apply Subtype.ext
    obtain ⟨ha, hb⟩ := finite_parameters_unique hn X Y hr t a b h
    change (t, poleIntercept _ _ t, poleAmplitude _ _ t) = (t, a, b)
    rw [← ha, ← hb]
  right_inv := by intro t; exact Subtype.ext rfl

end

end MobiusAlignment
