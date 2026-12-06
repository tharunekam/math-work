import W863SegreAvoidance
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The Segre product preserves the registered projectively algebraic sets and
adds bounds on the dimensions of arbitrary algebraic supports. A homogeneous
equation on the first factor is imposed on every column, and an equation on
the second factor on every row. Vanishing still makes sense on a zero row or
column, including for equations of degree zero. -/

namespace W863SegreClosed

open OMA.S_wp_hodge_conjecture W863LinearPlanes W863SegreCalculus
open W863SegreFactors W863SegreEquations W863SegreProduct
open scoped BigOperators

variable {a b : ℕ}

/-- Evaluation of a homogeneous form is equivariant for scalar multiplication,
also at the zero scalar and in degree zero. -/
theorem eval_smul {ι : Type*} {p : MvPolynomial ι ℂ} {d : ℕ}
    (hp : p.IsHomogeneous d) (c : ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (c • z) p = c ^ d * MvPolynomial.eval z p := by
  classical
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e he
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
  ring

noncomputable def columnEquation (j : Fin (b + 1)) (p : MvPolynomial (Fin (a + 1)) ℂ) :
    PolynomialRing a b := MvPolynomial.rename (fun i => index a b (i, j)) p

noncomputable def rowEquation (i : Fin (a + 1)) (p : MvPolynomial (Fin (b + 1)) ℂ) :
    PolynomialRing a b := MvPolynomial.rename (fun j => index a b (i, j)) p

theorem eval_column (u : Coordinates (dim a b)) (j : Fin (b + 1))
    (p : MvPolynomial (Fin (a + 1)) ℂ) :
    MvPolynomial.eval u (columnEquation j p) = MvPolynomial.eval (col u j) p :=
  MvPolynomial.eval_rename _ _ _

theorem eval_rowEquation (u : Coordinates (dim a b)) (i : Fin (a + 1))
    (p : MvPolynomial (Fin (b + 1)) ℂ) :
    MvPolynomial.eval u (rowEquation i p) = MvPolynomial.eval (row u i) p :=
  MvPolynomial.eval_rename _ _ _

def productEquations (A : Set (MvPolynomial (Fin (a + 1)) ℂ))
    (B : Set (MvPolynomial (Fin (b + 1)) ℂ)) : Set (PolynomialRing a b) :=
  {q | (∃ i i' j j', q = minorPoly i i' j j') ∨
    (∃ p ∈ A, ∃ j, q = columnEquation j p) ∨ ∃ p ∈ B, ∃ i, q = rowEquation i p}

/-- Arbitrary projectively algebraic sets have projectively algebraic Segre image. -/
theorem projAlg_product {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : ProjAlg a X) (hY : ProjAlg b Y) : ProjAlg (dim a b) (image X Y) := by
  obtain ⟨A, hA, sA⟩ := hX
  obtain ⟨B, hB, sB⟩ := hY
  refine ⟨productEquations A B, ?_, ?_⟩
  · rintro q (⟨i, i', j, j', rfl⟩ | ⟨p, hp, j, rfl⟩ | ⟨p, hp, i, rfl⟩)
    · exact ⟨2, minor_homogeneous i i' j j'⟩
    · obtain ⟨d, hd⟩ := hA p hp
      exact ⟨d, hd.rename_isHomogeneous⟩
    · obtain ⟨d, hd⟩ := hB p hp
      exact ⟨d, hd.rename_isHomogeneous⟩
  · intro M
    constructor
    · rintro ⟨x, hx, y, hy, hM⟩
      obtain ⟨z, hz, rfl, hAz⟩ := (sA x).mp hx
      obtain ⟨w, hw, rfl, hBw⟩ := (sB y).mp hy
      refine ⟨tensor z w, tensor_ne_zero hz hw, (projPt_tensor z w).trans hM, ?_⟩
      rintro q (⟨i, i', j, j', rfl⟩ | ⟨p, hp, j, rfl⟩ | ⟨p, hp, i, rfl⟩)
      · exact (eval_minor _ i i' j j').trans (sub_eq_zero.mpr (tensor_minor z w i i' j j'))
      · obtain ⟨d, hd⟩ := hA p hp
        rw [eval_column, tensor_col, eval_smul hd, hAz p hp, mul_zero]
      · obtain ⟨d, hd⟩ := hB p hp
        rw [eval_rowEquation, tensor_row, eval_smul hd, hBw p hp, mul_zero]
    · rintro ⟨u, hu, hM, hE⟩
      have hm : rankOneEquations u := by
        intro i i' j j'
        exact sub_eq_zero.mp ((eval_minor u i i' j j').symm.trans
          (hE _ (Or.inl ⟨i, i', j, j', rfl⟩)))
      obtain ⟨z, _, hz, w, _, hw, rfl⟩ := (factors_iff ⊤ ⊤ u hu).mpr
        ⟨hm, fun _ => by trivial, fun _ => by trivial⟩
      obtain ⟨i, j, hn⟩ := exists_pivot (tensor z w) (tensor_ne_zero hz hw)
      have hzw : z i * w j ≠ 0 := by simpa only [entry, tensor_apply] using hn
      have hzi : z i ≠ 0 := fun h => hzw (by rw [h, zero_mul])
      have hwj : w j ≠ 0 := fun h => hzw (by rw [h, mul_zero])
      refine ⟨projPt z, (sA _).mpr ⟨z, hz, rfl, ?_⟩,
        projPt w, (sB _).mpr ⟨w, hw, rfl, ?_⟩, (projPt_tensor z w).symm.trans hM⟩
      · intro p hp
        obtain ⟨d, hd⟩ := hA p hp
        have hc := hE _ (Or.inr (Or.inl ⟨p, hp, j, rfl⟩))
        rw [eval_column, tensor_col, eval_smul hd] at hc
        exact (mul_eq_zero.mp hc).resolve_left (pow_ne_zero d hwj)
      · intro p hp
        obtain ⟨d, hd⟩ := hB p hp
        have hr := hE _ (Or.inr (Or.inr ⟨p, hp, i, rfl⟩))
        rw [eval_rowEquation, tensor_row, eval_smul hd] at hr
        exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero d hzi)

/-- No linearity assumption on either support is required. -/
theorem smallSupport_product {s t : ℕ} {X : Set (HSpace a)} {Y : Set (HSpace b)}
    (hX : SmallSupport a s X) (hY : SmallSupport b t Y) :
    SmallSupport (dim a b) (s + t) (image X Y) :=
  W863SegreAvoidance.small_image hX hY (projAlg_product hX.1 hY.1)

end W863SegreClosed
