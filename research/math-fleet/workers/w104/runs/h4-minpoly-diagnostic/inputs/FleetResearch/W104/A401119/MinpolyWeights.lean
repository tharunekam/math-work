import Mathlib.FieldTheory.Minpoly.ConjRootClass
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option autoImplicit false

namespace A401119.MinpolyWeights

open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

/-- This parametrization uses polynomials over the ground field. -/
def conjugates (x : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F y = minpoly F x)

theorem mem_conjugates (x y : L) :
    y ∈ conjugates F x ↔ minpoly F y = minpoly F x := by
  simp [conjugates]

/-- Normality places every root of the minimal polynomial in L and
separability ensures that the degree counts distinct elements. -/
theorem card_conjugates (x : L) :
    (conjugates F x).card = (minpoly F x).natDegree := by
  classical
  let c := ConjRootClass.mk F x
  letI : Fintype c.carrier := Fintype.ofFinite _
  have he : conjugates F x = c.carrier.toFinset := by
    ext u
    simp [mem_conjugates, c, isConjRoot_def]
  rw [he, Finset.card, ← c.aroots_minpoly_eq_carrier_val]
  change (c.minpoly.map (algebraMap F L)).roots.card = _
  rw [← c.splits_minpoly.natDegree_eq_card_roots, Polynomial.natDegree_map] <;> rfl

def fibre (P : F[X]) (x b : L) : Finset L :=
  (conjugates F x).filter (fun y => aeval y P=b)

theorem mem_fibre (P : F[X]) (x b y : L) :
    y ∈ fibre F P x b ↔ minpoly F y = minpoly F x ∧ aeval y P=b := by
  simp only [fibre, Finset.mem_filter, mem_conjugates]

/-- Transport of every projected fibre under a ground-field automorphism. -/
theorem conjugate_fibre_card (P : F[X]) (x b : L) (σ : L ≃ₐ[F] L) :
    (fibre F P x b).card = (fibre F P x (σ b)).card := by
  classical
  have hmap (τ : L ≃ₐ[F] L) (z y : L) (hy : y ∈ fibre F P x z) :
      τ y ∈ fibre F P x (τ z) := by
    obtain ⟨hm, he⟩ := (mem_fibre F P x z y).mp hy
    apply (mem_fibre F P x (τ z) (τ y)).mpr
    exact ⟨(minpoly.algEquiv_eq τ y).trans hm, by rw [Polynomial.aeval_algHom_apply, he]⟩
  apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
  · exact fun a ha => hmap σ b a ha
  · intro a ha
    simpa using hmap σ.symm (σ b) a ha
  · intro a _
    exact σ.symm_apply_apply a
  · intro a _
    exact σ.apply_symm_apply a

/-- A source irreducible contributes exactly degree(source)/degree(image)
parameters above each root of the projected minimal polynomial. This
field-theoretic theorem requires neither a chosen Frobenius generator nor an
enumerated list of roots. -/
theorem fibre_card_eq_degree_ratio (P : F[X]) (x b : L)
    (hb : minpoly F b = minpoly F (aeval x P)) :
    (fibre F P x b).card = (minpoly F x).natDegree / (minpoly F b).natDegree := by
  classical
  have hmaps : ∀ y ∈ conjugates F x, aeval y P ∈ conjugates F b := by
    intro y hy
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F x y).mp hy))
    rw [← hσ, Polynomial.aeval_algHom_apply]
    exact (mem_conjugates F b _).mpr ((minpoly.algEquiv_eq _ _).trans hb.symm)
  have hconstant (z : L) (hz : z ∈ conjugates F b) :
      (fibre F P x z).card = (fibre F P x b).card := by
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp
      (isConjRoot_def.mpr ((mem_conjugates F b z).mp hz))
    rw [← hσ]
    exact (conjugate_fibre_card F P x b σ).symm
  have hcount : (conjugates F x).card = (conjugates F b).card * (fibre F P x b).card := by
    calc
      _ = ∑ z ∈ conjugates F b, (fibre F P x z).card :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ = ∑ _z ∈ conjugates F b, (fibre F P x b).card :=
          Finset.sum_congr rfl hconstant
      _ = _ := by simp
  have hpos : 0 < (conjugates F b).card :=
    Finset.card_pos.mpr ⟨b, (mem_conjugates F b b).mpr rfl⟩
  rw [← card_conjugates F x, ← card_conjugates F b, hcount, Nat.mul_div_cancel_left _ hpos]

end
end A401119.MinpolyWeights
