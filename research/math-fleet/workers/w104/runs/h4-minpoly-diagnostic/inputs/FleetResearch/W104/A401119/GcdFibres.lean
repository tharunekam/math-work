import FleetResearch.W104.A401119.MinpolyWeights
import Mathlib.FieldTheory.Finite.Basic

set_option autoImplicit false

namespace A401119.GcdFibres

open Classical Polynomial A401119.MinpolyWeights
open scoped Polynomial BigOperators
noncomputable section

variable (F : Type*) {L : Type*} [Field F] [Field L] [Algebra F L] [Fintype L]
variable [Normal F L] [Algebra.IsSeparable F L]

def fullFibre (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => aeval y P=b)

def classPreimage (P : F[X]) (b : L) : Finset L :=
  Finset.univ.filter (fun y => minpoly F (aeval y P)=minpoly F b)

theorem imageClass_card (P : F[X]) (b : L) :
    (classPreimage F P b).card =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  have transport (σ : L ≃ₐ[F] L) :
      (fullFibre F P b).card = (fullFibre F P (σ b)).card := by
    apply Finset.card_bij' (fun a _ => σ a) (fun a _ => σ.symm a)
    · intro a ha
      have h : aeval a P=b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · intro a ha
      have h : aeval a P=σ b := (Finset.mem_filter.mp ha).2
      simp [fullFibre, Polynomial.aeval_algHom_apply, h]
    · exact fun a _ => σ.symm_apply_apply a
    · exact fun a _ => σ.apply_symm_apply a
  have hmaps : ∀ y ∈ classPreimage F P b, aeval y P ∈ conjugates F b :=
    fun y hy => (mem_conjugates F b _).mpr (Finset.mem_filter.mp hy).2
  have hc (z : L) (hz : z ∈ conjugates F b) :
      ((classPreimage F P b).filter (fun y => aeval y P=z)).card =
          (fullFibre F P b).card := by
    have hm := (mem_conjugates F b z).mp hz
    have hf : (classPreimage F P b).filter (fun y => aeval y P=z) = fullFibre F P z := by
      ext y
      by_cases he : aeval y P=z <;> simp [fullFibre, classPreimage, he, hm]
    obtain ⟨σ, hσ⟩ := isConjRoot_iff_exists_algEquiv.mp (isConjRoot_def.mpr hm)
    rw [hf, ← hσ]
    exact (transport σ).symm
  calc
    _ = ∑ z ∈ conjugates F b, ((classPreimage F P b).filter (fun y => aeval y P=z)).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
    _ = ∑ _z ∈ conjugates F b, (fullFibre F P b).card := Finset.sum_congr rfl hc
    _ = _ := by simp [card_conjugates]

/-- The polynomial computation uses only coefficients in the ground field.
The only datum involving b is its irreducible minimal polynomial. -/
def obstructionPoly (q : ℕ) (h P : F[X]) : F[X] :=
  EuclideanDomain.gcd (X^q-X) (h.comp P)

theorem gcd_degree_eq_fibre_card (P : F[X]) (b : L) :
    (obstructionPoly F (Fintype.card L) (minpoly F b) P).natDegree =
    (minpoly F b).natDegree * (fullFibre F P b).card := by
  classical
  let q := Fintype.card L
  let g := obstructionPoly F q (minpoly F b) P
  let c := algebraMap F L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVR : (X^q-X : L[X]).roots = Finset.univ.val := FiniteField.roots_X_pow_card_sub_X L
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [hVR, FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  have hd : g.map c ∣ (X^q-X : L[X]) := by
    have hd0 : g ∣ (X^q-X : F[X]) :=
      EuclideanDomain.gcd_dvd_left (X^q-X : F[X]) ((minpoly F b).comp P)
    simpa [c] using Polynomial.map_dvd (algebraMap F L) hd0
  have h0 : g.map c ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at hd
    exact hV0 hd
  have hn : (g.map c).roots.Nodup := by
    apply Multiset.nodup_of_le (Polynomial.roots.le_of_dvd hV0 hd)
    rw [hVR]
    exact Finset.univ.nodup
  have hz (y : L) : aeval y g = 0 ↔ aeval (aeval y P) (minpoly F b)=0 := by
    rw [← Polynomial.aeval_comp, ← minpoly.dvd_iff, ← minpoly.dvd_iff]
    constructor
    · exact fun h => h.trans (EuclideanDomain.gcd_dvd_right _ _)
    · intro h
      refine EuclideanDomain.dvd_gcd ?_ h
      apply minpoly.dvd_iff.mpr
      simp [q, FiniteField.pow_card]
  have he : (g.map c).roots.toFinset = classPreimage F P b := by
    ext y
    simp only [Multiset.mem_toFinset, Polynomial.mem_roots h0, Polynomial.IsRoot.def,
      c, Polynomial.eval_map_algebraMap, hz, classPreimage, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact (isConjRoot_iff_aeval_eq_zero (Algebra.IsIntegral.isIntegral b)).symm.trans
      (isConjRoot_def.trans eq_comm)
  calc
    _ = (g.map c).natDegree := (Polynomial.natDegree_map c).symm
    _ = (g.map c).roots.card := (hVS.of_dvd hV0 hd).natDegree_eq_card_roots
    _ = (g.map c).roots.toFinset.card := (Multiset.toFinset_card_of_nodup hn).symm
    _ = _ := by rw [he, imageClass_card]

/-- The right side is a predicate entirely on polynomials over F and the
integer cardinality q. It quantifies over no elements of L. -/
def arithmeticBound (q : ℕ) (P : F[X]) (B : ℕ) : Prop :=
  ∀ h : F[X], h.Monic → Irreducible h → h ∣ X^q-X →
    (obstructionPoly F q h P).natDegree ≤ h.natDegree * B

theorem fibre_bound_iff_arithmetic (P : F[X]) (B : ℕ) :
    (∀ b : L, (fullFibre F P b).card ≤ B) ↔
      arithmeticBound F (Fintype.card L) P B := by
  classical
  let q := Fintype.card L
  have hq : 1 < q := Fintype.one_lt_card
  have hV0 : (X^q-X : L[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero L hq
  have hVS : (X^q-X : L[X]).Splits := by
    apply Polynomial.splits_iff_card_roots.mpr
    rw [FiniteField.roots_X_pow_card_sub_X L,
      FiniteField.X_pow_card_sub_X_natDegree_eq L hq]
    rfl
  constructor
  · intro H h hm hi hd
    have hd' : h.map (algebraMap F L) ∣ (X^q-X : L[X]) := by
      simpa using Polynomial.map_dvd (algebraMap F L) hd
    have hdn : (h.map (algebraMap F L)).degree ≠ 0 := by
      rw [Polynomial.degree_map]
      exact (Polynomial.degree_pos_of_irreducible hi).ne'
    obtain ⟨b, hb⟩ := (hVS.of_dvd hV0 hd').exists_eval_eq_zero hdn
    have he := minpoly.eq_of_irreducible_of_monic hi
      (show aeval b h = 0 by simpa only [Polynomial.eval_map_algebraMap] using hb) hm
    rw [he, gcd_degree_eq_fibre_card F P b]
    exact Nat.mul_le_mul_left _ (H b)
  · intro H b
    have hb := Algebra.IsIntegral.isIntegral (R:=F) b
    have hd : minpoly F b ∣ (X^q-X : F[X]) :=
      minpoly.dvd_iff.mpr (by simp [q, FiniteField.pow_card])
    have h := H (minpoly F b) (minpoly.monic hb) (minpoly.irreducible hb) hd
    rw [gcd_degree_eq_fibre_card F P b] at h
    exact Nat.le_of_mul_le_mul_left h (minpoly.natDegree_pos hb)

end
end A401119.GcdFibres
