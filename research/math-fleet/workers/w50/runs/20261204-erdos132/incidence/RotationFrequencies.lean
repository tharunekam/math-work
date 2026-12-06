import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Prod
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

namespace Erdos132.RotationFrequencies

open Polynomial
open scoped Classical ComplexConjugate

/-- Real part of a nonconstant rotating coefficient, together with a static
energy. A pair with angular speed difference k has this squared-length form. -/
noncomputable def lengthSquare (energy : ℝ) (c : ℂ) (k : ℕ) (u : ℂ) : ℝ :=
  energy-2*(u^k*c).re

private theorem cleared {u : ℂ} (unit : ‖u‖=1) (c : ℂ) {k M : ℕ} (le : k≤M) :
    (((2*(u^k*c).re : ℝ) : ℂ))*u^M=c*u^(M+k)+conj c*u^(M-k) := by
  have norm : conj u*u=1 := by rw [Complex.conj_mul',unit]; norm_num
  have split : u^M=u^(M-k)*u^k := by rw [← pow_add,Nat.sub_add_cancel le]
  have cancel : u^M*(conj u)^k=u^(M-k) := by
    calc
      _ = u^(M-k)*(u^k*(conj u)^k) := by rw [← mul_assoc,← split]
      _ = _ := by rw [← mul_pow,mul_comm u (conj u),norm,one_pow,mul_one]
  rw [← Complex.add_conj,map_mul,map_pow]
  calc
    _ = c*(u^M*u^k)+conj c*(u^M*(conj u)^k) := by ring
    _ = _ := by rw [← pow_add,cancel]

private noncomputable def relation (k l : ℕ) (c d : ℂ) (energy : ℝ) : ℂ[X] :=
  monomial (k+k) c + monomial (k-k) (conj c) -
    (monomial (k+l) d + monomial (k-l) (conj d)) - monomial k (energy:ℂ)

private theorem relation_ne {k l : ℕ} (higher : l<k) {c : ℂ} (nonzero : c≠0)
    (d : ℂ) (energy : ℝ) : relation k l c d energy≠0 := by
  intro vanish
  have eq := congrArg (fun q : ℂ[X] => q.coeff (k+k)) vanish
  have h1 : k-k≠k+k := by omega
  have h2 : k+l≠k+k := by omega
  have h3 : k-l≠k+k := by omega
  have h4 : k≠k+k := by omega
  apply nonzero
  simpa only [relation,coeff_sub,coeff_add,coeff_monomial,ite_self,if_pos rfl,if_pos True.intro,
    if_neg h1,if_neg h2,if_neg h3,if_neg h4,add_zero,sub_zero,zero_add,coeff_zero] using eq

private theorem root_of_coincidence {u : ℂ} (unit : ‖u‖=1) {k l : ℕ} (low : l≤k)
    {c d : ℂ} {e f : ℝ} (same : lengthSquare e c k u=lengthSquare f d l u) :
    (relation k l c d (e-f)).IsRoot u := by
  have realEq : 2*(u^k*c).re-2*(u^l*d).re=e-f := by unfold lengthSquare at same; linarith
  have eq : (((2*(u^k*c).re:ℝ):ℂ)-((2*(u^l*d).re:ℝ):ℂ))*u^k=((e-f:ℝ):ℂ)*u^k := by
    exact congrArg (fun z : ℂ => z*u^k) (by exact_mod_cast realEq)
  rw [sub_mul,cleared unit c (le_refl k),cleared unit d low] at eq
  apply IsRoot.def.mpr
  simp only [relation,eval_sub,eval_add,eval_monomial]
  exact sub_eq_zero.mpr eq

/-- Harmonics of different rotation speeds can coincide only at finitely
many unit phases. The lower frequency can be zero and its coefficient can vanish. -/
theorem finite_coincidences {k l : ℕ} (higher : l<k) {c : ℂ} (nonzero : c≠0)
    (d : ℂ) (e f : ℝ) :
    {u : ℂ | ‖u‖=1 ∧ lengthSquare e c k u=lengthSquare f d l u}.Finite := by
  apply (Polynomial.finite_setOfPred_isRoot (relation_ne higher nonzero d (e-f))).subset
  intro u hu
  exact root_of_coincidence hu.1 higher.le hu.2

private theorem relation_ne_same {k : ℕ} (positive : 0<k) {c d : ℂ} (different : c≠d)
    (energy : ℝ) : relation k k c d energy≠0 := by
  intro vanish
  have eq := congrArg (fun q : ℂ[X] => q.coeff (k+k)) vanish
  have h1 : k-k≠k+k := by omega
  have h2 : k≠k+k := by omega
  have equal : c-d=0 := by
    simpa only [relation,coeff_sub,coeff_add,coeff_monomial,if_pos rfl,if_pos True.intro,if_neg h1,if_neg h2,
      add_zero,sub_zero,coeff_zero] using eq
  exact different (sub_eq_zero.mp equal)

/-- The whole row of a moving harmonic is its positive frequency, real
energy and nonzero complex coefficient. Outside finitely many phases
two different valid rows have different values. -/
abbrev Row := ℕ × (ℝ × ℂ)

noncomputable def rowValue (u : ℂ) (h : Row) : ℝ := lengthSquare h.2.1 h.2.2 h.1 u

theorem finite_distinct {x y : Row} (xp : 0<x.1) (xc : x.2.2≠0) (yc : y.2.2≠0) (ne : x≠y) :
    {u : ℂ | ‖u‖=1 ∧ rowValue u x=rowValue u y}.Finite := by
  obtain ⟨k,e,c⟩ := x
  obtain ⟨l,f,d⟩ := y
  change 0<k at xp
  change c≠0 at xc
  change d≠0 at yc
  change ( {u : ℂ | ‖u‖=1 ∧ lengthSquare e c k u=lengthSquare f d l u} ).Finite
  rcases lt_trichotomy k l with less|eq|greater
  · apply (finite_coincidences less yc c f e).subset
    exact fun _ h => ⟨h.1,h.2.symm⟩
  · subst l
    by_cases cd : c=d
    · subst d
      have ef : e≠f := fun h => ne (h ▸ rfl)
      apply (Set.finite_empty : (∅ : Set ℂ).Finite).subset
      intro u hu
      have h := hu.2
      unfold lengthSquare at h
      exact (ef (by linarith)).elim
    · apply (Polynomial.finite_setOfPred_isRoot (relation_ne_same xp cd (e-f))).subset
      exact fun _ h => root_of_coincidence h.1 (le_refl k) h.2
  · exact finite_coincidences greater xc d e f

theorem exact_image_card (T : Finset Row) (valid : ∀ h∈T,0<h.1 ∧ h.2.2≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E → (T.image (rowValue u)).card=T.card := by
  classical
  let bad (p : Row × Row) : Set ℂ := {u | ‖u‖=1 ∧ rowValue u p.1=rowValue u p.2}
  have finite (p : ↥T.offDiag) : (bad p.val).Finite := by
    obtain ⟨x,y,ne⟩ := Finset.mem_offDiag.mp p.property
    exact finite_distinct (valid _ x).1 (valid _ x).2 (valid _ y).2 ne
  let E := T.offDiag.attach.biUnion (fun p => (finite p).toFinset)
  refine ⟨E,?_⟩
  intro u unit outside
  apply Finset.card_image_of_injOn
  intro x hx y hy hit
  by_contra ne
  let p : ↥T.offDiag := ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,ne⟩⟩
  exact outside (Finset.mem_biUnion.mpr ⟨p,Finset.mem_attach _ _,(finite p).mem_toFinset.mpr ⟨unit,hit⟩⟩)

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.finite_coincidences
#print axioms Erdos132.RotationFrequencies.finite_distinct
#print axioms Erdos132.RotationFrequencies.exact_image_card
