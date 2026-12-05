import RotationCoincidence
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Erdos132.GenericRotationSpectrum

open Finset Erdos132.RotationExceptions
open scoped Classical ComplexConjugate

/-- Two algebraic candidates for Re(u z)=t on the unit circle. -/
noncomputable def phases (z : ℂ) (t : ℝ) : Finset ℂ :=
  {(⟨t,Real.sqrt (‖z‖^2-t^2)⟩ : ℂ)/z,(⟨t,-Real.sqrt (‖z‖^2-t^2)⟩ : ℂ)/z}

theorem phases_card (z : ℂ) (t : ℝ) : (phases z t).card ≤ 2 := by
  unfold phases
  exact (card_insert_le _ _).trans (by simp)

theorem mem_phases {u z : ℂ} {t : ℝ} (nz : z≠0) (hu : ‖u‖=1) (real : (u*z).re=t) :
    u∈phases z t := by
  have H : ‖u*z‖^2=‖z‖^2 := by rw [norm_mul,hu,one_mul]
  rw [← Complex.normSq_eq_norm_sq (u*z),Complex.normSq_apply,real] at H
  have rad : ‖z‖^2-t^2=(u*z).im^2 := by nlinarith only [H]
  unfold phases
  by_cases pos : 0≤(u*z).im
  · apply mem_insert.mpr
    left
    apply (eq_div_iff nz).mpr
    apply Complex.ext real
    change (u*z).im = Real.sqrt (‖z‖^2-t^2)
    rw [rad,Real.sqrt_sq pos]
  · apply mem_insert.mpr
    right
    apply mem_singleton.mpr
    apply (eq_div_iff nz).mpr
    apply Complex.ext real
    change (u*z).im = -Real.sqrt (‖z‖^2-t^2)
    rw [rad,Real.sqrt_sq_eq_abs,abs_of_neg (lt_of_not_ge pos),neg_neg]

/-- Invariant of an ordered cross edge (fixed template first). -/
noncomputable def signature (e : ℂ × ℂ) : ℝ × ℂ := (energy e.1 e.2, coefficient e.1 e.2)

noncomputable def signatures (A B : Finset ℂ) : Finset (ℝ × ℂ) :=
  (A ×ˢ B).image signature

noncomputable def cross (A B : Finset ℂ) (u : ℂ) : Finset ℝ :=
  (A ×ˢ B).image (fun e => ‖e.1-u*e.2‖)

/-- Evaluating a signature returns the squared cross length. -/
noncomputable def value (u : ℂ) (s : ℝ × ℂ) : ℝ := s.1-2*(u*s.2).re

theorem value_signature (u : ℂ) (unit : ‖u‖=1) (e : ℂ × ℂ) :
    ‖e.1-u*e.2‖^2=value u (signature e) := by
  simpa only [value,signature,energy,coefficient,mul_assoc] using rotate_norm_sq e.1 e.2 u unit

/-- All potential exceptional phases are given explicitly by pairs of
distinct signatures. Repeated points and zero coefficients require no exclusion. -/
noncomputable def exceptional (D : Finset (ℝ × ℂ)) : Finset ℂ :=
  D.offDiag.biUnion (fun q => phases (q.1.2-q.2.2) ((q.1.1-q.2.1)/2))

theorem exceptional_card (D : Finset (ℝ × ℂ)) : (exceptional D).card ≤ D.offDiag.card*2 := by
  unfold exceptional
  exact card_biUnion_le_card_mul _ _ 2 (fun q _ => phases_card _ _)

theorem value_injective {D : Finset (ℝ × ℂ)} {u : ℂ} (unit : ‖u‖=1)
    (outside : u∉exceptional D) : Set.InjOn (value u) D := by
  intro s hs t ht eq
  by_contra hne
  change s.1-2*(u*s.2).re=t.1-2*(u*t.2).re at eq
  by_cases coeff : s.2=t.2
  · apply hne
    apply Prod.ext ?_ coeff
    rw [coeff] at eq
    linarith only [eq]
  · apply outside
    apply mem_biUnion.mpr
    refine ⟨(s,t),mem_offDiag.mpr ⟨hs,ht,hne⟩,?_⟩
    apply mem_phases (sub_ne_zero.mpr coeff) unit
    change (u*(s.2-t.2)).re=(s.1-t.1)/2
    rw [mul_sub,Complex.sub_re]
    linarith only [eq]

/-- The equality relation on individual cross edges stabilizes to equality of
the displayed real and complex invariants. -/
theorem edges_iff {A B : Finset ℂ} {u : ℂ} (unit : ‖u‖=1)
    (outside : u∉exceptional (signatures A B)) {e f : ℂ × ℂ}
    (he : e∈A ×ˢ B) (hf : f∈A ×ˢ B) :
    ‖e.1-u*e.2‖=‖f.1-u*f.2‖ ↔ signature e=signature f := by
  have H := value_injective unit outside
  constructor
  · intro eq
    apply H (mem_image_of_mem signature he) (mem_image_of_mem signature hf)
    rw [← value_signature u unit e,← value_signature u unit f,eq]
  · intro eq
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [value_signature u unit e,value_signature u unit f,eq]

/-- Every individual multiplicity in the cross-edge multiset is determined by
its signature, before taking the cardinality of the distance spectrum. -/
theorem fiber_eq {A B : Finset ℂ} {u : ℂ} (unit : ‖u‖=1)
    (outside : u∉exceptional (signatures A B)) {e : ℂ × ℂ} (he : e∈A ×ˢ B) :
    (A ×ˢ B).filter (fun f => ‖f.1-u*f.2‖=‖e.1-u*e.2‖) =
      (A ×ˢ B).filter (fun f => signature f=signature e) := by
  apply filter_congr
  intro f hf
  exact edges_iff unit outside hf he

/-- Squaring all realized lengths identifies their finite set with the image
of all distinct signatures at every unit phase, including exceptional phases. -/
theorem card_value_image (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1) :
    (cross A B u).card=((signatures A B).image (value u)).card := by
  classical
  have images : ((cross A B u).image (fun d => d^2))=(signatures A B).image (value u) := by
    unfold cross signatures
    simp only [image_image]
    apply image_congr
    intro e _
    exact value_signature u unit e
  have nonneg {d : ℝ} (h : d∈cross A B u) : 0≤d := by
    obtain ⟨e,_,rfl⟩ := mem_image.mp h
    exact norm_nonneg _
  have inj : Set.InjOn (fun d : ℝ => d^2) (cross A B u) := by
    intro x hx y hy h
    exact (sq_eq_sq₀ (nonneg hx) (nonneg hy)).mp h
  calc
    _ = ((cross A B u).image (fun d => d^2)).card := (card_image_of_injOn inj).symm
    _ = ((signatures A B).image (value u)).card := congrArg card images

/-- Exact cardinality of the ordinary, unsquared cross spectrum of any two
finite templates off a single explicit finite exceptional set. -/
theorem exact_card (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1)
    (outside : u∉exceptional (signatures A B)) :
    (cross A B u).card=(signatures A B).card := by
  exact (card_value_image A B unit).trans (card_image_of_injOn (value_injective unit outside))

end Erdos132.GenericRotationSpectrum

#print axioms Erdos132.GenericRotationSpectrum.mem_phases
#print axioms Erdos132.GenericRotationSpectrum.exceptional_card
#print axioms Erdos132.GenericRotationSpectrum.edges_iff
#print axioms Erdos132.GenericRotationSpectrum.fiber_eq
#print axioms Erdos132.GenericRotationSpectrum.card_value_image
#print axioms Erdos132.GenericRotationSpectrum.exact_card
