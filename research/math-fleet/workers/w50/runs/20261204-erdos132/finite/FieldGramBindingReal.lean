import FieldGramBinding
import FieldHomogeneousCore
import SpectrumGeometry

namespace Erdos132.FieldReparam.Gram
open Erdos132.ReflectedSparse (Poly eval_mul eval_add eval_constant eval_sub equal_of_checked)
open Erdos132.ReflectedSpectrum (System Vanishes)
open Erdos132.FieldSpoke (Model)

local notation "valAt" => Erdos132.ReflectedSparse.eval

theorem eval_power (X : Nat → ℝ) (a : Poly) (n : Nat) :
    valAt X (power a n)=(valAt X a)^n := by
  induction n with
  | zero => simp [power,eval_constant]
  | succ n ih => simp only [power,eval_mul,ih,pow_succ]

theorem eval_hom (X : Nat → ℝ) (Z Q : Poly) (N : Nat) (cs : List Int) :
    valAt X (hom Z Q N cs)=homogeneous (valAt X Z) (valAt X Q) N cs := by
  induction cs generalizing N with
  | nil => rfl
  | cons c cs ih => simp only [hom,homogeneous,eval_add,eval_mul,eval_constant,eval_power,ih]

private theorem vanishing_product (X : Nat → ℝ) (ps : List Poly)
    (vanishes : valAt X (prod ps)=0) : ∃ p∈ps, valAt X p=0 := by
  induction ps with
  | nil => simp [prod,eval_constant] at vanishes
  | cons p ps ih =>
    rw [prod,eval_mul] at vanishes
    rcases mul_eq_zero.mp vanishes with hp|hs
    · exact ⟨p,List.mem_cons_self,hp⟩
    · obtain ⟨q,hq,vq⟩ := ih hs
      exact ⟨q,List.mem_cons_of_mem _ hq,vq⟩

theorem choose_branch {s : System} {weights : List Int} {choices : List Primitive}
    (ok : spectrumOK s weights choices=true) (X : Nat → ℝ)
    (zero : ∀ e∈s.equations, valAt X e.target=0) :
    ∃ h∈choices, valAt X (seed weights h)=0 := by
  have zeroTargets (a : Poly) (ha : a∈s.equations.map (·.target)) : valAt X a=0 := by
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ha
    exact zero e he
  unfold spectrumOK at ok
  cases eq : s.equations.map (·.target) with
  | nil => simp [eq] at ok
  | cons a rest =>
    cases rest with
    | cons b bs => simp [eq] at ok
    | nil =>
      simp only [eq] at ok
      have va : valAt X a=0 := zeroTargets a (by simp [eq])
      have same := equal_of_checked X ok
      obtain ⟨v,hv,zv⟩ := vanishing_product X _ (same.symm.trans va)
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hv
      exact ⟨h,hh,zv⟩

theorem eval_coordinate (X : Nat → ℝ) (weights : List Int) (h : Primitive)
    (r : Change) (k : Nat) :
    valAt X (coordinate weights h r k)=
      homogeneous ((h.leading:ℝ)*valAt X (linear 0 weights)) (valAt X (variableAt 0))
        (rawPower h+1) (r.oldPalette.getD k [])-
      (h.first:ℝ)*valAt X (variableAt k)*(valAt X (variableAt 0))^(rawPower h) := by
  simp only [coordinate,eval_sub,eval_hom,eval_mul,eval_constant,eval_power]

private theorem zero_at (X : Nat → ℝ) (ps : List Poly)
    (all : ∀ p∈ps,valAt X p=0) (k : Nat) : valAt X (ps.getD k [])=0 := by
  induction ps generalizing k with
  | nil => cases k <;> rfl
  | cons p ps ih =>
    cases k with
    | zero => exact all p List.mem_cons_self
    | succ k => exact ih (fun z hz => all z (List.mem_cons_of_mem _ hz)) k

theorem coordinate_equations {s : System} {prior : Poly} {weights : List Int}
    {h : Primitive} {r : Change} {m : Model}
    (ok : coordinatesOK s prior weights h r m=true) (X : Nat → ℝ)
    (zero : ∀ e∈s.equations,valAt X e.target=0) :
    ∀ k<4, (r.oldPalette.getD k []).length≤(rawPower h+1)+1 ∧
      homogeneous ((h.leading:ℝ)*valAt X (linear 0 weights)) (valAt X (variableAt 0))
        (rawPower h+1) (r.oldPalette.getD k [])=
      (h.first:ℝ)*valAt X (variableAt k)*(valAt X (variableAt 0))^(rawPower h) := by
  intro k hk
  have rows := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨fits,checked⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows k (List.mem_range.mpr hk))
  refine ⟨of_decide_eq_true fits,?_⟩
  apply sub_eq_zero.mp
  rw [←eval_coordinate]
  rw [←equal_of_checked X checked]
  apply zero_at
  intro p hp
  rcases List.mem_cons.mp hp with eq|from
  · subst p
    rfl
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp from
    exact zero e he

theorem seed_from_branch {s : System} {prior : Poly} {weights : List Int}
    {h : Primitive} {r : Change} {m : Model}
    (ok : coordinatesOK s prior weights h r m=true) (X : Nat → ℝ)
    (branch : valAt X (seed weights h)=0) : Vanishes X [prior] := by
  have check := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  intro p hp
  have eq : p=prior := by simpa using hp
  subst p
  exact (equal_of_checked X check).trans branch

end Erdos132.FieldReparam.Gram
#print axioms Erdos132.FieldReparam.Gram.eval_power
#print axioms Erdos132.FieldReparam.Gram.eval_hom
#print axioms Erdos132.FieldReparam.Gram.choose_branch
#print axioms Erdos132.FieldReparam.Gram.eval_coordinate
#print axioms Erdos132.FieldReparam.Gram.coordinate_equations
#print axioms Erdos132.FieldReparam.Gram.seed_from_branch
