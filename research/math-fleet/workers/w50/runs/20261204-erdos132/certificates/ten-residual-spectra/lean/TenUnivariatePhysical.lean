import TenUnivariateCore
import SpectrumGeometry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace Erdos132.TenUnivariate
open Erdos132.ReflectedSparse (Poly eval eval_add eval_mul eval_constant eval_sub eval_zero)
open Erdos132.ReflectedSpectrum (System Vanishes)
open Erdos132.ReflectedPattern (assign colour)
open Erdos132.PlanarGram (Plane sqDist)

noncomputable def horner (t : ℝ) : List ℤ → ℝ
  | [] => 0
  | c::cs => (c : ℝ) + t * horner t cs

private theorem eval_power (X : ℕ → ℝ) (p : Poly) (n : ℕ) :
    eval X (power p n) = (eval X p)^n := by
  induction n with
  | zero => simp [power,eval_constant]
  | succ n ih => rw [power,eval_mul,ih,pow_succ]; exact mul_comm _ _

private theorem eval_homogeneous (X : ℕ → ℝ) (t u : Poly) (hu : eval X u ≠ 0)
    (cs : List ℤ) (positive : 0 < cs.length) :
    eval X (homogeneous t u cs) =
      (eval X u)^(cs.length-1) * horner (eval X t / eval X u) cs := by
  induction cs with
  | nil => simp at positive
  | cons c cs ih =>
    cases cs with
    | nil => simp [homogeneous,horner,eval_add,eval_mul,eval_constant,power,eval]
    | cons d ds =>
      have tail := ih (by simp)
      rw [homogeneous,eval_add,eval_mul,eval_constant,eval_power,eval_mul,tail]
      change (c : ℝ) * (eval X u)^(ds.length+1) +
          eval X t * ((eval X u)^ds.length * horner (eval X t / eval X u) (d::ds)) =
        (eval X u)^(ds.length+1) *
          ((c : ℝ) + eval X t / eval X u * horner (eval X t / eval X u) (d::ds))
      rw [pow_succ]
      field_simp [hu] <;> ring

private theorem get_zero {X : ℕ → ℝ} {bank : List Poly} (h : Vanishes X bank) (i : ℕ) :
    eval X (bank.getD i []) = 0 := by
  induction bank generalizing i with
  | nil => cases i <;> rfl
  | cons p ps ih =>
    cases i with
    | zero => exact h p (.head _)
    | succ i => exact ih (fun q hq => h q (.tail _ hq)) i

private theorem linked {bank : List Poly} {r : Row} {law : Poly} {X : ℕ → ℝ}
    (valid : link bank r law=true) (vanish : Vanishes X bank) :
    2 ≤ r.coefficients.length ∧ 0 < r.denominator ∧ eval X law = 0 := by
  obtain ⟨bounds,equal⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨_,den,size⟩ := of_decide_eq_true bounds
  have z := eval_zero X equal
  rw [eval_sub,eval_mul,eval_constant,get_zero vanish,mul_zero,sub_zero] at z
  exact ⟨size,den,z⟩

theorem Model.root_value {m : Model} {bank : List Poly} {X : ℕ → ℝ}
    (valid : m.checked bank=true) (vanish : Vanishes X bank) (unit : eval X (hue 0)≠0) :
    horner (eval X (hue m.generator) / eval X (hue 0)) m.root.coefficients = 0 := by
  obtain ⟨size,_,z⟩ := linked (Bool.and_eq_true_iff.mp valid).1 vanish
  rw [rootLaw,eval_homogeneous _ _ _ unit _ (by omega)] at z
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero _ unit)

theorem Model.length_value {m : Model} {bank : List Poly} {X : ℕ → ℝ}
    (valid : m.checked bank=true) (vanish : Vanishes X bank) (unit : eval X (hue 0)≠0)
    (i : Fin m.lengths.length) :
    ((m.lengths[i.val]).denominator : ℝ) * (eval X (hue i.val) / eval X (hue 0)) =
      horner (eval X (hue m.generator) / eval X (hue 0)) (m.lengths[i.val]).coefficients := by
  let r := m.lengths[i.val]
  have item := List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).2 i.val
    (List.mem_range.mpr i.isLt)
  have lnk : link bank r (lengthLaw m.generator i.val r) = true := by
    simpa [r,List.getElem?_eq_getElem i.isLt] using item
  obtain ⟨size,_,z⟩ := linked lnk vanish
  rw [lengthLaw,eval_sub,rootLaw,eval_homogeneous _ _ _ unit _ (by omega),
    eval_mul,eval_constant,eval_mul,eval_power] at z
  let u := eval X (hue 0)
  let a := eval X (hue i.val)
  let v := horner (eval X (hue m.generator)/u) r.coefficients
  have shift : r.coefficients.length-1 = (r.coefficients.length-2)+1 := by omega
  rw [shift,pow_succ] at z
  change u^(r.coefficients.length-2)*u*v - (r.denominator : ℝ)*(a*u^(r.coefficients.length-2))=0 at z
  have factored : u^(r.coefficients.length-2)*(u*v-(r.denominator : ℝ)*a)=0 := by
    linear_combination z
  have balance := sub_eq_zero.mp ((mul_eq_zero.mp factored).resolve_left (pow_ne_zero _ unit))
  change (r.denominator : ℝ)*(a/u)=v
  rw [← mul_div_assoc,← balance]
  field_simp [unit]

/-- The first identities are consequences of planar mixed Gram minors. The second
list consists only of polynomial multiples and sums of previous identities. -/
theorem physical_bank (base derived : System) [NeZero base.palette] (hk : base.palette ≤ 8)
    (baseOK : base.checkedAt 10=true)
    (nextOK : derived.checkedFrom 10 (base.equations.map (fun e=>e.target))=true)
    (empty : derived.codes=[]) (units : derived.equations.all (fun e=>e.nonzeroFactors.isEmpty)=true)
    (p : Fin 10 → Plane) (x : Fin base.palette → ℝ) (inj : Function.Injective x)
    (nz : ∀ i, x i≠0)
    (edges : ∀ i j, i<j → sqDist (p i) (p j)=x (colour (k:=base.palette) base.word i j)) :
    Vanishes (assign x) (derived.equations.map (fun e=>e.target)) := by
  have prior : Vanishes (assign x) (base.equations.map (fun e=>e.target)) := by
    intro t ht
    obtain ⟨e,member,rfl⟩ := List.mem_map.mp ht
    exact base.realizationAt hk baseOK p x inj nz edges e member
  have chain := (Bool.and_eq_true_iff.mp nextOK).2
  rw [empty] at chain
  simp only [List.map_nil,List.append_nil] at chain
  intro t ht
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp ht
  apply Erdos132.ReflectedSpectrum.chain_forces chain prior _ e he
  intro r hr f hf
  have h := List.all_eq_true.mp units r hr
  cases eq : r.nonzeroFactors with
  | nil => simp [eq] at hf
  | cons g gs => simp [eq] at h

end Erdos132.TenUnivariate

#print axioms Erdos132.TenUnivariate.Model.root_value
#print axioms Erdos132.TenUnivariate.Model.length_value
#print axioms Erdos132.TenUnivariate.physical_bank
