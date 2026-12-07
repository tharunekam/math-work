import SpecializedChart
import RotationDivisibility
import Mathlib.Topology.Order.IntermediateValue

namespace Erdos132.UnitaryCharacterGap

open DiameterArc OddPlaneTransport RotationDivisibility SpecializedReciprocals
open OMA.S_erdos_132 (rareDistances)

variable (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)

def unitary (h : R →+* ℂ) : Prop :=
  ∀ x (hx : x ∈ A) y (hy : y ∈ A) p (hp : p ∈ A) t (ht : t ∈ A)
    (ne : p ≠ t) (eq : dist x y = dist p t),
    ‖h ⟨(x-y)/(p-t),rot x hx y hy p hp t ht ne eq⟩‖ = 1

section Normalized
variable (zero : (0:ℂ) ∈ A) (one : (1:ℂ) ∈ A)
    (cap : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ 1) (few : (rareDistances (model A)).card ≤ 1)

theorem inverse_mem {x y : ℂ} (xa : x ∈ A) (ya : y ∈ A) : (x-y)⁻¹ ∈ R := by
  by_cases eq : x = y
  · simp [eq]
  · simpa only [one_div] using inverse_differences A R rot zero one cap few xa ya eq

theorem actual_gap (h : R →+* ℂ) (unit : unitary A R rot h) {a b : ℂ}
    (aa : a ∈ A) (ba : b ∈ A) :
    let v : R := ⟨(a-b)⁻¹,inverse_mem A R rot zero one cap few aa ba⟩
    h v = 0 ∨ 1 ≤ ‖h v‖ := by
  classical
  let I := {x // x ∈ model A}
  let z (i : I) : ℂ := e.symm i.val
  have inz (i : I) : z i ∈ A := inverse_member i.property
  have inject : Function.Injective z := by
    intro i j eq
    exact Subtype.ext (e.symm.injective eq)
  have mem (i j : I) := inverse_mem A R rot zero one cap few (inz i) (inz j)
  let s : Data I ℂ := specialized R h z inject mem
  have copies (i j l k : I) (ij : i ≠ j) (length : dist l.val k.val = dist i.val j.val) :
      ∃ γ : ℂ, ‖γ‖ = 1 ∧ s.r l k = γ * s.r i j := by
    have chart : dist (z i) (z j) = dist (z l) (z k) := by
      unfold z
      rw [e.symm.dist_map,e.symm.dist_map,length]
    have neq := inject.ne ij
    have diff : z l ≠ z k := by
      intro eq
      rw [eq,dist_self] at chart
      exact neq (dist_eq_zero.mp chart)
    let q : R := ⟨(z i-z j)/(z l-z k),rot _ (inz i) _ (inz j) _ (inz l) _ (inz k) diff chart⟩
    refine ⟨h q,unit _ (inz i) _ (inz j) _ (inz l) _ (inz k) diff chart,?_⟩
    change h ⟨(z l-z k)⁻¹,mem l k⟩ = h q * h ⟨(z i-z j)⁻¹,mem i j⟩
    rw [←map_mul]
    apply congrArg h
    apply Subtype.ext
    change (z l-z k)⁻¹ = ((z i-z j)/(z l-z k))*(z i-z j)⁻¹
    field_simp [sub_ne_zero.mpr diff,sub_ne_zero.mpr neq] <;> ring
  let idx (x : ℂ) (hx : x ∈ A) : I := ⟨e x,Finset.mem_image_of_mem _ hx⟩
  have zidx (x : ℂ) (hx : x ∈ A) : z (idx x hx) = x := e.symm_apply_apply _
  have anchor : ∃ (i j : I), dist i.val j.val=1 ∧ ‖s.r i j‖=1 := by
    refine ⟨idx 1 one,idx 0 zero,?_,?_⟩
    · change dist (e 1) (e 0)=1
      rw [e.dist_map]
      simp
    · have eq : (⟨(z (idx 1 one)-z (idx 0 zero))⁻¹,mem _ _⟩ : R)=1 := by
        apply Subtype.ext
        change (z (idx 1 one)-z (idx 0 zero))⁻¹=1
        rw [zidx,zidx,sub_zero,inv_one]
      change ‖h ⟨_,mem _ _⟩‖=1
      rw [eq,map_one,norm_one]
  have out := SpecializedChart.gap (model A) s copies anchor (diameter_mem A zero one cap) few
    (idx a aa) (idx b ba)
  have eq : (⟨(z (idx a aa)-z (idx b ba))⁻¹,mem _ _⟩ : R) =
      ⟨(a-b)⁻¹,inverse_mem A R rot zero one cap few aa ba⟩ := by
    apply Subtype.ext
    change (z (idx a aa)-z (idx b ba))⁻¹=(a-b)⁻¹
    rw [zidx,zidx]
  change h ⟨_,mem _ _⟩ = 0 ∨ 1 ≤ ‖h ⟨_,mem _ _⟩‖ at out
  rwa [eq] at out

end Normalized

theorem connected_nonzero {X : Type*} [TopologicalSpace X] {S : Set X}
    (pre : IsPreconnected S) (g : X → ℂ) (continuous : ContinuousOn g S)
    (gap : ∀ x ∈ S, g x = 0 ∨ 1 ≤ ‖g x‖) {a b : X}
    (ha : a ∈ S) (hb : b ∈ S) (witness : g a ≠ 0) : g b ≠ 0 := by
  intro zero
  have lower := (gap a ha).resolve_left witness
  have mid : (1/2 : ℝ) ∈ Set.Icc ‖g b‖ ‖g a‖ := by
    rw [zero,norm_zero]; constructor <;> linarith
  obtain ⟨x,hx,eq⟩ := pre.intermediate_value hb ha continuous.norm mid
  rcases gap x hx with z | ge
  · rw [z,norm_zero] at eq; norm_num at eq
  · linarith

#print axioms inverse_mem
#print axioms actual_gap
#print axioms connected_nonzero

end Erdos132.UnitaryCharacterGap
