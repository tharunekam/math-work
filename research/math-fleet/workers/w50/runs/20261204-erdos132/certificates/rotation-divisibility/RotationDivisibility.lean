import CongruenceDiameter
import OddPlaneTransport

namespace Erdos132.RotationDivisibility

open OddPlaneTransport MarkedCoreTransfer
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- All rotations between two realized, equally long displacements lie in R. -/
def containsRotations (A : Finset ℂ) (R : Subring ℂ) : Prop :=
  ∀x∈A,∀y∈A,∀p∈A,∀t∈A,p≠t → dist x y=dist p t → (x-y)/(p-t)∈R

def classes (R : Subring ℂ) (v : ℂ) : Setoid ℂ where
  r x y := (x-y)/v∈R
  iseqv := {
    refl := fun x => by simp
    symm := fun {x y} h => by
      have eq : (y-x)/v = -((x-y)/v) := by ring
      rw [eq];exact R.neg_mem h
    trans := fun {x y z} h k => by
      have eq : (x-z)/v=(x-y)/v+(y-z)/v := by ring
      rw [eq];exact R.add_mem h k }

theorem copy (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    {x y p t v : ℂ} (xa : x∈A) (ya : y∈A) (pa : p∈A) (ta : t∈A) (ne : p≠t)
    (length : dist x y=dist p t) (known : (p-t)/v∈R) : (x-y)/v∈R := by
  have r := rot x xa y ya p pa t ta ne length
  have eq : (x-y)/v=((x-y)/(p-t))*((p-t)/v) := by
    rw [div_eq_mul_inv (x-y) (p-t),div_eq_mul_inv (p-t) v,div_eq_mul_inv (x-y) v]
    calc
      _ = (x-y)*((p-t)⁻¹*(p-t))*v⁻¹ := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr ne),mul_one]
      _ = _ := by ring
  rw [eq]
  exact R.mul_mem r known

theorem rare_multiple (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    {a b : ℂ} (aa : a∈A) (ba : b∈A) (ab : a≠b) :
    ∃d∈rareDistances (model A),∃x∈A,∃y∈A,dist x y=d ∧ (x-y)/(a-b)∈R := by
  classical
  let v := a-b
  let C := classes R v
  let tag (p : Plane) := Quotient.mk C (e.symm p)
  let good (d : ℝ) := ∃x∈A,∃y∈A,dist x y=d ∧ (x-y)/v∈R
  have tags (x y : Plane) : tag x=tag y ↔ (e.symm x-e.symm y)/v∈R :=
    ⟨fun h => Quotient.exact h,fun h => Quotient.sound h⟩
  have detect (x : Plane) (xa : x∈model A) (y : Plane) (ya : y∈model A) (ne : x≠y) :
      good (dist x y) ↔ tag x=tag y := by
    have ex := inverse_member xa
    have ey := inverse_member ya
    rw [tags]
    constructor
    · rintro ⟨p,pa,t,ta,eq,h⟩
      have diff : p≠t := by rintro rfl;have h : dist x y=0 := by simpa only [dist_self] using eq.symm;exact ne (dist_eq_zero.mp h)
      exact copy A R rot ex ey pa ta diff ((e.symm.dist_map x y).trans eq.symm) h
    · intro h
      exact ⟨e.symm x,ex,e.symm y,ey,e.symm.dist_map x y,h⟩
  apply CongruenceDiameter.exists_rare_of_collision (model A) tag good detect
  refine ⟨e a,Finset.mem_image_of_mem _ aa,e b,Finset.mem_image_of_mem _ ba,e.injective.ne ab,?_⟩
  apply (tags _ _).mpr
  simp only [e.symm_apply_apply,v,div_self (sub_ne_zero.mpr ab),R.one_mem]

theorem diameter_mem (A : Finset ℂ) (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A)
    (cap : ∀x∈A,∀y∈A,dist x y≤1) : 1∈rareDistances (model A) := by
  classical
  have seen : (1:ℝ)∈spectrum (model A) := Finset.mem_image.mpr
    ⟨(e 1,e 0),Finset.mem_offDiag.mpr ⟨Finset.mem_image_of_mem _ one,Finset.mem_image_of_mem _ zero,
      e.injective.ne one_ne_zero⟩,by rw [e.dist_map];simp⟩
  refine Finset.mem_filter.mpr ⟨seen,by norm_num,?_⟩
  apply CongruenceDiameter.class_diameter_bound (model A) (fun _ => ()) 1 (by norm_num)
  · intro x hx y hy _
    have h := cap _ (inverse_member hx) _ (inverse_member hy)
    rwa [e.symm.dist_map] at h
  · intros;rfl

theorem inverse_differences (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A) (cap : ∀x∈A,∀y∈A,dist x y≤1)
    (few : (rareDistances (model A)).card≤1) {a b : ℂ} (aa : a∈A) (ba : b∈A) (ab : a≠b) :
    1/(a-b)∈R := by
  obtain ⟨d,hd,p,pa,t,ta,dist_eq,known⟩ := rare_multiple A R rot aa ba ab
  have de := Finset.card_le_one.mp few d hd 1 (diameter_mem A zero one cap)
  have pt : dist p t=1 := dist_eq.trans de
  have ne : p≠t := by rintro rfl;simp at pt
  have eq : dist (1:ℂ) 0=dist p t := by simp [pt]
  simpa only [sub_zero] using copy A R rot one zero pa ta ne eq known

theorem lens_units {R : Subring ℂ} {z : ℂ} (nz : z≠0) (no : z≠1)
    (left : 1/z∈R) (right : 1/(1-z)∈R) :
    (1-z)/z∈R ∧ z/(1-z)∈R ∧ ((1-z)/z)*(z/(1-z))=1 := by
  have n1 : 1-z≠0 := sub_ne_zero.mpr no.symm
  have l : (1-z)/z=1/z-1 := by field_simp [nz]
  have r : z/(1-z)=1/(1-z)-1 := by field_simp [n1] <;> ring
  exact ⟨by rw [l];exact R.sub_mem left R.one_mem,by rw [r];exact R.sub_mem right R.one_mem,by field_simp [n1,nz]⟩

theorem bisector (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (zero : (0:ℂ)∈A) (one : (1:ℂ)∈A) (cap : ∀x∈A,∀y∈A,dist x y≤1)
    (few : (rareDistances (model A)).card≤1)
    (unit : ∀u∈R,∀v∈R,u*v=1 → ‖u‖=1) {z : ℂ} (za : z∈A) (nz : z≠0) (no : z≠1) :
    dist z 0=dist z 1 := by
  have left : 1/z∈R := by simpa only [sub_zero] using inverse_differences A R rot zero one cap few za zero nz
  have right := inverse_differences A R rot zero one cap few one za no.symm
  obtain ⟨u,v,uv⟩ := lens_units nz no left right
  have norm := unit _ u _ v uv
  rw [norm_div] at norm
  have nn : ‖z‖≠0 := by simpa using nz
  have eq := (div_eq_iff nn).mp norm
  rw [one_mul] at eq
  simpa only [dist_zero_right,dist_comm z 1,dist_eq_norm] using eq.symm

#print axioms copy
#print axioms rare_multiple
#print axioms diameter_mem
#print axioms inverse_differences
#print axioms lens_units
#print axioms bisector

end Erdos132.RotationDivisibility