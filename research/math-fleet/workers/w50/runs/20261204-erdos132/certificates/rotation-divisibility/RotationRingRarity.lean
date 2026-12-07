import BisectorRarity
import OddSimilarity

namespace Erdos132.RotationRingRarity

open OddPlaneTransport MarkedCoreTransfer RotationDivisibility
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

def normalize (a b z : ℂ) := (z-a)/(b-a)

theorem gap (a b x y : ℂ) : normalize a b x-normalize a b y=(x-y)/(b-a) := by
  unfold normalize
  rw [←sub_div]
  congr 1
  ring

theorem length (a b x y : ℂ) :
    dist (normalize a b x) (normalize a b y)=dist x y/‖b-a‖ := by
  simp only [dist_eq_norm,gap,norm_div]

theorem injective {a b : ℂ} (ne : a≠b) : Function.Injective (normalize a b) := by
  intro x y h
  have g := gap a b x y
  rw [h,sub_self] at g
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp g.symm).resolve_right (sub_ne_zero.mpr ne.symm))

theorem normalized_rotations {A : Finset ℂ} {a b : ℂ} (ne : a≠b) {R : Subring ℂ}
    (src : containsRotations A R) : containsRotations (A.image (normalize a b)) R := by
  intro x hx y hy p hp t ht different same
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ht
  have pt : p≠t := fun e => different (congrArg _ e)
  have n : b-a≠0 := sub_ne_zero.mpr ne.symm
  have rn : ‖b-a‖≠0 := by simpa using n
  rw [length,length] at same
  have eq : dist x y=dist p t := by
    have scaled := congrArg (fun v : ℝ => v*‖b-a‖) same
    simpa only [div_mul_cancel₀ _ rn] using scaled
  have ratio : (normalize a b x-normalize a b y)/(normalize a b p-normalize a b t)=(x-y)/(p-t) := by
    rw [gap,gap]
    field_simp [n,sub_ne_zero.mpr pt]
  rw [ratio]
  exact src _ hx _ hy _ hp _ ht pt eq

theorem transfer (A : Finset ℂ) {a b : ℂ} (ne : a≠b) :
    (rareDistances (model (A.image (normalize a b)))).card≤(rareDistances (model A)).card := by
  classical
  let f (v : Plane) := e (normalize a b (e.symm v))
  have fi : Function.Injective f := e.injective.comp ((injective ne).comp e.symm.injective)
  have n : 0<‖b-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have sc (x y : Plane) : dist (f x) (f y)=‖b-a‖⁻¹*dist x y := by
    change dist (e _) (e _)=_
    rw [e.dist_map,length,e.symm.dist_map,div_eq_mul_inv,mul_comm]
  have congruent : (model A).image f=model (A.image (normalize a b)) := by
    ext v
    simp [model,Finset.image_image,Function.comp_def,f]
  have bound := OddSimilarity.pullback (model A) f fi (inv_pos.mpr n) sc
  rwa [congruent] at bound

theorem complex (A : Finset ℂ) (R : Subring ℂ) (rot : containsRotations A R)
    (unit : ∀u∈R,∀v∈R,u*v=1 → ‖u‖=1) (five : 5≤A.card) : 2≤(rareDistances (model A)).card := by
  classical
  obtain ⟨x,hx,y,hy,diff⟩ := Finset.one_lt_card.mp (by omega : 1<A.card)
  have some : A.offDiag.Nonempty := ⟨(x,y),Finset.mem_offDiag.mpr ⟨hx,hy,diff⟩⟩
  obtain ⟨⟨a,b⟩,pair,best⟩ := Finset.exists_max_image A.offDiag (fun p => dist p.1 p.2) some
  obtain ⟨aa,ba,ne⟩ := Finset.mem_offDiag.mp pair
  have nn : b-a≠0 := sub_ne_zero.mpr ne.symm
  have np : 0<‖b-a‖ := norm_pos_iff.mpr nn
  let B := A.image (normalize a b)
  have zero : (0:ℂ)∈B := Finset.mem_image.mpr ⟨a,aa,by simp [normalize]⟩
  have one : (1:ℂ)∈B := Finset.mem_image.mpr ⟨b,ba,by simp [normalize,nn]⟩
  have cap (v : ℂ) (hv : v∈B) (w : ℂ) (hw : w∈B) : dist v w≤1 := by
    obtain ⟨i,ia,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,ja,rfl⟩ := Finset.mem_image.mp hw
    by_cases eq : i=j
    · simp [eq]
    · rw [length,div_le_one np]
      have g := best (i,j) (Finset.mem_offDiag.mpr ⟨ia,ja,eq⟩)
      change dist i j≤dist a b at g
      calc
        dist i j≤dist a b := g
        _ = ‖b-a‖ := (dist_comm a b).trans (dist_eq_norm b a)
  have count : B.card=A.card := Finset.card_image_of_injective _ (injective ne)
  exact (BisectorRarity.two B R (normalized_rotations ne rot) zero one cap (by omega) unit).trans (transfer A ne)

/-- The first Erdős 132 conclusion in its native real Euclidean plane,
with only the condition on the ring of actual equal-length rotations. -/
theorem canonical (S : Finset Plane) (R : Subring ℂ) (rot : containsRotations (complexSites S) R)
    (unit : ∀u∈R,∀v∈R,u*v=1 → ‖u‖=1) (five : 5≤S.card) : 2≤(rareDistances S).card := by
  have count := model_count (complexSites S)
  rw [model_inverse] at count
  simpa only [model_inverse] using complex (complexSites S) R rot unit (by omega)

#print axioms gap
#print axioms length
#print axioms injective
#print axioms normalized_rotations
#print axioms transfer
#print axioms complex
#print axioms canonical

end Erdos132.RotationRingRarity