import ThreeUnmatchedConcentric
import AngularChordMultiplicity

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical Pointwise
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.CircleRootEnclosure (units encode)
open Erdos132.RegularCoreRecognition (relative relative_norm relative_chord)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Each angular representation of a non-antipodal chord provides its own unordered pair. -/
theorem nonantipodal_quotient_multiplicity {S T : Finset Plane} {O : Plane} {R : ℝ}
    (sub : T⊆S) (positive : 0<R) (circle : ∀z∈T,dist O z=R)
    {x y : Plane} (hx : x∈T) (hy : y∈T) (apart : x≠y) (notDiameter : dist x y≠2*R) :
    2*T.card≤(units T O / units T O).card+pairMultiplicity S (dist x y) := by
  classical
  let X := units T O
  let q := encode O x/encode O y
  have ny := (relative_norm O y).trans (circle y hy)
  have nz : relative O y≠0 := norm_ne_zero_iff.mp (ny.trans_ne positive.ne')
  have tag : dist x y=R*‖(q:ℂ)-1‖ := by
    change dist x y=R*‖((encode O x/encode O y : ℂˣ):ℂ)-1‖
    rw [Units.val_div_eq_div_val,CircleRootEnclosure.value positive circle hx,
      CircleRootEnclosure.value positive circle hy,←relative_chord O x y]
    have form : relative O x-relative O y=(relative O x/relative O y-1)*relative O y := by
      field_simp [nz] <;> ring
    rw [form,norm_mul,ny,mul_comm]
  have notSelf : q≠q⁻¹ := by
    intro self
    have h : q*q=1 := by simpa using congrArg (fun z : ℂˣ=>q*z) self
    have complexEq : (q:ℂ)*(q:ℂ)=1 := by
      simpa only [Units.val_mul,Units.val_one] using congrArg (fun z : ℂˣ=>(z:ℂ)) h
    have product : ((q:ℂ)-1)*((q:ℂ)+1)=0 := by
      calc
        _ = (q:ℂ)*(q:ℂ)-1 := by ring
        _ = 0 := by rw [complexEq,sub_self]
    rcases mul_eq_zero.mp product with one|minus
    · have same : (q:ℂ)=1 := sub_eq_zero.mp one
      have zero : dist x y=0 := by rw [tag,same,sub_self,norm_zero,mul_zero]
      exact apart (dist_eq_zero.mp zero)
    · have anti : (q:ℂ)=-1 := by linear_combination minus
      have two : ‖(-1:ℂ)-1‖=2 := by rw [show (-1:ℂ)-1=-(2:ℂ) by ring,norm_neg]; norm_num
      exact notDiameter (by rw [tag,anti,two,mul_comm])
  have ux : encode O x∈X := mem_image_of_mem _ hx
  have uy : encode O y∈X := mem_image_of_mem _ hy
  have multiplicity := CircleMajority.quotient_representations X ux uy
  change 2*X.card≤(X/X).card+(CircleMajority.partners X q).card at multiplicity
  have count := AngularChordMultiplicity.partners_le_pairs sub positive circle q notSelf
  change (CircleMajority.partners X q).card≤pairMultiplicity S (R*‖(q:ℂ)-1‖) at count
  rw [←tag] at count
  have n : X.card=T.card := CircleRootEnclosure.units_card positive circle
  change 2*T.card≤(X/X).card+pairMultiplicity S (dist x y)
  omega

/-- A non-antipodal chord of a finite physical circle has many unordered
presentations when the circle determines few different lengths. -/
theorem nonantipodal_chord_multiplicity {S T : Finset Plane} {O : Plane} {R : ℝ}
    (sub : T⊆S) (positive : 0<R) (circle : ∀z∈T,dist O z=R)
    {x y : Plane} (hx : x∈T) (hy : y∈T) (apart : x≠y) (notDiameter : dist x y≠2*R) :
    2*T.card≤2*(spectrum T).card+1+pairMultiplicity S (dist x y) := by
  have h := nonantipodal_quotient_multiplicity sub positive circle hx hy apart notDiameter
  have q := CircleRootEnclosure.quotient_card positive circle
  omega

/-- Every concyclic near-perfect matching with three unmatched sites gives
two rare distances. A non-antipodal longest chord would have at least
2m−3 unordered witnesses, against the global upper bound m+3 for m≥7. -/
theorem three_unmatched_concyclic (S : Finset Plane) (m : ℕ) (many : 7≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (O : Plane) (R : ℝ)
    (circle : ∀p∈ends a,dist p O=R) : 2≤(rareDistances S).card := by
  classical
  by_cases anti : D=2*R
  · apply three_unmatched_concentric S m (by omega) size D a inside pairs upper O
    intro p hp
    rw [circle p hp,anti]
    ring
  by_contra! failed
  have scarce : (rareDistances S).card≤1 := by omega
  obtain ⟨count,_,few,_,_⟩ := three_unmatched_surplus S m (by omega) size D a inside pairs upper scarce
  let i : Fin m := ⟨0,by omega⟩
  let x := a (i,false)
  let y := a (i,true)
  have hx : x∈ends a := end_mem a _
  have hy : y∈ends a := end_mem a _
  have apart : x≠y := fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have len : dist x y=D := pairs i
  have tri := dist_triangle x O y
  rw [len,circle x hx,dist_comm O y,circle y hy] at tri
  have pos : 0<R := by linarith [len ▸ dist_pos.mpr apart]
  have bound := nonantipodal_chord_multiplicity (ends_subset inside) pos
    (fun z hz=>(dist_comm O z).trans (circle z hz)) hx hy apart (fun h=>anti (len.symm.trans h))
  rw [len,ends_card] at bound
  have hues := card_le_card (matching_spectrum_mono (ends_subset inside))
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.nonantipodal_quotient_multiplicity
#print axioms Erdos132.NearPerfectMatching.nonantipodal_chord_multiplicity
#print axioms Erdos132.NearPerfectMatching.three_unmatched_concyclic
