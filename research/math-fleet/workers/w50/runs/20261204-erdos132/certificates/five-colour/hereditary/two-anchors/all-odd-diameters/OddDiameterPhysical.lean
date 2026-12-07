import OddDiameterFibers
import DiameterMatchingCrossings
import PinnedIncidences
import Mathlib.Data.ZMod.Basic

namespace Erdos132.OddDiameterPhysical
open Finset OddDiameterChords OddDiameterFibers
open Erdos132.CircleIncidence (Plane)
open Erdos132.PinnedIncidences
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

def coords (x : Plane) : Point := (x 0,x 1)

private theorem coordinates (x y : Plane) : sq (coords x) (coords y)=(dist x y)^2 := by
  rw [Erdos132.DiameterArc.dist_sq_coords]
  simp only [sq,q,coords,Prod.fst_sub,Prod.snd_sub] <;> ring

def site {m : Nat} {A : Finset Plane} (p : ZMod (2*m+1) ≃ ↥A) (i : ℤ) : Plane :=
  (p (i : ZMod (2*m+1))).val

private theorem different {m : Nat} {A : Finset Plane} (p : ZMod (2*m+1) ≃ ↥A)
    (i j : ℤ) (lt : i<j) (gap : j-i<2*(m:ℤ)+1) : site p j≠site p i := by
  intro eq
  have res : (j : ZMod (2*m+1))=(i : ZMod (2*m+1)) := p.injective (Subtype.ext eq)
  have zero : ((j-i : ℤ) : ZMod (2*m+1))=0 := by push_cast; exact sub_eq_zero.mpr res
  have dv := (ZMod.intCast_zmod_eq_zero_iff_dvd (j-i) (2*m+1)).mp zero
  have lim := Int.le_of_dvd (by omega : 0<j-i) dv
  omega

theorem physical_cycle {m : Nat} {A : Finset Plane} (p : ZMod (2*m+1) ≃ ↥A) (D : ℝ)
    (edge : ∀ i : ZMod (2*m+1), dist (p i : Plane) (p (i+1) : Plane)=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) :
    Cycle m (fun i => coords (site p i)) (D^2) := by
  have arc (i : ℤ) : dist (site p i) (site p (i+1))=D := by
    simpa [site] using edge (i : ZMod (2*m+1))
  constructor
  · intro c
    have zero : (2*(m : ZMod (2*m+1))+1)=0 := by simpa using ZMod.natCast_self (2*m+1)
    simp [site,zero]
  · intro c
    rw [coordinates,arc]
  · intro c k lo hi
    exact Erdos132.DiameterMatchingCrossings.separate (p _).property (p _).property (p _).property (p _).property
      (arc c) (arc (c+k))
      (different p c (c+k) (by omega) (by omega))
      (different p (c+1) (c+k) (by omega) (by omega))
      (different p c (c+k+1) (by omega) (by omega))
      (different p (c+1) (c+k+1) (by omega) (by omega)) upper

private theorem offset_site {m : Nat} {A : Finset Plane} (p : ZMod (2*m+1) ≃ ↥A)
    (c : ℤ) (y : Plane) (hy : y∈A) (other : y≠site p c) :
    ∃ j : Fin (2*m), site p (c+(j.val+1:Nat))=y := by
  let b := p.symm ⟨y,hy⟩
  let v := b-(c : ZMod (2*m+1))
  have inside : (p b : Plane)=y := congrArg Subtype.val (p.apply_symm_apply ⟨y,hy⟩)
  have nonzero : v≠0 := by
    intro eq
    have bval : b=(c : ZMod (2*m+1)) := sub_eq_zero.mp eq
    exact other (inside.symm.trans (congrArg (fun z => (p z : Plane)) bval))
  have pos : 0<v.val := Nat.pos_of_ne_zero (fun z => nonzero ((ZMod.val_eq_zero v).mp z))
  have bound := ZMod.val_lt v
  let j : Fin (2*m) := ⟨v.val-1,by omega⟩
  have recover : j.val+1=v.val := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [recover]
  have index : ((c+(v.val:ℤ):ℤ) : ZMod (2*m+1))=b := by
    simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val]
    dsimp [v]
    abel
  change (p (((c+(v.val:ℤ):ℤ):ZMod (2*m+1))) : Plane)=y
  rw [index]
  exact inside

theorem degree_le_two {m : Nat} (hm : 2≤m) {A : Finset Plane}
    (p : ZMod (2*m+1) ≃ ↥A) (D d : ℝ)
    (edge : ∀ i : ZMod (2*m+1), dist (p i : Plane) (p (i+1) : Plane)=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (c : ℤ) : deg A (site p c) d≤2 := by
  classical
  let z := fun i => coords (site p i)
  let K := fiber m z c (d^2)
  let toSite := fun i : Fin (2*m) => site p (c+(i.val+1:Nat))
  have small : K.card≤2 := fiber_card_le_two hm (physical_cycle p D edge upper) c (d^2)
  have sub : neighbors A (site p c) d⊆K.image toSite := by
    intro y hy
    obtain ⟨old,dist⟩ := mem_filter.mp hy
    obtain ⟨ne,inA⟩ := mem_erase.mp old
    obtain ⟨j,point⟩ := offset_site p c y inA ne
    apply mem_image.mpr
    refine ⟨j,mem_filter.mpr ⟨mem_univ _,?_⟩,point⟩
    change sq (coords (site p c)) (coords (site p (c+(j.val+1:Nat))))=d^2
    rw [coordinates,point,dist]
  exact (card_le_card sub).trans (card_image_le.trans small)

theorem every_distance_rare {m : Nat} (hm : 2≤m) {A : Finset Plane}
    (p : ZMod (2*m+1) ≃ ↥A) (D : ℝ)
    (edge : ∀ i : ZMod (2*m+1), dist (p i : Plane) (p (i+1) : Plane)=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) (d : ℝ) : pairMultiplicity A d≤A.card := by
  classical
  have at_point (x : Plane) (hx : x∈A) : deg A x d≤2 := by
    let a := p.symm ⟨x,hx⟩
    have at_a : site p (a.val:ℤ)=x := by
      change (p (((a.val:ℤ):ZMod (2*m+1))) : Plane)=x
      simp only [Int.cast_natCast,ZMod.natCast_zmod_val]
      exact congrArg Subtype.val (p.apply_symm_apply ⟨x,hx⟩)
    rw [←at_a]
    exact degree_le_two hm p D d edge upper a.val
  have h : (∑ x∈A,deg A x d)≤∑ _x∈A,(2:ℕ) := sum_le_sum at_point
  rw [column A d,twice_multiplicity A d] at h
  have bound : 2*pairMultiplicity A d≤A.card*2 := by simpa using h
  omega

/-- At least (n−1)/2 actual rare distances for an odd Hamiltonian diameter
cycle of arbitrary order n≥5. The total number of distances is unrestricted. -/
theorem half_rare {m : Nat} (hm : 2≤m) {A : Finset Plane}
    (p : ZMod (2*m+1) ≃ ↥A) (D : ℝ)
    (edge : ∀ i : ZMod (2*m+1), dist (p i : Plane) (p (i+1) : Plane)=D)
    (upper : ∀ x∈A, ∀ y∈A, dist x y≤D) : m≤(rareDistances A).card := by
  classical
  let f (i : Fin m) := dist (site p 0) (site p (position 0 true (i.val+1)))
  have inc := strict_rows hm (physical_cycle p D edge upper) 0 true
  have unique : Function.Injective f := by
    intro i j eq
    apply inc.injective
    exact (coordinates _ _).trans ((congrArg (fun d : ℝ => d^2) eq).trans (coordinates _ _).symm)
  have sub : univ.image f⊆rareDistances A := by
    intro d hd
    obtain ⟨j,_,eq⟩ := mem_image.mp hd
    have apart : site p 0≠site p (position 0 true (j.val+1)) :=
      (different p 0 _ (by dsimp [position]; omega) (by dsimp [position]; omega)).symm
    have seen : d∈A.offDiag.image (fun q => dist q.1 q.2) := mem_image.mpr
      ⟨(_, _),mem_offDiag.mpr ⟨(p _).property,(p _).property,apart⟩,eq⟩
    exact mem_filter.mpr ⟨seen,Erdos132.CollinearRare.realized_pos seen,every_distance_rare hm p D edge upper d⟩
  have comparison := card_le_card sub
  rw [card_image_of_injective _ unique] at comparison
  simpa only [card_univ,Fintype.card_fin] using comparison

end Erdos132.OddDiameterPhysical
#print axioms Erdos132.OddDiameterPhysical.physical_cycle
#print axioms Erdos132.OddDiameterPhysical.degree_le_two
#print axioms Erdos132.OddDiameterPhysical.every_distance_rare
#print axioms Erdos132.OddDiameterPhysical.half_rare
