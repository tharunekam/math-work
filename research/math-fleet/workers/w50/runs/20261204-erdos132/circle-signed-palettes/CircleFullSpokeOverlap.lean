import CircleSortedPalettes

namespace Erdos132.CircleSignedGrid
open Finset
open scoped Classical

noncomputable def orient (side : Bool) (x : ℝ) := if side then x else 2*Real.pi-x
noncomputable def signedLift (side : Bool) (U : Finset ℝ) := U.image (orient side)

private theorem orient_bounds (side : Bool) {t : ℝ} (lo : 0≤t) (hi : t≤2*Real.pi) :
    0≤orient side t ∧ orient side t≤2*Real.pi := by
  cases side <;> dsimp [orient] <;> constructor <;> linarith

private theorem orient_diff (side : Bool) (x y : ℝ) :
    Real.cos (orient side x-orient side y)=Real.cos (x-y) := by
  cases side
  · change Real.cos ((2*Real.pi-x)-(2*Real.pi-y))=_
    rw [show (2*Real.pi-x)-(2*Real.pi-y)=-(x-y) by ring,Real.cos_neg]
  · rfl

private theorem signed_card (b : Bool) (U : Finset ℝ) : (signedLift b U).card=U.card := by
  apply card_image_of_injective
  intro x y eq
  cases b
  · change 2*Real.pi-x=2*Real.pi-y at eq
    linarith
  · exact eq

private theorem signed_cosines (b : Bool) (U : Finset ℝ) :
    chordCosines (signedLift b U) ⊆ chordCosines U := by
  intro z hz
  obtain ⟨⟨x,y⟩,pair,eq⟩ := mem_image.mp hz
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp pair
  obtain ⟨p,hp,px⟩ := mem_image.mp hx
  obtain ⟨q,hq,qy⟩ := mem_image.mp hy
  have different : p≠q := by
    intro same
    subst q
    exact ne (px.symm.trans qy)
  apply mem_image.mpr ⟨(p,q),mem_offDiag.mpr ⟨hp,hq,different⟩,?_⟩
  change Real.cos (p-q)=z
  change Real.cos (x-y)=z at eq
  rw [←orient_diff b p q,px,qy]
  exact eq

private theorem signed_cover (C R : ℝ) (U : Finset ℝ) (inside : ∀u∈U,0≤u ∧ u≤2*Real.pi)
    {d : ℝ} (hd : d∈palette C R U) :
    ∃b : Bool,d∈palette C R (upperHalf (signedLift b U)) := by
  obtain ⟨u,hu,eq⟩ := mem_image.mp hd
  obtain ⟨low,high⟩ := inside u hu
  by_cases half : u≤Real.pi
  · exact ⟨true,mem_image.mpr ⟨u,mem_filter.mpr ⟨mem_image.mpr ⟨u,hu,rfl⟩,low,half⟩,eq⟩⟩
  · refine ⟨false,mem_image.mpr ⟨2*Real.pi-u,mem_filter.mpr
      ⟨mem_image.mpr ⟨u,hu,rfl⟩,?_,?_⟩,?_⟩⟩
    · linarith
    · linarith
    · change C-R*Real.cos (2*Real.pi-u)=d
      rw [Real.cos_two_pi_sub]
      exact eq

/-- Two full, independently oriented spoke spectra. Their common values
automatically split into four reflected sign classes. No alignment or
convexity assumptions on the input angles are required. -/
theorem full_spoke_overlap (C R E S : ℝ) (rp : 0<R) (sp : 0<S) (different : C≠E ∨ R≠S)
    (U V : Finset ℝ) (D : ℕ) (positive : 0<D)
    (du : (chordCosines U).card≤D) (dv : (chordCosines V).card≤D)
    (size : U.card*V.card≤9*D^2)
    (inU : ∀u∈U,0≤u ∧ u≤2*Real.pi) (inV : ∀v∈V,0≤v ∧ v≤2*Real.pi) :
    (palette C R U ∩ palette E S V).card^3*(U.card*V.card)≤(220:ℕ)^3*D^4 := by
  classical
  let W := palette C R U ∩ palette E S V
  let P (c : Bool×Bool) := palette C R (upperHalf (signedLift c.1 U)) ∩
    palette E S (upperHalf (signedLift c.2 V))
  have subset : W ⊆ (univ : Finset (Bool×Bool)).biUnion P := by
    intro d hd
    obtain ⟨a,b⟩ := mem_inter.mp hd
    obtain ⟨side,ha⟩ := signed_cover C R U inU a
    obtain ⟨other,hb⟩ := signed_cover E S V inV b
    exact mem_biUnion.mpr ⟨(side,other),mem_univ _,mem_inter.mpr ⟨ha,hb⟩⟩
  have sum : W.card≤∑c : Bool×Bool,(P c).card := (card_le_card subset).trans (by apply card_biUnion_le)
  obtain ⟨c,largest⟩ : ∃c : Bool×Bool,W.card≤4*(P c).card := by
    by_contra! small
    have strict := sum_lt_sum (fun c (_ : c∈(univ : Finset (Bool×Bool))) => (small c).le)
      ⟨(true,true),mem_univ _,small _⟩
    have low : 4*(∑c : Bool×Bool,(P c).card)<4*W.card := by
      rw [mul_sum]
      simpa [Nat.mul_comm] using strict
    omega
  have allBounds (b : Bool) (A : Finset ℝ) (bounds : ∀z∈A,0≤z ∧ z≤2*Real.pi)
      (t : ℝ) (ht : t∈signedLift b A) : 0≤t ∧ t≤2*Real.pi := by
    obtain ⟨z,hz,eq⟩ := mem_image.mp ht
    rw [←eq]
    exact orient_bounds b (bounds z hz).1 (bounds z hz).2
  have grid := common_grid C R E S rp sp different (signedLift c.1 U) (signedLift c.2 V) D
    ((card_le_card (signed_cosines c.1 U)).trans du) ((card_le_card (signed_cosines c.2 V)).trans dv)
    (allBounds _ _ inU) (allBounds _ _ inV)
  rw [signed_card,signed_card] at grid
  change ((P c).card-1)^3*(U.card*V.card)≤100*(4*D+1)^4 at grid
  change W.card^3*(U.card*V.card)≤(220:ℕ)^3*D^4
  apply signed_cube W.card ((P c).card-1) (U.card*V.card) D positive size _ grid
  omega

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.full_spoke_overlap
