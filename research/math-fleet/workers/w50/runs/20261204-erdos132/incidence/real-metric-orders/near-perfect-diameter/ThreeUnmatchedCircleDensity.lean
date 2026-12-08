import ThreeUnmatchedConcyclicComplete

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical Pointwise
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- More than m+3 of the 2m+3 physical sites contain an entire matched
diameter. This also applies to circles that contain some unmatched sites. -/
theorem matched_pair_inside_large {S C : Finset Plane} {m : ℕ}
    (size : S.card=2*m+3) (a : (Fin m × Bool) ↪ Plane)
    (inside : ∀t,a t∈S) (sub : C⊆S) (large : m+3<C.card) :
    ∃i,a (i,false)∈C ∧ a (i,true)∈C := by
  classical
  by_contra missing
  push_neg at missing
  let b (i : Fin m) : Bool := if a (i,false)∈C then true else false
  have outside (i : Fin m) : a (i,b i)∉C := by
    by_cases h : a (i,false)∈C
    · simpa [b,h] using missing i h
    · simpa [b,h] using h
  let f (i : Fin m) := a (i,b i)
  have inj : Function.Injective f := fun i j e=>congrArg Prod.fst (a.injective e)
  have covered : univ.image f⊆S\C := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact mem_sdiff.mpr ⟨inside _,outside i⟩
  have count := card_le_card covered
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,card_sdiff_of_subset sub] at count
  have le := card_le_card sub
  omega

/-- In a one-rare near-perfect configuration, every physical circle whose
radius differs from half the largest distance contains at most (3m+6)/2
of the 2m+3 sites, including any unmatched sites on it. -/
theorem three_unmatched_noncentral_circle_cap (S : Finset Plane) (m : ℕ) (many : 5≤m)
    (size : S.card=2*m+3) (D : ℝ) (a : (Fin m × Bool) ↪ Plane) (inside : ∀t,a t∈S)
    (pairs : ∀i,dist (a (i,false)) (a (i,true))=D)
    (upper : ∀p∈S,∀q∈S,dist p q≤D) (scarce : (rareDistances S).card≤1)
    (C : Finset Plane) (sub : C⊆S) (O : Plane) (R : ℝ)
    (circle : ∀p∈C,dist O p=R) (off : D≠2*R) : 2*C.card≤3*m+6 := by
  classical
  by_cases small : C.card≤m+3
  · omega
  obtain ⟨i,hx,hy⟩ := matched_pair_inside_large size a inside sub (by omega)
  have apart : a (i,false)≠a (i,true) :=
    fun eq=>Bool.false_ne_true (congrArg Prod.snd (a.injective eq))
  have posD : 0<D := (pairs i) ▸ dist_pos.mpr apart
  have tri := dist_triangle (a (i,false)) O (a (i,true))
  rw [pairs i,dist_comm (a (i,false)) O,circle _ hx,circle _ hy] at tri
  have count := nonantipodal_chord_multiplicity sub (by linarith : 0<R) circle hx hy apart
    (fun h=>off ((pairs i).symm.trans h))
  rw [pairs i] at count
  obtain ⟨hues,_,bound,_,_⟩ := three_unmatched_surplus S m many size D a inside pairs upper scarce
  have pal := card_le_card (matching_spectrum_mono sub)
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matched_pair_inside_large
#print axioms Erdos132.NearPerfectMatching.three_unmatched_noncentral_circle_cap
