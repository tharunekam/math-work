import OMAReductions.R_erdos_132_R1_H1_R1

namespace Erdos132.TwoOutside

open Finset
open OMA.R_erdos_132_R1_H1_R1 (H1 H3 mem_dists dists_mono)
open scoped Classical

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev lengths (A : Finset Plane) :=
  A.offDiag.image (fun p => dist p.1 p.2)

def ConvexCore (C : Finset Plane) : Prop :=
  ∀ c ∈ C, c ∉ convexHull ℝ (↑(C.erase c) : Set Plane)

/-- Adding two distinct outside sites to a convex core of at least eight points
creates a spectrum strictly larger than the minimum bound for the core. The
ambient set can have any number of additional points. -/
theorem spectrum_gain (altman : H1) (rigidity : H3)
    (A C : Finset Plane) (inside : C ⊆ A) (convex : ConvexCore C) (size : 8 ≤ C.card)
    {x y : Plane} (xa : x ∈ A) (ya : y ∈ A) (xc : x ∉ C) (yc : y ∉ C) (yx : y ≠ x) :
    C.card/2 + 1 ≤ (lengths A).card := by
  classical
  have lower := altman C convex
  change C.card/2 ≤ (lengths C).card at lower
  have nested : lengths C ⊆ lengths A := dists_mono inside
  by_contra! small
  have equal : lengths C = lengths A :=
    eq_of_subset_of_card_le nested (by omega)
  have sharp : (lengths C).card = C.card/2 := by
    rw [← equal] at small
    omega
  have old (p : Plane) (hp : p ∈ A) (z : Plane) (hz : z ∈ A) (ne : p ≠ z) :
      dist p z ∈ lengths C := by
    rw [equal]
    exact mem_dists hp hz ne
  have top (S : Finset Plane) (sub : S ⊆ A) (p : Plane) (hp : p ∈ A) (out : p ∉ S) :
      (S.filter (fun z => dist p z ∉ lengths C)).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hz,bad⟩ := mem_filter.mp hz
    exact bad (old p hp z (sub hz) (fun e => out (e.symm ▸ hz)))
  rcases Nat.even_or_odd C.card with even | odd
  · have known : ∀ c ∈ C, dist x c ∈ lengths C :=
      fun c hc => old x xa c (inside hc) (fun e => xc (e.symm ▸ hc))
    have out : y ∉ insert x C := by simpa only [mem_insert,not_or] using And.intro yx yc
    have extension := (rigidity.2 C convex even size sharp x xc known).2 y out
    have sub : insert x C ⊆ A := insert_subset xa inside
    have empty := top (insert x C) sub y ya out
    change 2 ≤ ((insert x C).filter (fun z => dist y z ∉ lengths C)).card at extension
    omega
  · have nine : 9 ≤ C.card := by obtain ⟨m,hm⟩ := odd; omega
    have extension := rigidity.1 C convex odd nine sharp.le x xc
    have empty := top C inside x xa xc
    change 2 ≤ (C.filter (fun z => dist x z ∉ lengths C)).card at extension
    omega

/-- Convex position passes to an arbitrary subset of the vertices. -/
theorem convexCore_subset {C S : Finset Plane} (inside : S ⊆ C) (convex : ConvexCore C) :
    ConvexCore S := by
  intro x hx mem
  apply convex x (inside hx)
  apply convexHull_mono (s := (↑(S.erase x) : Set Plane)) _ mem
  intro z hz
  obtain ⟨ne,zs⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨ne,inside zs⟩

/-- A set containing a convex subset of size at least n−2 has at least
floor(n/2) distinct distances for n≥10. The bound holds without any symmetry
assumption on the ambient set or on the core. -/
theorem near_convex_spectrum (altman : H1) (rigidity : H3) (A C : Finset Plane)
    (inside : C ⊆ A) (convex : ConvexCore C) (large : 10 ≤ A.card)
    (near : A.card ≤ C.card+2) : A.card/2 ≤ (lengths A).card := by
  classical
  obtain ⟨S,sc,card⟩ := exists_subset_card_eq (show A.card-2 ≤ C.card by omega)
  have sa := Subset.trans sc inside
  have count := card_sdiff_of_subset sa
  have ample : 1 < (A \ S).card := by omega
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp ample
  obtain ⟨xa,xs⟩ := mem_sdiff.mp hx
  obtain ⟨ya,ys⟩ := mem_sdiff.mp hy
  have h := spectrum_gain altman rigidity A S sa (convexCore_subset sc convex)
    (by omega) xa ya xs ys xy.symm
  omega

/-- If only one length is missing from the spectrum of a large even convex core,
the endpoints of a uniquely realized ambient length must both be in the core
whenever the ambient set has at least two outside sites. -/
theorem endpoint_in_core (altman : H1) (rigidity : H3)
    (A C : Finset Plane) (inside : C ⊆ A) (convex : ConvexCore C) (size : 8 ≤ C.card)
    (even : Even C.card) (spectrum : (lengths A).card ≤ C.card/2+1)
    {a b x : Plane} (aa : a ∈ A) (ba : b ∈ A) (ab : a ≠ b)
    (xa : x ∈ A) (xc : x ∉ C) (ax : a ≠ x)
    (unique : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = dist a b →
      (p = a ∧ q = b) ∨ (p = b ∧ q = a)) : a ∈ C := by
  classical
  by_contra outside
  let d := dist a b
  have realized : d ∈ lengths A := mem_dists aa ba ab
  have deleted := OMA.R_erdos_132_R1_H1_R1.dists_sub_erase inside outside unique
  change lengths C ⊆ (lengths A).erase d at deleted
  have low : C.card/2 ≤ (lengths C).card := altman C convex
  have erase := card_erase_of_mem realized
  have equal : lengths C = (lengths A).erase d :=
    eq_of_subset_of_card_le deleted (by omega)
  have sharp : (lengths C).card = C.card/2 := by
    have le := card_le_card deleted
    omega
  have old {p q : Plane} (hp : p ∈ A) (hq : q ∈ A) (ne : p ≠ q)
      (different : dist p q ≠ d) : dist p q ∈ lengths C := by
    rw [equal]
    exact mem_erase.mpr ⟨different,mem_dists hp hq ne⟩
  have seen (z : Plane) (hz : z ∈ C) : dist x z ∈ lengths C := by
    have ne : x ≠ z := fun h => xc (h.symm ▸ hz)
    apply old xa (inside hz) ne
    intro same
    rcases unique x xa z (inside hz) ne same with h|h
    · exact ax h.1.symm
    · exact outside (h.2 ▸ hz)
  have absent : a ∉ insert x C := by
    simpa only [mem_insert,not_or] using And.intro ax outside
  have lower := (rigidity.2 C convex even size sharp x xc seen).2 a absent
  have sub : insert x C ⊆ A := insert_subset xa inside
  have upper := OMA.R_erdos_132_R1_H1_R1.card_filter_le_one
    (S := insert x C) (P := fun z => dist a z ∉ lengths C) b (by
      intro z hz zb bad
      have ne : a ≠ z := fun h => absent (h.symm ▸ hz)
      apply bad
      apply old aa (sub hz) ne
      intro same
      rcases unique a aa z (sub hz) ne same with h|h
      · exact zb h.2
      · exact ab h.1)
  change 2 ≤ ((insert x C).filter (fun z => dist a z ∉ lengths C)).card at lower
  apply (by decide : ¬ (2 : ℕ) ≤ 1)
  refine lower.trans ((Finset.card_le_card ?_).trans upper)
  intro z hz
  simpa only [mem_filter,mem_insert] using hz

end Erdos132.TwoOutside

#print axioms Erdos132.TwoOutside.spectrum_gain

#print axioms Erdos132.TwoOutside.near_convex_spectrum

#print axioms Erdos132.TwoOutside.endpoint_in_core
