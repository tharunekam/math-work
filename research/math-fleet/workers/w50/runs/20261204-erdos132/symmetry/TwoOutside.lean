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

end Erdos132.TwoOutside

#print axioms Erdos132.TwoOutside.spectrum_gain
