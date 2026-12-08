import PaletteGraph
import OddScarceCore

namespace Erdos132.RareTriangle

open Finset SimpleGraph
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.PaletteGraph (graph)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

def HasTriangle {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ x y z, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z

theorem triangle_of_extremal {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 1 ≤ m)
    (iso : Nonempty (Gᶜ ≃g turanGraph (2*m+1) m)) : HasTriangle G := by
  classical
  obtain ⟨e⟩ := iso
  let a : Fin (2*m+1) := ⟨0,by omega⟩
  let b : Fin (2*m+1) := ⟨m,by omega⟩
  let c : Fin (2*m+1) := ⟨2*m,by omega⟩
  have pull {i j : Fin (2*m+1)} (diff : i≠j) (same : i.val%m=j.val%m) :
      G.Adj (e.symm i) (e.symm j) := by
    by_contra no
    have comp := (G.compl_adj _ _).mpr ⟨fun eq => diff (e.symm.injective eq),no⟩
    have target : (turanGraph (2*m+1) m).Adj i j := by
      simpa using (e.map_rel_iff.mpr comp)
    exact (turanGraph_adj.mp target) same
  refine ⟨e.symm a,e.symm b,e.symm c,pull ?_ ?_,pull ?_ ?_,pull ?_ ?_⟩
  · intro eq
    have h := congrArg Fin.val eq
    change 0=m at h
    omega
  · simp [a,b]
  · intro eq
    have h := congrArg Fin.val eq
    change m=2*m at h
    omega
  · simp [b,c,Nat.mul_mod]
  · intro eq
    have h := congrArg Fin.val eq
    change 0=2*m at h
    omega
  · simp [a,c,Nat.mul_mod]

/-- Three noncolliding matchings are required to colour the three edges of a triangle. -/
theorem triangle_needs_three {A : Finset Plane} {T : Finset ℝ}
    («matches» : ∀ d ∈ T, Erdos132.OddScarceCore.MatchingOn A d)
    (triangle : HasTriangle (graph A T)) : 3 ≤ T.card := by
  classical
  obtain ⟨x,y,z,xy,yz,xz⟩ := triangle
  change x≠y ∧ dist (x:Plane) y∈T at xy
  change y≠z ∧ dist (y:Plane) z∈T at yz
  change x≠z ∧ dist (x:Plane) z∈T at xz
  have apart {u v w : A} (uv : u≠v) (uw : u≠w) (vw : v≠w) (h : dist (u:Plane) v∈T) :
      dist (u:Plane) v ≠ dist (u:Plane) w := by
    intro eq
    apply vw
    exact Subtype.ext («matches» _ h u u.property v v.property w w.property
      (fun h => uv (Subtype.ext h)) (fun h => uw (Subtype.ext h)) rfl eq.symm)
  have a := apart xy.1 xz.1 yz.1 xy.2
  have b : dist (x:Plane) y ≠ dist (y:Plane) z := by
    rw [dist_comm (x:Plane) y]
    exact apart xy.1.symm yz.1 xz.1 (by simpa only [dist_comm (y:Plane) x] using xy.2)
  have c : dist (x:Plane) z ≠ dist (y:Plane) z := by
    rw [dist_comm (x:Plane) z,dist_comm (y:Plane) z]
    exact apart xz.1.symm yz.1.symm xy.1 (by simpa only [dist_comm (z:Plane) x] using xz.2)
  have sub : ({dist (x:Plane) y,dist (x:Plane) z,dist (y:Plane) z} : Finset ℝ) ⊆ T := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact xy.2
    · exact xz.2
    · exact yz.2
  simpa [a,b,c] using card_le_card sub

/-- Two matching distance classes at the critical mass disappear simultaneously on
more than half the original sites. -/
theorem odd_two_matching_core {A : Finset Plane} (T : Finset ℝ) {m : ℕ} (hm : 1 ≤ m)
    (size : A.card=2*m+1) (mass : (∑ d ∈ T,pairMultiplicity A d) ≤ m+2)
    (two : T.card ≤ 2) («matches» : ∀ d ∈ T, Erdos132.OddScarceCore.MatchingOn A d) :
    ∃ B ⊆ A, B.card=m+1 ∧ Disjoint (spectrum B) T := by
  classical
  rcases Erdos132.PaletteGraph.odd_palette_boundary T hm size mass with core|⟨_,iso⟩
  · exact core
  · have h := triangle_needs_three «matches» (triangle_of_extremal (graph A T) hm iso)
    omega

/-- The thirteen-site obstruction has either a ten-site six-distance core, or a
seven-site five-distance core on which both rare colours are absent. -/
theorem thirteen_nested_core {A : Finset Plane} (sites : A.card=13)
    (wide : 7 ≤ (spectrum A).card) (few : (rareDistances A).card ≤ 2) :
    (∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) ∨
    (∃ B ⊆ A, B.card=7 ∧ (spectrum B).card ≤ 5 ∧ Disjoint (spectrum B) (rareDistances A)) := by
  classical
  rcases Erdos132.OddScarceCore.thirteen_dichotomy sites wide few with ten|matching
  · exact Or.inl ten
  right
  obtain ⟨a,b,ne,pair,ca,cb,ma,mb⟩ := matching
  have allmatch : ∀ d ∈ rareDistances A, Erdos132.OddScarceCore.MatchingOn A d := by
    intro d hd
    rw [pair] at hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rcases hd with rfl|rfl
    · exact ma
    · exact mb
  obtain ⟨levels,rarecard,mass⟩ := Erdos132.FrequencyBudget.odd_rare_mass A 6 (by decide) sites wide few
  change (spectrum A).card=7 at levels
  obtain ⟨B,sub,size,avoid⟩ := odd_two_matching_core (rareDistances A) (m:=6)
    (by decide) sites mass few allmatch
  have spectra : spectrum B ⊆ spectrum A \ rareDistances A := by
    intro d hd
    obtain ⟨⟨u,v⟩,edge,distEq⟩ := mem_image.mp hd
    obtain ⟨hu,hv,uv⟩ := mem_offDiag.mp edge
    exact mem_sdiff.mpr ⟨mem_image.mpr ⟨(u,v),mem_offDiag.mpr ⟨sub hu,sub hv,uv⟩,distEq⟩,
      fun ht => Finset.disjoint_left.mp avoid hd ht⟩
  have hsub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have split := card_sdiff_add_card_eq_card hsub
  have bound := card_le_card spectra
  exact ⟨B,sub,size,by omega,avoid⟩

end Erdos132.RareTriangle
#print axioms Erdos132.RareTriangle.triangle_of_extremal
#print axioms Erdos132.RareTriangle.triangle_needs_three
#print axioms Erdos132.RareTriangle.odd_two_matching_core
#print axioms Erdos132.RareTriangle.thirteen_nested_core
