import ElevenRimWord
import RegularOrbitFibre

namespace Erdos132.CappedSmallParents
open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity)
open Erdos132.EndpointDeletions (complexChart complexChart_dist regularImage rotation_orbit_eq_fibre)
open Erdos132.CircleChordProgressions renaming sq → chordNormSq
open Erdos132.CyclicSmallWords (hue)

/-- A measured equality word is parametrized by the actual Euclidean sites.
Its colour values need not be ordered or even required distinct in this reduction. -/
structure RealizedWord (A : Finset Plane) (n : Nat) (w : String) where
  site : Fin n ↪ Plane
  sites : ∀ x, x∈A ↔ ∃ i, site i=x
  value : Nat → ℝ
  measured : ∀ i j, i≠j → dist (site i) (site j)=value (hue w i j)

def directed (n : Nat) (w : String) (c : Nat) : Finset (Fin n × Fin n) :=
  univ.filter fun e => e.1≠e.2 ∧ hue w e.1 e.2=c

private def pairEmbedding {A : Finset Plane} {n : Nat} {w : String} (model : RealizedWord A n w) :
    (Fin n × Fin n) ↪ (Plane × Plane) where
  toFun e := (model.site e.1,model.site e.2)
  inj' := by
    intro e f h
    exact Prod.ext (model.site.injective (congrArg Prod.fst h)) (model.site.injective (congrArg Prod.snd h))

/-- Each directed measured pair of this colour is counted in the canonical
fibre, even when another colour has the same numerical value. -/
theorem count_lower {A : Finset Plane} {n : Nat} {w : String} (model : RealizedWord A n w) (c : Nat) :
    (directed n w c).card/2 ≤ pairMultiplicity A (model.value c) := by
  classical
  have included : (directed n w c).map (pairEmbedding model) ⊆
      A.offDiag.filter (fun e => dist e.1 e.2=model.value c) := by
    intro p hp
    obtain ⟨e,he,rfl⟩ := mem_map.mp hp
    have data := (mem_filter.mp he).2
    apply mem_filter.mpr
    refine ⟨mem_offDiag.mpr ⟨(model.sites _).mpr ⟨e.1,rfl⟩,
      (model.sites _).mpr ⟨e.2,rfl⟩, model.site.injective.ne data.1⟩,?_⟩
    exact (model.measured e.1 e.2 data.1).trans (congrArg model.value data.2)
  have cardinal := card_le_card included
  rw [card_map] at cardinal
  change _ ≤ (A.offDiag.filter (fun e => dist e.1 e.2=model.value c)).card/2
  omega

theorem realized {A : Finset Plane} {n : Nat} {w : String} (model : RealizedWord A n w) (c : Nat)
    (positive : 0<(directed n w c).card) : model.value c∈spectrum A := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp positive
  have data := (mem_filter.mp he).2
  refine mem_image.mpr ⟨(model.site e.1,model.site e.2),mem_offDiag.mpr
    ⟨(model.sites _).mpr ⟨e.1,rfl⟩,(model.sites _).mpr ⟨e.2,rfl⟩,model.site.injective.ne data.1⟩,?_⟩
  exact (model.measured e.1 e.2 data.1).trans (congrArg model.value data.2)

theorem chart_measured {A : Finset Plane} {n : Nat} {w : String} (model : RealizedWord A n w)
    (i j : Fin n) (diff : i≠j) :
    chordNormSq (complexChart (model.site i)-complexChart (model.site j))=(model.value (hue w i j))^2 := by
  have norm_sq (z : ℂ) : chordNormSq z=‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [chordNormSq,pow_two]
  rw [norm_sq,← dist_eq_norm,complexChart_dist,model.measured i j diff]

/-- A prime cycle spanning the site's word is an entire canonical regular
polygon. The equality of underlying sets includes both containments. -/
theorem regular_of_prime_cycle {A : Finset Plane} {n : Nat} {w : String} (model : RealizedWord A n w)
    (prime : n.Prime) (rim : Nat → Fin n) (cover : ∀ a : Fin n, ∃ j : Fin n, rim j.val=a)
    {C W q : ℂ} (nonzero : W≠0) (period : q^n=1) (nontrivial : q≠1)
    (shape : ∀ i, i≤n → complexChart (model.site (rim i))=C+W*q^i) : regularImage n A := by
  classical
  have primitive : IsPrimitiveRoot q n := isPrimitiveRoot_of_mem_nthRootsFinset prime
    ((Polynomial.mem_nthRootsFinset prime.pos (1:ℂ)).2 period) nontrivial
  have vertices : A.map complexChart=(range n).image (fun i => C+W*q^i) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,rfl⟩ := mem_map.mp hz
      obtain ⟨a,rfl⟩ := (model.sites _).mp hp
      obtain ⟨i,eq⟩ := cover a
      refine mem_image.mpr ⟨i.val,mem_range.mpr i.isLt,?_⟩
      exact (shape i.val i.isLt.le).symm.trans (congrArg (fun j => complexChart (model.site j)) eq)
    · intro hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_map.mpr ⟨model.site (rim i),(model.sites _).mpr ⟨rim i,rfl⟩,shape i (mem_range.mp hi).le⟩
  refine ⟨C,W^n,?_⟩
  rw [vertices]
  exact rotation_orbit_eq_fibre prime.ne_zero C W q nonzero primitive

end Erdos132.CappedSmallParents
#print axioms Erdos132.CappedSmallParents.count_lower
#print axioms Erdos132.CappedSmallParents.realized
#print axioms Erdos132.CappedSmallParents.chart_measured
#print axioms Erdos132.CappedSmallParents.regular_of_prime_cycle
