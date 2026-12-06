import BisectorReflections
import ThirteenDiameterMatching
import PinnedIncidences

namespace Erdos132.ThirteenBisectors
open Finset
open scoped Classical
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.BisectorCounting (centers shared)
open Erdos132.PinnedIncidences (neighbors deg)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

theorem critical_mass {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2)
    (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    85 ≤ ∑ P ∈ A.powersetCard 2, (centers dist A P).card := by
  obtain ⟨D,t,_,tD,scarce,_,_,_,_,_,heavy,_⟩ :=
    Erdos132.ThirteenDiameterMatching.critical_exposed size levels few noTen
  let H := spectrum A \ rareDistances A
  have subset : rareDistances A ⊆ spectrum A := Finset.filter_subset _ _
  have nDt : D ≠ t := ne_of_gt tD
  have five : H.card=5 := by
    have eq := Finset.card_sdiff_add_card_eq_card subset
    rw [levels,scarce] at eq
    change (spectrum A \ rareDistances A).card=5
    rw [scarce]
    simp only [Finset.card_insert_of_notMem (by simpa using nDt : D ∉ ({t} : Finset ℝ)),
      Finset.card_singleton] at eq
    omega
  apply Erdos132.BisectorCounting.mass dist A H (neighbors A) size five
  · intro d hd
    obtain ⟨hdA,hn⟩ := mem_sdiff.mp hd
    change ∑ x ∈ A, deg A x d = 28
    rw [Erdos132.PinnedIncidences.column,Erdos132.PinnedIncidences.twice_multiplicity,
      heavy d hdA hn]
  · intro x hx d hd y hy
    obtain ⟨near,len⟩ := mem_filter.mp hy
    exact ⟨(mem_erase.mp near).2,len⟩

theorem critical_excess {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6) :
    7 ≤ ∑ P ∈ A.powersetCard 2, ((centers dist A P).card-1) :=
  Erdos132.BisectorCounting.excess dist A size (critical_mass size levels few noTen)

/-- A line cap bounds the number of incidences supported by each endpoint
pair. The counted endpoint pairs each admit two fixed sites under reflection. -/
theorem critical_shared {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6)
    (L : ℕ) (lineCap : ∀ B ⊆ A, Collinear ℝ (B : Set Plane) → B.card ≤ L) :
    7 ≤ (shared dist A).card * (L-1) := by
  apply Erdos132.BisectorCounting.shared_bound dist A size (critical_mass size levels few noTen) L
  intro P hP
  exact lineCap _ (Finset.filter_subset _ _) (Erdos132.BisectorReflections.centers_collinear hP)

theorem no_three_collinear {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6)
    (lineCap : ∀ B ⊆ A, Collinear ℝ (B : Set Plane) → B.card ≤ 2) :
    7 ≤ (shared dist A).card := by
  simpa using critical_shared size levels few noTen 2 lineCap

theorem no_four_collinear {A : Finset Plane} (size : A.card=13) (levels : (spectrum A).card=7)
    (few : (rareDistances A).card ≤ 2) (noTen : ¬∃ B ⊆ A, B.card=10 ∧ (spectrum B).card ≤ 6)
    (lineCap : ∀ B ⊆ A, Collinear ℝ (B : Set Plane) → B.card ≤ 3) :
    4 ≤ (shared dist A).card := by
  have h := critical_shared size levels few noTen 3 lineCap
  omega

end Erdos132.ThirteenBisectors
#print axioms Erdos132.ThirteenBisectors.critical_mass
#print axioms Erdos132.ThirteenBisectors.critical_excess
#print axioms Erdos132.ThirteenBisectors.no_three_collinear
#print axioms Erdos132.ThirteenBisectors.no_four_collinear
