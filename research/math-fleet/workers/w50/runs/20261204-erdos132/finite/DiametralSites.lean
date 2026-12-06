import DiameterCount
import ScarceColourCover
import PinnedIncidences

namespace Erdos132.DiametralSites

open Finset
open Erdos132.ScarceColourCover (Plane spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

/-- If every site is the endpoint of a diameter, a circle of smaller positive
radius based at any site has at most two sites of the configuration. -/
theorem short_degree {A : Finset Plane} {D d : ℝ} (positive : 0<d) (short : d<D)
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D)
    {a : Plane} (ha : a∈A) : (A.filter (fun b => dist a b=d)).card ≤ 2 := by
  classical
  obtain ⟨z,hz,az⟩ := covered a ha
  have chart := Erdos132.DiameterArc.support_chart_of_diameter A a z D (positive.trans short)
    az (fun p hp => upper p hp z hz)
  have cap := Erdos132.DiameterArc.diameter_fiber_of_support_chart A a d D short upper chart
  refine le_trans (card_le_card ?_) cap
  intro b hb
  obtain ⟨bA,rad⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨bA,rad,covered b bA⟩

/-- Every realized distance among diameter endpoints is rare. -/
theorem rare_eq_spectrum {A : Finset Plane} {D : ℝ}
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D) :
    rareDistances A = spectrum A := by
  classical
  apply Finset.Subset.antisymm (filter_subset _ _)
  intro d hd
  obtain ⟨⟨x,y⟩,inside,rad⟩ := mem_image.mp hd
  obtain ⟨xA,yA,xy⟩ := mem_offDiag.mp inside
  change dist x y=d at rad
  have pos : 0<d := rad ▸ dist_pos.mpr xy
  have small : d≤D := rad ▸ upper x xA y yA
  refine mem_filter.mpr ⟨hd,Erdos132.CollinearRare.realized_pos hd,?_⟩
  rcases lt_or_eq_of_le small with short|rfl
  · have cap (a : Plane) (ha : a∈A) : Erdos132.PinnedIncidences.deg A a d≤2 := by
      refine le_trans ?_ (short_degree pos short upper covered ha)
      apply card_le_card
      intro b hb
      obtain ⟨hb,eq⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨(mem_erase.mp hb).2,eq⟩
    have bound := Finset.sum_le_sum (s:=A) cap
    rw [Erdos132.PinnedIncidences.column,Erdos132.PinnedIncidences.twice_multiplicity] at bound
    have twice : 2*pairMultiplicity A d ≤ A.card*2 := by simpa using bound
    omega
  · exact Nat.div_le_of_le_mul (Erdos132.DiameterArc.diameter_edges A _ pos upper)

/-- The edge budget gives at least ceil((n−1)/2) different rare radii. -/
theorem linear_bound {A : Finset Plane} {D : ℝ}
    (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) (covered : ∀ p∈A, ∃ q∈A, dist p q=D) :
    A.card-1 ≤ 2*(rareDistances A).card := by
  classical
  by_cases empty : A.card=0
  · rw [empty]; exact Nat.zero_le _
  have allRare := rare_eq_spectrum upper covered
  have bound (d : ℝ) (hd : d∈spectrum A) : (Erdos132.PinnedIncidences.edges A d).card ≤ 2*A.card := by
    have rare : d∈rareDistances A := allRare.symm ▸ hd
    rw [Erdos132.PinnedIncidences.twice_multiplicity]
    exact Nat.mul_le_mul_left _ (mem_filter.mp rare).2.2
  have card : A.offDiag.card = ∑ d ∈ spectrum A, (Erdos132.PinnedIncidences.edges A d).card := by
    apply card_eq_sum_card_fiberwise
    exact fun p hp => mem_image_of_mem _ hp
  have enc := Finset.sum_le_sum (s:=spectrum A) bound
  rw [←card,offDiag_card,Finset.sum_const,←allRare] at enc
  have ident : A.card*A.card - A.card = A.card*(A.card-1) := by rw [Nat.mul_sub,Nat.mul_one]
  have b : A.card*(A.card-1) ≤ A.card*(2*(rareDistances A).card) := by
    calc
      A.card*(A.card-1) = A.card*A.card-A.card := ident.symm
      _ ≤ (rareDistances A).card * (2*A.card) := enc
      _ = A.card*(2*(rareDistances A).card) := by ac_rfl
  exact Nat.le_of_mul_le_mul_left b (Nat.zero_lt_of_ne_zero empty)

/-- The induced set of endpoints of all diameter edges. -/
noncomputable def endpoints (A : Finset Plane) (D : ℝ) :=
  A.filter (fun p => ∃ q∈A, dist p q=D)

theorem endpoints_rare {A : Finset Plane} {D : ℝ} (upper : ∀ p∈A, ∀ q∈A, dist p q≤D) :
    rareDistances (endpoints A D) = spectrum (endpoints A D) ∧
      (endpoints A D).card-1 ≤ 2*(rareDistances (endpoints A D)).card := by
  classical
  have subset : endpoints A D ⊆ A := filter_subset _ _
  have inherited (p : Plane) (hp : p∈endpoints A D) (q : Plane) (hq : q∈endpoints A D) : dist p q≤D :=
    upper p (subset hp) q (subset hq)
  have covered (p : Plane) (hp : p∈endpoints A D) : ∃ q∈endpoints A D, dist p q=D := by
    obtain ⟨pA,q,qA,diam⟩ := mem_filter.mp hp
    exact ⟨q,mem_filter.mpr ⟨qA,p,pA,(dist_comm q p).trans diam⟩,diam⟩
  exact ⟨rare_eq_spectrum inherited covered,linear_bound inherited covered⟩

end Erdos132.DiametralSites
#print axioms Erdos132.DiametralSites.short_degree
#print axioms Erdos132.DiametralSites.rare_eq_spectrum
#print axioms Erdos132.DiametralSites.linear_bound
#print axioms Erdos132.DiametralSites.endpoints_rare
