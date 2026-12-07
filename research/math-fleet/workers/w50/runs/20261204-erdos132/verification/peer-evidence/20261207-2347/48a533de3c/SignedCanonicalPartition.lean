import SignedCanonical

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedCanonicalPartition
open SignedCanonical SignedColorCapacity SignedOneRare SignedParentCounts SignedValuationLevel SignedKrullLevel
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

/-- Exact upstream physical multiplicity, partitioned among genuine
subsets of the Euclidean configuration. -/
theorem counts {P : Type*} (A : Finset Plane) (g : ℂ→P) (r : ℝ)
    (locality : ∀x∈sites A,∀y∈sites A,x≠y→dist x y=r→g x=g y) :
    pairMultiplicity A r=∑p∈(sites A).image g,pairMultiplicity (original (cell (sites A) g p)) r := by
  classical
  rw [←SignedCanonical.counts]
  simp only [back_counts]
  exact SignedParentCounts.partition (sites A) g dist r dist_comm locality

/-- The selecting and joining hypotheses live in the actual Krull residue
field. The remaining bound handed to planar census lemmas uses the original
OMA pairMultiplicity on EuclideanSpace ℝ (Fin 2) without re-encoding. -/
theorem two_of_local {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) (e : ℂ) (ne : e≠0) (δ : Residue v) (nz : δ≠0)
    (char : (3:Residue v)=0) (D r : ℝ) (diam : D∈rareDistances A) (distinct : r≠D)
    (seen : r∈SignedBankLabels.labels v (sites A) dist ne δ)
    (signed : ∀a∈sites A,∀b∈sites A,b≠a→∀x∈sites A,∀y∈sites A,y≠x→
      dist x y=dist a b→SignedRatio v (y-x) (b-a))
    (bounded : let g := subparent (parent v e) (digit v e ne) δ
      ∀p∈(sites A).image g,pairMultiplicity (original (cell (sites A) g p)) r≤
        (original (cell (sites A) g p)).card) : 2≤(rareDistances A).card := by
  classical
  let S := sites A
  let g := subparent (parent v e) (digit v e ne) δ
  have localEdges : ∀x∈S,∀y∈S,x≠y→dist x y=r→g x=g y := by
    intro x mx y my xy c
    exact SignedBankLabels.physical_locality v S dist ne δ nz char signed mx my xy.symm
      (.inr (c.symm ▸ seen))
  have small (p : _ ) (mp : p∈S.image g) : pairMultiplicity (original (cell S g p)) r≤(cell S g p).card := by
    simpa only [original,card_map] using bounded p mp
  have all := sum_le_sum small
  rw [←counts A g r localEdges,←card_partition S g] at all
  obtain ⟨⟨x,y⟩,edge,c⟩ := mem_image.mp seen
  obtain ⟨⟨mx,my,xy⟩,_⟩ := (SignedTripleCapacity.mem_edges _ _ _ _ _ _).mp edge
  have realized : r∈observed S dist := c ▸ observed_pair S dist mx my xy
  have freq : pairCount S dist r≤S.card := by rw [SignedCanonical.counts]; exact all
  have rareComplex : r∈rare S dist := mem_filter.mpr ⟨realized,freq⟩
  have rarePlane : r∈rareDistances A := by rwa [←rarities A]
  by_contra! few
  exact distinct (card_le_one.mp (by omega : (rareDistances A).card≤1) rarePlane diam)


/-- A bound on one observed bank label, in the upstream physical convention,
makes a second rare distance as soon as its value differs from the diameter. -/
theorem two_of_selected_bound {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {e : ℂ} (ne : e≠0) (δ : Residue v)
    (D r : ℝ) (diam : D∈rareDistances A) (distinct : r≠D)
    (seen : r∈SignedBankLabels.labels v (sites A) dist ne δ)
    (bound : pairMultiplicity A r≤A.card) : 2≤(rareDistances A).card := by
  classical
  obtain ⟨⟨x,y⟩,edge,eq⟩ := mem_image.mp seen
  obtain ⟨⟨mx,my,xy⟩,_⟩ := (SignedTripleCapacity.mem_edges _ _ _ _ _ _).mp edge
  have real : r∈observed (sites A) dist := eq ▸ observed_pair (sites A) dist mx my xy
  have small : pairCount (sites A) dist r≤(sites A).card := by
    rw [SignedCanonical.counts]
    simpa only [sites,card_map] using bound
  have hr : r∈rareDistances A := by
    rw [←SignedCanonical.rarities A]
    exact mem_filter.mpr ⟨real,small⟩
  by_contra! few
  exact distinct (card_le_one.mp (by omega : (rareDistances A).card≤1) hr diam)

/-- The deepest actual grade itself supplies a rare physical label with
the precise upstream distance and population convention. -/
theorem deepest {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)
    (A : Finset Plane) {a b : Plane} (ma : a∈A) (mb : b∈A) (sep : b≠a)
    (has : (SignedActualGrades.grades v (sites A)).Nonempty)
    (deep : v (chart.symm b-chart.symm a)=(SignedActualGrades.grades v (sites A)).min' has)
    (signed : ∀x∈sites A,∀y∈sites A,y≠x→dist x y=dist a b→
      SignedRatio v (y-x) (chart.symm b-chart.symm a)) : dist a b∈rareDistances A := by
  classical
  have mA : chart.symm a∈sites A := mem_map_of_mem _ ma
  have mB : chart.symm b∈sites A := mem_map_of_mem _ mb
  have real : dist a b∈observed (sites A) dist := by
    simpa only [chart.symm.dist_map] using
      observed_pair (sites A) dist mA mB (chart.symm.injective.ne sep.symm)
  have low := SignedActualGrades.deepest_unordered v (sites A) dist (dist a b)
    (sub_ne_zero.mpr (chart.symm.injective.ne sep)) has deep signed
  rw [←rarities A]
  exact mem_filter.mpr ⟨real,low⟩

theorem deepest_equals_diameter {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {a b : Plane} (ma : a∈A) (mb : b∈A) (sep : b≠a)
    (has : (SignedActualGrades.grades v (sites A)).Nonempty)
    (deep : v (chart.symm b-chart.symm a)=(SignedActualGrades.grades v (sites A)).min' has)
    (signed : ∀x∈sites A,∀y∈sites A,y≠x→dist x y=dist a b→
      SignedRatio v (y-x) (chart.symm b-chart.symm a))
    (D : ℝ) (diam : D∈rareDistances A) (one : (rareDistances A).card≤1) : dist a b=D :=
  card_le_one.mp one (deepest v A ma mb sep has deep signed) diam


/-- Concrete plane-keyed regions for use by ThirdGradeCosets and the
direct physical palette checkers. A within-region pair is exactly an
older-grade pair or an occurrence of an observed signed-bank label. -/
theorem within_region {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {e : ℂ} (ne : e≠0) (δ : Residue v)
    (nz : δ≠0) (char : (3:Residue v)=0)
    (signed : ∀a∈sites A,∀b∈sites A,b≠a→∀x∈sites A,∀y∈sites A,y≠x→
      dist x y=dist a b→SignedRatio v (y-x) (b-a))
    {x y : Plane} (mx : x∈A) (my : y∈A) (diff : x≠y) :
    let par := fun z : Plane => parent v e (chart.symm z)
    let dig := fun z : Plane => digit v e ne (chart.symm z)
    subparent par dig δ x=subparent par dig δ y ↔
      v (chart.symm y-chart.symm x)<v e ∨ dist x y∈SignedBankLabels.labels v (sites A) dist ne δ := by
  dsimp only
  have xx : chart.symm x∈sites A := mem_map_of_mem _ mx
  have yy : chart.symm y∈sites A := mem_map_of_mem _ my
  simpa only [chart.symm.dist_map] using
    SignedThirdStructure.exact_edges v (sites A) dist ne δ nz char signed xx yy
      (chart.symm.injective.ne diff.symm)

/-- A stock chart bound depending only on a finite physical palette can
be applied after specifying its allowed older and cross colors separately.
The parent's valuation and nonzero signed bank preserve every target edge. -/
theorem within_palette {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {e : ℂ} (ne : e≠0) (δ : Residue v)
    (nz : δ≠0) (char : (3:Residue v)=0)
    (signed : ∀a∈sites A,∀b∈sites A,b≠a→∀x∈sites A,∀y∈sites A,y≠x→
      dist x y=dist a b→SignedRatio v (y-x) (b-a))
    (allowed : ℝ→Prop)
    (lower : ∀x∈A,∀y∈A,x≠y→v (chart.symm y-chart.symm x)<v e→allowed (dist x y))
    (cross : ∀r∈SignedBankLabels.labels v (sites A) dist ne δ,allowed r)
    {x y : Plane} (mx : x∈A) (my : y∈A) (diff : x≠y)
    (same : subparent (fun z : Plane => parent v e (chart.symm z))
      (fun z => digit v e ne (chart.symm z)) δ x =
      subparent (fun z : Plane => parent v e (chart.symm z))
      (fun z => digit v e ne (chart.symm z)) δ y) : allowed (dist x y) := by
  rcases (within_region v A ne δ nz char signed mx my diff).mp same with old|selected
  · exact lower x mx y my diff old
  · exact cross _ selected

end Erdos132.SignedCanonicalPartition
#print axioms Erdos132.SignedCanonicalPartition.counts
#print axioms Erdos132.SignedCanonicalPartition.two_of_local
#print axioms Erdos132.SignedCanonicalPartition.deepest_equals_diameter
#print axioms Erdos132.SignedCanonicalPartition.within_palette
#print axioms Erdos132.SignedCanonicalPartition.two_of_selected_bound
