import SignedFrequencyMap
import OMAStatements.S_erdos_132
import Mathlib.Analysis.InnerProductSpace.PiL2

open Finset
open scoped Classical BigOperators
namespace Erdos132.SignedCanonical
open SignedValuationLevel SignedKrullLevel SignedColorCapacity SignedParentCounts
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- This is the existing W50 RegularRingCoordinates.chart, written using
its original Mathlib definition to avoid importing the polygon machinery. -/
noncomputable def chart : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

noncomputable def sites (A : Finset Plane) : Finset ℂ := A.map chart.symm.toEquiv.toEmbedding
noncomputable def original (T : Finset ℂ) : Finset Plane := T.map chart.toEquiv.toEmbedding

theorem counts (A : Finset Plane) (d : ℝ) : pairCount (sites A) dist d=pairMultiplicity A d := by
  exact SignedFrequencyMap.unordered A chart.symm.toEquiv.toEmbedding dist dist chart.symm.dist_map d

theorem back_counts (T : Finset ℂ) (d : ℝ) : pairMultiplicity (original T) d=pairCount T dist d := by
  exact SignedFrequencyMap.unordered T chart.toEquiv.toEmbedding dist dist chart.dist_map d

theorem rarities (A : Finset Plane) : SignedOneRare.rare (sites A) dist=rareDistances A := by
  change SignedOneRare.rare (A.map chart.symm.toEquiv.toEmbedding) dist=rareDistances A
  rw [SignedFrequencyMap.rarity A chart.symm.toEquiv.toEmbedding dist dist chart.symm.dist_map]
  ext d
  constructor
  · intro h
    obtain ⟨real,limit⟩ := mem_filter.mp h
    obtain ⟨q,off,eq⟩ := mem_image.mp real
    have edge : q∈ordered A dist d := mem_filter.mpr ⟨off,eq⟩
    have n := card_pos.mpr (show (ordered A dist d).Nonempty from ⟨q,edge⟩)
    rw [SignedParentCounts.twice A dist d dist_comm] at n
    have low : 1≤pairCount A dist d := by omega
    exact mem_filter.mpr ⟨real,low,limit⟩
  · intro h
    obtain ⟨real,_,limit⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨real,limit⟩

theorem subset {A : Finset Plane} {T : Finset ℂ} (sub : T⊆sites A) : original T⊆A := by
  classical
  intro p mp
  obtain ⟨z,mz,rfl⟩ := mem_map.mp mp
  obtain ⟨x,mx,eq⟩ := mem_map.mp (sub mz)
  change chart.symm x=z at eq
  change chart z∈A
  rw [←eq,chart.apply_symm_apply]
  exact mx

/-- The conclusion and unique-rare hypothesis use the upstream definitions
on EuclideanSpace ℝ (Fin 2); all counts are the genuine physical unordered
multiplicities on a subset of the original sites. -/
theorem rich_physical {G : Type*} [LinearOrderedCommGroupWithZero G]
    (v : Valuation ℂ G) (A : Finset Plane) {a b u t : Plane}
    (ma : a∈A) (mb : b∈A) (duo : b≠a) (mu : u∈A) (mt : t∈A) (differentSites : t≠u)
    (diam : pairMultiplicity A (dist a b)≤A.card) (one : (rareDistances A).card≤1)
    (different : v (chart.symm t-chart.symm u)≠v (chart.symm b-chart.symm a))
    (char : (3:Residue v)=0)
    (small : ∀p e,(child (sites A) (parent v (chart.symm t-chart.symm u))
      (digit v (chart.symm t-chart.symm u) (sub_ne_zero.mpr (chart.symm.injective.ne differentSites))) p e).card≤4)
    (signed : ∀x∈sites A,∀y∈sites A,y≠x→∀z∈sites A,∀w∈sites A,w≠z→
      dist z w=dist x y→SignedRatio v (w-z) (y-x)) :
    ∃C : Finset ℝ,∃T : Finset Plane,T⊆A ∧ 0<C.card ∧ C.card≤3 ∧
      3*C.card<T.card ∧ T.card≤12 ∧ C.card*T.card<∑d∈C,pairMultiplicity T d := by
  classical
  have mem {x : Plane} (hx : x∈A) : chart.symm x∈sites A := mem_map_of_mem _ hx
  have dd : pairCount (sites A) dist (dist (chart.symm a) (chart.symm b))≤(sites A).card := by
    rw [chart.symm.dist_map,counts]
    simpa only [sites,card_map] using diam
  have unique : (SignedOneRare.rare (sites A) dist).card≤1 := by rwa [rarities]
  let e := chart.symm t-chart.symm u
  let ne : e≠0 := sub_ne_zero.mpr (chart.symm.injective.ne differentSites)
  let δ := displacement v e ne e le_rfl
  let C := SignedBankLabels.labels v (sites A) dist ne δ
  let g := subparent (parent v e) (digit v e ne) δ
  obtain ⟨pos,cap,p,_,rich,max,hits⟩ := SignedOneRare.rich v (sites A) dist dist_comm
    (mem ma) (mem mb) (chart.symm.injective.ne duo) (mem mu) (mem mt)
    (chart.symm.injective.ne differentSites) dd unique different char small signed
  let T := cell (sites A) g p
  have sub : T⊆sites A := fun _ z => (mem_filter.mp z).1
  refine ⟨C,original T,subset sub,pos,cap,?_,?_,?_⟩
  · simpa only [original,card_map] using rich
  · simpa only [original,card_map] using max
  · change C.card*(original T).card<∑d∈C,pairMultiplicity (original T) d
    simp only [back_counts,original,card_map]
    exact hits

end Erdos132.SignedCanonical
#print axioms Erdos132.SignedCanonical.counts
#print axioms Erdos132.SignedCanonical.rarities
#print axioms Erdos132.SignedCanonical.rich_physical
