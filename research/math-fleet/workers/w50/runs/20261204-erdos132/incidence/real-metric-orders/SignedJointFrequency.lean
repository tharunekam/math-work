import SignedJointSeparation
import SignedCanonical

open Finset
open scoped BigOperators Classical
namespace Erdos132.JointValuationFrequency
open SignedKrullLevel JointValuationDigits JointValuationGrid
open SignedCanonical SignedParentCounts SignedColorCapacity SignedOneRare
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

variable {G : Type*} [LinearOrderedCommGroupWithZero G]
variable (v : Valuation ℂ G) (F : Subfield (Residue v))

/-- All realized nondiameter labels in all occupied grid classes together. -/
noncomputable def labels (S : Finset ℂ) (e : ℂ) (D : ℝ) : Finset ℝ :=
  (S.offDiag.filter (fun q => region v F e q.2=region v F e q.1 ∧ dist q.1 q.2≠D)).image
    (fun q => dist q.1 q.2)

theorem mem_labels (S : Finset ℂ) (e : ℂ) (D d : ℝ) :
    d∈labels v F S e D ↔ d≠D ∧ ∃a∈S,∃b∈S,b≠a ∧ dist a b=d ∧ region v F e b=region v F e a := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,edge,eq⟩ := mem_image.mp h
    obtain ⟨off,grid,other⟩ := mem_filter.mp edge
    obtain ⟨ma,mb,sep⟩ := mem_offDiag.mp off
    exact ⟨eq ▸ other,a,ma,b,mb,sep.symm,eq,grid⟩
  · rintro ⟨other,a,ma,b,mb,sep,eq,grid⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ma,mb,sep.symm⟩,
      grid,eq.symm ▸ other⟩,eq⟩

/-- The hypothesis concerns only ratios which actually occur. The proof
keeps the original metric when changing the grid seed or the occupied parent. -/
def LocalPhases (S : Finset ℂ) : Prop :=
  ∀a∈S,∀b∈S,b≠a→∀x∈S,∀y∈S,y≠x→dist x y=dist a b→
    ∃unit : v ((y-x)/(b-a))=1,phase v ((y-x)/(b-a)) unit∈F

theorem localized (S : Finset ℂ) (e : ℂ) (ne : e≠0) (D : ℝ) (ph : LocalPhases v F S)
    {x y : ℂ} (mx : x∈S) (my : y∈S) (sep : y≠x) (seen : dist x y∈labels v F S e D) :
    region v F e y=region v F e x := by
  obtain ⟨_,a,ma,b,mb,ba,eq,old⟩ := (mem_labels v F S e D _).mp seen
  obtain ⟨unit,sub⟩ := ph a ma b mb ba x mx y my sep eq.symm
  exact physical_locality v F e a b x y ne ba eq.symm unit sub old

/-- Exact local edge budget, with the usual unordered multiplicity. It
counts all edges other than D exactly once, regardless of other cosets. -/
theorem local_total (S : Finset ℂ) (e : ℂ) (D : ℝ) (p : Set ℂ) :
    let T := cell S (region v F e) p
    let C := labels v F S e D
    2*(pairCount T dist D+∑d∈C,pairCount T dist d)=T.card*T.card-T.card := by
  classical
  let T := cell S (region v F e) p
  let C := labels v F S e D
  have noD : D∉C := fun h => ((mem_labels v F S e D D).mp h).1 rfl
  have all (q : ℂ×ℂ) (h : q∈T.offDiag) : dist q.1 q.2∈insert D C := by
    obtain ⟨m1,m2,ne⟩ := mem_offDiag.mp h
    obtain ⟨ma,xa⟩ := mem_filter.mp m1
    obtain ⟨mb,xb⟩ := mem_filter.mp m2
    by_cases same : dist q.1 q.2=D
    · exact mem_insert.mpr (.inl same)
    · exact mem_insert.mpr (.inr ((mem_labels v F S e D _).mpr
        ⟨same,q.1,ma,q.2,mb,ne.symm,rfl,xb.trans xa.symm⟩))
  have eq := card_eq_sum_card_fiberwise (f:=fun q : ℂ×ℂ => dist q.1 q.2) all
  change T.offDiag.card=∑d∈insert D C,(ordered T dist d).card at eq
  rw [Finset.offDiag_card,Finset.sum_insert noD] at eq
  simp only [SignedParentCounts.twice T dist _ dist_comm,←Finset.mul_sum,←Nat.mul_add] at eq
  exact eq.symm

/-- The contradiction from unique rarity needs no independent abundance
assumption: every actually measured grid label different from the rare
diameter is abundant. The resulting strict budget is on an actual planar subset. -/
theorem rich (A : Finset Plane) (e : ℂ) (ne : e≠0) (D : ℝ) (diam : D∈rareDistances A)
    (one : (rareDistances A).card≤1) (ph : LocalPhases v F (sites A))
    (has : (labels v F (sites A) e D).Nonempty) :
    ∃p∈(sites A).image (region v F e),
      let T := original (cell (sites A) (region v F e) p)
      let C := labels v F (sites A) e D
      T⊆A ∧ C.card*T.card<∑d∈C,pairMultiplicity T d := by
  classical
  let S := sites A
  let C := labels v F S e D
  let g := region v F e
  have high (d : ℝ) (hd : d∈C) : S.card<pairCount S dist d := by
    obtain ⟨other,a,ma,b,mb,ba,eq,_⟩ := (mem_labels v F S e D d).mp hd
    by_contra! low
    have h : d∈rare S dist := mem_filter.mpr ⟨eq ▸ observed_pair S dist ma mb ba.symm,low⟩
    have r : d∈rareDistances A := by rwa [←SignedCanonical.rarities A]
    exact other (card_le_one.mp one r diam)
  have localEdges : ∀x∈S,∀y∈S,x≠y→dist x y∈C→g x=g y :=
    fun x mx y my xy h => (localized v F S e ne D ph mx my xy.symm h).symm
  obtain ⟨p,mp,hits⟩ := SignedRichParent.rich S g dist C has dist_comm localEdges high
  refine ⟨p,mp,SignedCanonical.subset (fun _ h => (mem_filter.mp h).1),?_⟩
  change C.card*(original (cell S g p)).card<∑d∈C,pairMultiplicity (original (cell S g p)) d
  simp_rw [SignedCanonical.back_counts]
  simpa only [original,card_map] using hits

end Erdos132.JointValuationFrequency
#print axioms Erdos132.JointValuationFrequency.localized
#print axioms Erdos132.JointValuationFrequency.local_total
#print axioms Erdos132.JointValuationFrequency.rich
