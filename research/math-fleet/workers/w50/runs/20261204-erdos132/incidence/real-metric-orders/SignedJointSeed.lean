import SignedJointFrequency

open Finset
open scoped Classical ComplexConjugate BigOperators
namespace Erdos132.JointValuationSeed
open SignedKrullLevel JointValuationDigits JointValuationGrid JointValuationFrequency
open SignedCanonical SignedParentCounts
open OMA.S_erdos_132 (pairMultiplicity rareDistances)

variable {G : Type*} [LinearOrderedCommGroupWithZero G] (v : Valuation ℂ G)

/-- Lexicographic minimum of a nonempty set of actual differences, with
no discreteness or bound on the value group. -/
theorem minimize (E : Finset ℂ) (nonempty : E.Nonempty) :
    ∃e∈E,∀u∈E,v e≤v u ∧ (v u=v e→v (conj e)≤v (conj u)) := by
  classical
  let V := E.image (fun z => v z)
  have nv : V.Nonempty := nonempty.image _
  let first := V.min' nv
  obtain ⟨u,hu,eu⟩ := mem_image.mp (V.min'_mem nv)
  let T := E.filter (fun z => v z=first)
  have nt : T.Nonempty := ⟨u,mem_filter.mpr ⟨hu,eu⟩⟩
  let W := T.image (fun z => v (conj z))
  have nw : W.Nonempty := nt.image _
  obtain ⟨e,he,ew⟩ := mem_image.mp (W.min'_mem nw)
  obtain ⟨me,ev⟩ := mem_filter.mp he
  refine ⟨e,me,?_⟩
  intro z mz
  constructor
  · rw [ev]
    exact V.min'_le _ (mem_image_of_mem _ mz)
  · intro same
    have mt : z∈T := mem_filter.mpr ⟨mz,same.trans ev⟩
    rw [ew]
    exact W.min'_le _ (mem_image_of_mem _ mt)

noncomputable def displacements (S : Finset ℂ) (eligible : ℂ→ℂ→Prop) : Finset ℂ := by
  classical
  exact (S.offDiag.filter (fun q => eligible q.1 q.2)).image (fun q => q.2-q.1)

theorem mem_displacements (S : Finset ℂ) (eligible : ℂ→ℂ→Prop) (e : ℂ) :
    e∈displacements S eligible ↔ ∃a∈S,∃b∈S,b≠a ∧ eligible a b ∧ b-a=e := by
  classical
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,edge,eq⟩ := mem_image.mp h
    obtain ⟨off,ok⟩ := mem_filter.mp edge
    obtain ⟨ma,mb,ne⟩ := mem_offDiag.mp off
    exact ⟨a,ma,b,mb,ne.symm,ok,eq⟩
  · rintro ⟨a,ma,b,mb,ne,ok,eq⟩
    exact mem_image.mpr ⟨(a,b),mem_filter.mpr ⟨mem_offDiag.mpr ⟨ma,mb,ne.symm⟩,ok⟩,eq⟩

theorem actual_minimum (S : Finset ℂ) (eligible : ℂ→ℂ→Prop)
    (exists_pair : ∃a∈S,∃b∈S,b≠a ∧ eligible a b) :
    ∃a∈S,∃b∈S,b≠a ∧ eligible a b ∧ ∀x∈S,∀y∈S,y≠x→eligible x y→
      v (b-a)≤v (y-x) ∧ (v (y-x)=v (b-a)→v (conj (b-a))≤v (conj (y-x))) := by
  obtain ⟨a,ma,b,mb,ne,ok⟩ := exists_pair
  have nonempty : (displacements S eligible).Nonempty :=
    ⟨b-a,(mem_displacements S eligible _).mpr ⟨a,ma,b,mb,ne,ok,rfl⟩⟩
  obtain ⟨e,me,least⟩ := minimize v _ nonempty
  obtain ⟨p,mp,q,mq,pq,ok,eq⟩ := (mem_displacements S eligible _).mp me
  subst e
  exact ⟨p,mp,q,mq,pq,ok,fun x mx y my xy ok =>
    least _ ((mem_displacements S eligible _).mpr ⟨x,mx,y,my,xy,ok,rfl⟩)⟩

/-- The seed automatically represents a measured nondiameter label in its
own genuine grid. Thus invoking the surplus extraction never requires a
separate nonempty abstract palette. -/
theorem observed (F : Subfield (Residue v)) (S : Finset ℂ) {a b : ℂ}
    (ma : a∈S) (mb : b∈S) (sep : b≠a) (D : ℝ) (other : dist a b≠D) :
    dist a b∈labels v F S (b-a) D :=
  (mem_labels v F S (b-a) D _).mpr
    ⟨other,a,ma,b,mb,sep,rfl,(region_eq v F (b-a) a b).mpr (seed v F _ (sub_ne_zero.mpr sep))⟩

theorem physical_surplus (F : Subfield (Residue v)) (A : Finset Plane)
    {a b : Plane} (ma : a∈A) (mb : b∈A) (sep : b≠a)
    (D : ℝ) (diam : D∈rareDistances A) (one : (rareDistances A).card≤1)
    (other : dist a b≠D) (ph : LocalPhases v F (sites A)) :
    let e := chart.symm b-chart.symm a
    ∃p∈(sites A).image (region v F e),
      let T := original (cell (sites A) (region v F e) p)
      let C := labels v F (sites A) e D
      T⊆A ∧ C.card*T.card<∑d∈C,pairMultiplicity T d := by
  have ca : chart.symm a∈sites A := mem_map_of_mem _ ma
  have cb : chart.symm b∈sites A := mem_map_of_mem _ mb
  have ab := chart.symm.injective.ne sep
  have diff : dist (chart.symm a) (chart.symm b)≠D := by simpa only [chart.symm.dist_map] using other
  exact JointValuationFrequency.rich v F A _ (sub_ne_zero.mpr ab) D diam one ph
    ⟨_,observed v F (sites A) ca cb ab D diff⟩

end Erdos132.JointValuationSeed
#print axioms Erdos132.JointValuationSeed.actual_minimum
#print axioms Erdos132.JointValuationSeed.observed
#print axioms Erdos132.JointValuationSeed.physical_surplus
