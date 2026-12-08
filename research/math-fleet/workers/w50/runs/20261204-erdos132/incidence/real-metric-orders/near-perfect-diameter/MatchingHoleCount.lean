import SixDiameterCircleEquality
import ExactRingPairCount

noncomputable section
namespace Erdos132.NearPerfectMatching
open Finset
open scoped Classical BigOperators
open Erdos132.ScarceColourCover (Plane spectrum)
open Erdos132.TwoRingGeometry (cross)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (pairMultiplicity)

/-- Cross distances can be counted one observer at a time, without labeling
the observers or using an ambient linear order on sites. -/
theorem matching_cross_rows (A B : Finset Plane) (d : ℝ) :
    (cross A B d).card=∑x∈A,(B.filter (fun y=>dist x y=d)).card := by
  classical
  have start (e : Plane × Plane) (he : e∈cross A B d) : e.1∈A :=
    (mem_product.mp (mem_filter.mp he).1).1
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) start]
  apply sum_congr rfl
  intro x hx
  apply card_bij (fun e _=>e.2)
  · rintro ⟨p,q⟩ he
    obtain ⟨pair,atX⟩ := mem_filter.mp he
    change p=x at atX
    subst p
    obtain ⟨inside,len⟩ := mem_filter.mp pair
    exact mem_filter.mpr ⟨(mem_product.mp inside).2,len⟩
  · intro u hu v hv same
    exact Prod.ext ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm) same
  · intro y hy
    obtain ⟨inside,len⟩ := mem_filter.mp hy
    exact ⟨(x,y),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,inside⟩,len⟩,rfl⟩,rfl⟩

private theorem matching_cross_self (A : Finset Plane) {d : ℝ} (pos : 0<d) :
    (cross A A d).card=2*pairMultiplicity A d := by
  have eq : cross A A d=edges A d := by
    ext ⟨x,y⟩
    constructor
    · intro h
      obtain ⟨ins,rad⟩ := mem_filter.mp h
      obtain ⟨hx,hy⟩ := mem_product.mp ins
      have diff : x≠y := by intro e; subst y; exact pos.ne (by simpa using rad)
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,diff⟩,rad⟩
    · intro h
      obtain ⟨off,rad⟩ := mem_filter.mp h
      obtain ⟨hx,hy,_⟩ := mem_offDiag.mp off
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,rad⟩
  rw [eq,twice_multiplicity]

theorem matching_union_count (A B : Finset Plane) (disj : Disjoint A B) {d : ℝ} (pos : 0<d) :
    pairMultiplicity (A∪B) d =pairMultiplicity A d+pairMultiplicity B d+
      ∑x∈A,(B.filter (fun y=>dist x y=d)).card := by
  have eq := Erdos132.ExactRingPairCount.union_multiplicity A B disj pos
  rw [matching_cross_self _ pos,matching_cross_self _ pos,matching_cross_rows] at eq
  omega

/-- A set whose radius-d rows all have size two loses two edges per removed
point, with each edge entirely inside the holes refunded once. -/
theorem holes_in_two_regular_colour (P T : Finset Plane) (sub : T⊆P) {d : ℝ} (pos : 0<d)
    (rows : ∀x∈P,(P.filter (fun y=>dist x y=d)).card=2) :
    pairMultiplicity T d+2*(P\T).card=P.card+pairMultiplicity (P\T) d := by
  let H := P\T
  have ht : Disjoint H T := disjoint_left.mpr (fun _ hx hy=>(mem_sdiff.mp hx).2 hy)
  have union : H∪T=P := by
    ext z
    simp only [H,mem_union,mem_sdiff]
    constructor
    · rintro (⟨hp,_⟩|ht)
      · exact hp
      · exact sub ht
    · intro hp
      by_cases hz : z∈T
      · exact Or.inr hz
      · exact Or.inl ⟨hp,hz⟩
  have rowP := matching_cross_rows P P d
  have twoP : (∑x∈P,(P.filter (fun y=>dist x y=d)).card)=2*P.card := by
    calc
      _ = ∑_x∈P,2 := sum_congr rfl rows
      _ = _ := by simp [Nat.mul_comm]
  rw [matching_cross_self _ pos,twoP] at rowP
  have hsub : H⊆P := sdiff_subset
  have rowH := matching_cross_rows H P d
  have twoH : (∑x∈H,(P.filter (fun y=>dist x y=d)).card)=2*H.card := by
    calc
      _ = ∑_x∈H,2 := sum_congr rfl (fun x hx=>rows x (hsub hx))
      _ = _ := by simp [Nat.mul_comm]
  rw [twoH,←union,Erdos132.ExactRingPairCount.split_right H H T ht,matching_cross_self _ pos] at rowH
  have total := Erdos132.ExactRingPairCount.union_multiplicity H T ht pos
  rw [union,matching_cross_self _ pos,matching_cross_self _ pos] at total
  change pairMultiplicity T d+2*H.card=P.card+pairMultiplicity H d
  omega

end Erdos132.NearPerfectMatching
#print axioms Erdos132.NearPerfectMatching.matching_union_count
#print axioms Erdos132.NearPerfectMatching.holes_in_two_regular_colour
