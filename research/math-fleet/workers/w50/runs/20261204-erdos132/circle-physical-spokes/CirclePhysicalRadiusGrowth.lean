import CircleSpokeUnion
import CircleMixedPower
import FrequencyBudget

namespace Erdos132.CircleSignedGrid
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.CircleOutlierBudget (spokes internal_size)
open Erdos132.TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Count the occupied positive radii other than the designated core radius. -/
noncomputable def outsiderRadii (A : Finset Plane) (o : Plane) (r : ℝ) : Finset ℝ :=
  (A.filter (fun p => p≠o ∧ dist p o≠r)).image (fun p => dist p o)

private theorem observers (A B : Finset Plane) (o : Plane) (r : ℝ)
    (circle : ∀b∈B,dist b o=r) :
    ∃P : Finset Plane,P.card=(outsiderRadii A o r).card ∧ P⊆A ∧ Disjoint B P ∧
      (∀p∈P,p≠o) ∧ (∀p∈P,∀q∈P,p≠q → dist p o≠dist q o) := by
  classical
  let X := A.filter (fun p => p≠o ∧ dist p o≠r)
  let J := outsiderRadii A o r
  let pick (u : {d // d∈J}) := (mem_image.mp u.property).choose
  have spec (u : {d // d∈J}) : pick u∈X ∧ dist (pick u) o=u.val :=
    (mem_image.mp u.property).choose_spec
  let P := J.attach.image pick
  have recovered (u v : {d // d∈J}) (eq : dist (pick u) o=dist (pick v) o) : u=v :=
    Subtype.ext ((spec u).2.symm.trans (eq.trans (spec v).2))
  have inject : Function.Injective pick := by
    intro u v same
    apply recovered u v
    rw [same]
  have card : P.card=J.card := by
    change (J.attach.image pick).card=J.card
    rw [card_image_of_injective _ inject,card_attach]
  have member {p : Plane} (hp : p∈P) : p∈X := by
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    exact (spec u).1
  refine ⟨P,card,fun p hp => (mem_filter.mp (member hp)).1,disjoint_left.mpr ?_,
    fun p hp => (mem_filter.mp (member hp)).2.1,?_⟩
  · intro p hb hp
    exact (mem_filter.mp (member hp)).2.2 (circle p hb)
  · intro p hp q hq ne eq
    obtain ⟨u,_,rfl⟩ := mem_image.mp hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hq
    exact ne (congrArg pick (recovered u v eq))

/-- Parameterized finite alternative for an arbitrary core, with no
upper bound on how many sites may lie outside it. -/
theorem distance_growth (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (rp : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) :
    (outsiderRadii A o r).card*B.card≤4*(spectrum A).card ∨
    B.card^8≤(5390:ℕ)^3*(spectrum A).card^3*(spectrum B).card^4 := by
  classical
  obtain ⟨P,card,obs,separate,away,distinct⟩ := observers A B o r circle
  obtain ⟨I,cubic,pairs⟩ := exists_intersection_bound B P o r rp circle many away distinct
  have inside : spectrum B ⊆ spectrum A := by
    intro d hd
    obtain ⟨v,hv,eq⟩ := mem_image.mp hd
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp hv
    exact mem_image.mpr ⟨v,mem_offDiag.mpr ⟨sub x,sub y,ne⟩,eq⟩
  have old := internal_size B o r rp circle (card_pos.mp (by omega))
  have global := card_le_card inside
  apply Erdos132.CircleRadiusGrowth.mixed_power B.card (spectrum A).card (spectrum B).card
    (outsiderRadii A o r).card I many (by omega) cubic
  intro t ht
  rw [←card] at ht
  obtain ⟨T,kept,size⟩ := exists_subset_card_eq ht
  have clipped : Disjoint B T := disjoint_left.mpr
    (fun p hb hp => disjoint_left.mp separate hb (kept hp))
  have applied := spoke_union_budget A B T sub (fun _ h => obs (kept h)) clipped o r circle
    (fun p hp => away p (kept hp)) I (fun p hp q hq => pairs p (kept hp) q (kept hq))
  rwa [size] at applied

/-- Canonical rarity consequence using actual unordered planar pair
multiplicities and the full count of occupied outsider radii. -/
theorem rare_growth (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (rp : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) :
    let budget := (rareDistances A).card+A.card/2
    (outsiderRadii A o r).card*B.card≤4*budget ∨
    B.card^8≤(5390:ℕ)^3*budget^3*(spectrum B).card^4 := by
  classical
  have card := card_le_card sub
  have estimate := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  let budget := (rareDistances A).card+A.card/2
  change (spectrum A).card<budget at estimate
  rcases distance_growth A B sub o r rp circle many with few|large
  · exact Or.inl (few.trans (Nat.mul_le_mul_left 4 estimate.le))
  · right
    exact large.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left estimate.le 3)))

/-- A version using only the three cardinalities of the full set, core,
and actual rare set, and the number of outsider radii. -/
theorem uniform_rare_growth (A B : Finset Plane) (sub : B⊆A) (o : Plane) (r : ℝ) (rp : 0<r)
    (circle : ∀b∈B,dist b o=r) (many : 3≤B.card) :
    let budget := (rareDistances A).card+A.card/2
    (outsiderRadii A o r).card*B.card≤4*budget ∨ B.card^8≤(40*budget)^7 := by
  classical
  let budget := (rareDistances A).card+A.card/2
  rcases rare_growth A B sub o r rp circle many with few|large
  · exact Or.inl few
  right
  have included : spectrum B⊆spectrum A := by
    intro d hd
    obtain ⟨v,hv,eq⟩ := mem_image.mp hd
    obtain ⟨x,y,ne⟩ := mem_offDiag.mp hv
    exact mem_image.mpr ⟨v,mem_offDiag.mpr ⟨sub x,sub y,ne⟩,eq⟩
  have size := card_le_card sub
  have ambient : (spectrum A).card<budget := Erdos132.FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  have core := (card_le_card included).trans ambient.le
  calc
    B.card^8≤(5390:ℕ)^3*budget^3*(spectrum B).card^4 := large
    _≤(5390:ℕ)^3*budget^3*budget^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left core 4)
    _=(5390:ℕ)^3*budget^7 := by ring
    _≤40^7*budget^7 := Nat.mul_le_mul_right _ (by norm_num)
    _=(40*budget)^7 := by ring

end Erdos132.CircleSignedGrid
#print axioms Erdos132.CircleSignedGrid.distance_growth
#print axioms Erdos132.CircleSignedGrid.rare_growth
#print axioms Erdos132.CircleSignedGrid.uniform_rare_growth
