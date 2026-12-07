import CircleOutlierBudget
namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (cross)
open scoped Classical

noncomputable def spokes (B : Finset Plane) (p : Plane) : Finset ℝ :=
  B.image (fun b => dist b p)

/-- Each B-to-X edge at a selected distance enters one distance column on
the left and one observer row on the right. -/
theorem spoke_rows (B X : Finset Plane) (L : Finset ℝ) :
    (∑d ∈ L,(cross B X d).card) =
      ∑p ∈ X,(B.filter (fun b => dist b p ∈ L)).card := by
  classical
  let E := (B ×ˢ X).filter (fun q => dist q.1 q.2 ∈ L)
  have byDistance : E.card = ∑d ∈ L,(E.filter (fun q => dist q.1 q.2=d)).card :=
    card_eq_sum_card_fiberwise (fun q h => (mem_filter.mp h).2)
  have bySite : E.card = ∑p ∈ X,(E.filter (fun q => q.2=p)).card :=
    card_eq_sum_card_fiberwise (fun q h => (mem_product.mp (mem_filter.mp h).1).2)
  have atLength (d : ℝ) (hd : d∈L) : E.filter (fun q => dist q.1 q.2=d) = cross B X d := by
    ext q
    constructor
    · intro h
      obtain ⟨sel,eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp sel).1,eq⟩
    · intro h
      obtain ⟨pair,eq⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨pair,eq.symm ▸ hd⟩,eq⟩
  have atSite (p : Plane) (hp : p∈X) :
      (E.filter (fun q => q.2=p)).card = (B.filter (fun b => dist b p∈L)).card := by
    apply card_bij (fun q _ => q.1)
    · intro q hq
      obtain ⟨edge,eq⟩ := mem_filter.mp hq
      obtain ⟨pair,sel⟩ := mem_filter.mp edge
      exact mem_filter.mpr ⟨(mem_product.mp pair).1,eq ▸ sel⟩
    · intro q hq z hz eq
      exact Prod.ext eq ((mem_filter.mp hq).2.trans (mem_filter.mp hz).2.symm)
    · intro b hb
      obtain ⟨inside,sel⟩ := mem_filter.mp hb
      exact ⟨(b,p),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨inside,hp⟩,sel⟩,rfl⟩,rfl⟩
  calc
    _ = ∑d ∈ L,(E.filter (fun q => dist q.1 q.2=d)).card :=
      sum_congr rfl (fun d hd => congrArg card (atLength d hd).symm)
    _ = E.card := byDistance.symm
    _ = ∑p ∈ X,(E.filter (fun q => q.2=p)).card := bySite
    _ = _ := sum_congr rfl atSite

theorem one_spoke_budget (B : Finset Plane) (p : Plane) (L : Finset ℝ)
    (two : ∀d ∈ L,(B.filter (fun b => dist b p=d)).card ≤ 2) :
    (B.filter (fun b => dist b p∈L)).card ≤ 2*((spokes B p) ∩ L).card := by
  classical
  let U := B.filter (fun b => dist b p∈L)
  let D := spokes B p ∩ L
  have maps (x : Plane) (hx : x∈U) : dist x p∈D :=
    mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  have count : U.card = ∑d ∈ D,(U.filter (fun b => dist b p=d)).card :=
    card_eq_sum_card_fiberwise maps
  have sub : U ⊆ B := filter_subset _ _
  calc
    _ = ∑d ∈ D,(U.filter (fun b => dist b p=d)).card := count
    _ ≤ ∑_d ∈ D,2 := by
      apply sum_le_sum
      intro d hd
      exact (card_le_card (filter_subset_filter _ sub)).trans (two d (mem_inter.mp hd).2)
    _ = _ := by simp [D,Nat.mul_comm]

theorem shared_spoke_budget (B X : Finset Plane) (L : Finset ℝ) (I : ℕ)
    (two : ∀p ∈ X, ∀d ∈ L,(B.filter (fun b => dist b p=d)).card ≤ 2)
    (overlap : ∀p ∈ X, ((spokes B p) ∩ L).card ≤ I) :
    (∑d ∈ L,(cross B X d).card) ≤ 2*X.card*I := by
  classical
  rw [spoke_rows]
  calc
    _ ≤ ∑_p ∈ X,2*I := sum_le_sum
      (fun p hp => (one_spoke_budget B p L (two p hp)).trans (Nat.mul_le_mul_left 2 (overlap p hp)))
    _ = _ := by simp <;> ring

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.spoke_rows
#print axioms Erdos132.CircleOutlierBudget.one_spoke_budget
#print axioms Erdos132.CircleOutlierBudget.shared_spoke_budget
