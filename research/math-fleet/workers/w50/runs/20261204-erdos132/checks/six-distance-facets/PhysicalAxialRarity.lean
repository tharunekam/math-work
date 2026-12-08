import PhysicalLatticeParents
import FourteenLatticeCensus

namespace Erdos132.PhysicalLatticeParents

open Finset
open scoped Classical
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open Erdos132.TriangularModels (Point distances)
open Erdos132.SmallSevenLengthModels (Counts rareAt catalogue14 facts14 catalogue15 facts15)
open Erdos132.SixColourFacets (EuclideanPlane realized_of_positive_frequency)

private theorem radius_inj {L : ℝ} (pos : 0<L) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (eq : Real.sqrt (L*(a:ℝ)) = Real.sqrt (L*(b:ℝ))) : a=b := by
  have equality := congrArg (fun y : ℝ => y^2) eq
  rw [Real.sq_sqrt (mul_nonneg pos.le (by exact_mod_cast ha)),
      Real.sq_sqrt (mul_nonneg pos.le (by exact_mod_cast hb))] at equality
  exact_mod_cast mul_left_cancel₀ pos.ne' equality

/-- The three sparse positive integer levels in the finite catalogue remain
three distinct canonical rare Euclidean distances after similarity. -/
theorem three_rare_of_axial_counts {A : Finset EuclideanPlane} {xs : List Point}
    {n floor : Nat} (facts : Counts n floor xs) (r : Realization A xs) :
    3 ≤ (rareDistances A).card := by
  classical
  obtain ⟨_,length,_,q9,q12,q13⟩ := facts
  have actual : (xs.map r.place).toFinset=A := by
    ext x
    simpa only [List.mem_toFinset] using r.full x
  have size : A.card=n := by
    rw [← actual,List.toFinset_card_of_nodup r.unique,List.length_map,length]
  let codes : Finset ℤ := {9,12,13}
  let radius (t : ℤ) := Real.sqrt (r.scale*(t:ℝ))
  have eligible (c : ℤ) (hc : c∈codes) : 0 ≤ c ∧ rareAt (distances xs) n c := by
    simp only [codes,mem_insert,mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact ⟨by decide,q9⟩
    · exact ⟨by decide,q12⟩
    · exact ⟨by decide,q13⟩
  have target (c : ℤ) (hc : c ∈ codes) : radius c ∈ rareDistances A := by
    obtain ⟨nonneg,positive,small⟩ := eligible c hc
    have physical := physical_frequency r c nonneg
    change (distances xs).count c = pairMultiplicity A (radius c) at physical
    rw [physical] at positive small
    exact mem_filter.mpr ⟨realized_of_positive_frequency A _ positive,positive,small.trans_eq size.symm⟩
  have inj : Set.InjOn radius (codes : Set ℤ) := by
    intro a ha b hb h
    exact radius_inj r.positive (eligible a ha).1 (eligible b hb).1 h
  calc 3 = codes.card := by decide
       _ ≤ (rareDistances A).card := card_le_card_of_injOn radius target inj

theorem fourteen_model_three_rare {A : Finset EuclideanPlane} {xs : List Point}
    (listed : xs ∈ catalogue14) (r : Realization A xs) : 3 ≤ (rareDistances A).card :=
  three_rare_of_axial_counts (facts14 xs listed) r

theorem fifteen_model_three_rare {A : Finset EuclideanPlane} {xs : List Point}
    (listed : xs ∈ catalogue15) (r : Realization A xs) : 3 ≤ (rareDistances A).card :=
  three_rare_of_axial_counts (facts15 xs listed) r

end Erdos132.PhysicalLatticeParents

#print axioms Erdos132.PhysicalLatticeParents.three_rare_of_axial_counts
#print axioms Erdos132.PhysicalLatticeParents.fourteen_model_three_rare
#print axioms Erdos132.PhysicalLatticeParents.fifteen_model_three_rare
