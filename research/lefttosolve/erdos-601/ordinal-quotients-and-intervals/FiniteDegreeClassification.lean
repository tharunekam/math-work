import LocalizedObstructions
import DegreeThresholds

/-! # Classification at finite maximum degree -/

namespace OrdinalRay

open Cardinal Ordinal Erdos601 SimpleGraph Set
open scoped Cardinal

/-- A graph all of whose edges lie in a pair has maximum degree one. -/
theorem degree_le_one_of_two_supported {V : Type} (G : SimpleGraph V) {B : Set V}
    (size : #B = 2) (edges : ∀ x y, G.Adj x y → x ∈ B ∧ y ∈ B) (x : V) :
    #(G.neighborSet x) ≤ 1 := by
  apply Cardinal.mk_le_one_iff_set_subsingleton.mpr
  intro u hu v hv
  let z : B := ⟨x,(edges x u hu).1⟩
  let p : B := ⟨u,(edges x u hu).2⟩
  let q : B := ⟨v,(edges x v hv).2⟩
  obtain ⟨w,_,unique⟩ := (Cardinal.mk_eq_two_iff' z).mp size
  have hp : p ≠ z := fun eq => hu.ne (congrArg Subtype.val eq).symm
  have hq : q ≠ z := fun eq => hv.ne (congrArg Subtype.val eq).symm
  exact congrArg Subtype.val ((unique p hp).trans (unique q hq).symm)

/-- Every ordinal ending in two points admits an obstruction supported
on those two points, of maximum degree one. -/
theorem obstruction_on_final_pair (a : Ordinal.{0}) :
    ∃ (G : SimpleGraph (a+2).ToType) (B : Set (a+2).ToType), IsUpperSet B ∧ typeLT B = 2 ∧
      (∀ x y, G.Adj x y → x ∈ B ∧ y ∈ B) ∧
      (∀ x, #(G.neighborSet x) ≤ 1) ∧ ¬ HasRay G ∧ (a+2) ∉ independentSpectrum G := by
  have neg : ¬ HasPathOrIndepSetOfType (2 : Ordinal.{0}) := by
    simpa only [Order.succ_eq_add_one, one_add_one_eq_two] using not_at_nontrivial_successor 1 zero_lt_one
  obtain ⟨G,B,up,typeB,edges,noRay,noCopy⟩ := localized_counterexample_of_negative_tail a 2 neg
  have size : #B = 2 := by simpa using congrArg Ordinal.card typeB
  exact ⟨G,B,up,typeB,edges,degree_le_one_of_two_supported G size edges,noRay,noCopy⟩

/-- A positive fixed finite degree bound gives the same answer for
every such bound. Precisely the ordinals with a final pair fail. -/
theorem finite_degree_partition_iff_no_final_pair (d : ℕ) (positive : 0 < d) (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∀ x, #(G.neighborSet x) ≤ (d : Cardinal)) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ ¬ ∃ a : Ordinal.{0}, α = a+2 := by
  constructor
  · rintro good ⟨a,rfl⟩
    obtain ⟨G,_,_,_,_,degree,noRay,noCopy⟩ := obstruction_on_final_pair a
    have le : (1 : Cardinal) ≤ d := by exact_mod_cast positive
    exact (good G (fun x => (degree x).trans le)).elim noRay noCopy
  · intro noPair G degree
    have rem : HasPathOrIndepSetOfType (α % ω) := by
      obtain ⟨n, hn⟩ := Ordinal.lt_omega0.mp (Ordinal.mod_lt α Ordinal.omega0_pos.ne')
      cases n with
      | zero => simpa [hn] using at_empty_ordinal
      | succ n =>
        cases n with
        | zero => simpa [hn] using at_one_ordinal
        | succ n =>
          exfalso
          apply noPair
          refine ⟨ω * (α / ω) + n, ?_⟩
          calc
            α = ω * (α / ω) + α % ω := (Ordinal.div_add_mod _ _).symm
            _ = (ω * (α / ω) + n) + 2 := by
              rw [hn]
              change ω * (α / ω) + ((n+2 : ℕ) : Ordinal) = _
              rw [Nat.cast_add, Nat.cast_ofNat, add_assoc]
    exact (small_neighborhood_partition_iff_remainder (κ := ℵ₀) le_rfl α).mpr
      (by simpa only [Cardinal.ord_aleph0] using rem) G
      (smallNeighborhoodUnions_of_uniform le_rfl (Cardinal.natCast_lt_aleph0 (n := d)) G degree)

/-- When all degrees are zero the entire carrier is independent, for
every ordinal. -/
theorem zero_degree_full_copy (α : Ordinal.{0}) (G : SimpleGraph α.ToType)
    (degree : ∀ x, #(G.neighborSet x) ≤ 0) : α ∈ independentSpectrum G := by
  refine ⟨Set.univ,(isIndepSet_iff G).mpr ?_,OMA.Erdos601EHM.typeLT_univ.trans (Ordinal.type_toType α)⟩
  intro x _ y _ _ edge
  have empty := Cardinal.mk_eq_zero_iff.mp (le_antisymm (degree x) bot_le)
  exact empty.false ⟨y,edge⟩

/-- Complete classification for all natural maximum degrees and all
ordinals, including the degree-zero boundary case. -/
theorem nat_degree_partition_criterion (d : ℕ) (α : Ordinal.{0}) :
    (∀ G : SimpleGraph α.ToType, (∀ x, #(G.neighborSet x) ≤ (d : Cardinal)) →
      HasRay G ∨ α ∈ independentSpectrum G) ↔ d = 0 ∨ ¬ ∃ a : Ordinal.{0}, α = a+2 := by
  cases d with
  | zero =>
    exact ⟨fun _ => Or.inl rfl,fun _ G degree => Or.inr (zero_degree_full_copy α G degree)⟩
  | succ d =>
    simpa only [Nat.succ_ne_zero, false_or] using
      finite_degree_partition_iff_no_final_pair (d+1) (Nat.succ_pos d) α

end OrdinalRay

#print axioms OrdinalRay.degree_le_one_of_two_supported
#print axioms OrdinalRay.obstruction_on_final_pair
#print axioms OrdinalRay.finite_degree_partition_iff_no_final_pair

#print axioms OrdinalRay.zero_degree_full_copy
#print axioms OrdinalRay.nat_degree_partition_criterion
