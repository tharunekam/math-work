import EightColorTables
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Choose
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos19.EightColor

abbrev Lines (masks : List Nat) := ↥(E19Packed.keys masks).toFinset

/-- Two different intersecting lines receive different colors. -/
def Proper (masks : List Nat) (k : Nat) (c : Lines masks → Fin k) : Prop :=
  ∀ x y, x ≠ y → c x=c y → (x.val &&& y.val)=0

private theorem unpack_first (keys : List Nat) (code : Nat) :
    (E19Packed.unpack keys code).map Prod.fst=keys := by
  induction keys generalizing code with
  | nil => rfl
  | cons a tail ih => simp [E19Packed.unpack,ih]

theorem coloring_from_checked_rows {k : Nat} {t : Entry} (accepted : checked k t=true) :
    ∃ c : Lines t.1 → Fin k, Proper t.1 k c := by
  classical
  let rows := E19Packed.unpack (E19Packed.keys t.1) t.2.1
  have official := (data_for_each accepted).1
  have tests : rows.all (fun a => decide (a.2 < k) && rows.all (fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0))=true :=
    (Bool.and_eq_true_iff.mp official).2
  have coverage (x : Lines t.1) : ∃ r ∈ rows, r.1=x.val := by
    have found : x.val ∈ rows.map Prod.fst := by
      rw [show rows.map Prod.fst=E19Packed.keys t.1 from unpack_first _ _]
      exact List.mem_toFinset.mp x.property
    exact List.mem_map.mp found
  choose row member repr using coverage
  have rowTest (x : Lines t.1) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tests (row x) (member x))
  let color : Lines t.1 → Fin k := fun x => ⟨(row x).2,of_decide_eq_true (rowTest x).1⟩
  refine ⟨color,?_⟩
  intro x y diff same
  have unequal : (row x).1 ≠ (row y).1 := fun q => diff (Subtype.ext (by simpa only [repr] using q))
  have equal : (row x).2=(row y).2 := congrArg Fin.val same
  have test := List.all_eq_true.mp (rowTest x).2 (row y) (member y)
  have mask : (row x).1 &&& (row y).1=0 := by simpa [unequal,equal] using test
  simpa only [repr] using mask

theorem no_color_below_star {k : Nat} {t : Entry} (accepted : checked k t=true)
    {c : Nat} (paint : Lines t.1 → Fin c) (legal : Proper t.1 c paint) : k ≤ c := by
  classical
  let keys := E19Packed.keys t.1
  let p := t.2.2
  let star := (keys.filter (fun m => m.testBit p)).toFinset
  have fact := data_for_each accepted
  have size : star.card=k := by
    change (keys.filter (fun m => m.testBit p)).toFinset.card=k
    rw [List.toFinset_card_of_nodup (fact.2.1.filter _),←List.countP_eq_length_filter]
    exact fact.2.2.2
  have inStar (x : ↥star) : x.val∈keys ∧ x.val.testBit p=true :=
    List.mem_filter.mp (List.mem_toFinset.mp x.property)
  let embed : ↥star → Lines t.1 := fun x => ⟨x.val,List.mem_toFinset.mpr (inStar x).1⟩
  have inject : Function.Injective (fun x : ↥star => paint (embed x)) := by
    intro x y same
    by_contra diff
    have ne : embed x ≠ embed y := fun h => diff (Subtype.ext (by simpa only [embed] using congrArg Subtype.val h))
    have zero := legal (embed x) (embed y) ne same
    change (x.val &&& y.val)=0 at zero
    have bits := congrArg (fun m : Nat => m.testBit p) zero
    simp only [Nat.testBit_and,(inStar x).2,(inStar y).2,Nat.zero_testBit] at bits
  have bound := Fintype.card_le_of_injective (fun x : ↥star => paint (embed x)) inject
  simpa only [Fintype.card_coe,Fintype.card_fin,size] using bound

/-- Exact chromatic index for any of the 239 checked rank-eight completions. -/
theorem exact_index_of_table {k : Nat} {t : Entry} (accepted : checked k t=true) :
    (∃ paint : Lines t.1 → Fin k, Proper t.1 k paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → k ≤ j := by
  refine ⟨coloring_from_checked_rows accepted,?_⟩
  rintro j ⟨paint,legal⟩
  exact no_color_below_star accepted paint legal

theorem rank_eight_exact_indices :
    (∀ t ∈ models10, (∃ paint : Lines t.1 → Fin 10, Proper t.1 10 paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → 10 ≤ j) ∧
    (∀ t ∈ models11, (∃ paint : Lines t.1 → Fin 11, Proper t.1 11 paint) ∧
      ∀ j, (∃ paint : Lines t.1 → Fin j, Proper t.1 j paint) → 11 ≤ j) := by
  exact ⟨fun t ht => exact_index_of_table (List.all_eq_true.mp all10 t ht),
    fun t ht => exact_index_of_table (List.all_eq_true.mp all11 t ht)⟩

#print axioms rank_eight_exact_indices
end Erdos19.EightColor
