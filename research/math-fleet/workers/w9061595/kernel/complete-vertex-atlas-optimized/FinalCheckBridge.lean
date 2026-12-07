import VertexRegistration
import StarStructuralColumns
import StarBatchSound
import StarRawSound
import StarChart
import Mathlib.Data.List.Sort

namespace E19Star.Data
open E19Enum

private theorem insertId_agrees (a : Nat) (xs : List Nat) :
    insertId a xs = List.orderedInsert (fun x y : Nat => x ≤ y) a xs := by
  induction xs with
  | nil => rfl
  | cons b bs ih => simp only [insertId,List.orderedInsert_cons,ih]

theorem smallImage_agrees (p : List Nat) (s : State) : smallImage p s = orderedImage p s := by
  unfold smallImage orderedImage
  rw [List.mergeSort_eq_insertionSort (fun x y : Nat => x ≤ y)]
  have same : insertId = List.orderedInsert (fun x y : Nat => x ≤ y) :=
    funext (fun a => funext (insertId_agrees a))
  change (s.map (imageId p)).foldr insertId [] = (s.map (imageId p)).foldr _ []
  rw [same]

theorem matching_gate {q : Nat} (hm : IsMatching q) : ∃ j, GateAt column j q := by
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp (matching_mem hm)
  have look : matchings[j]? = some q := by rw [List.getElem?_eq_getElem hj,eq]
  refine ⟨j, hm.1, matching_count ▸ hj, ?_, ?_, ?_⟩
  · intro i hi
    simpa only [slot,if_pos hi] using (column_at look (show i<61 by omega))
  · intro x hx
    have a : ¬45+x < 45 := by omega
    have b : 45+x < 55 := by omega
    simpa only [slot,if_neg a,if_pos b,Nat.add_sub_cancel_left] using
      (column_at look (show 45+x<61 by omega))
  · intro k hk
    have a : ¬55+k < 45 := by omega
    have b : ¬55+k < 55 := by omega
    simpa only [slot,if_neg a,if_neg b,Nat.add_sub_cancel_left] using
      (column_at look (show 55+k<61 by omega))

theorem step_numeric (allLower : ∀ {n a : Nat}, n < 10 → a < stateCount n → lowerChecker column n a = true) {n a q : Nat} {B : State} (hn : n < 10) (hr : (table n)[a]? = some B)
    (hm : IsMatching q) (fit : admissible n B q = true) :
    ∃ (p : List Nat) (k : Nat), permutationOK p = true ∧ fixesTail n p = true ∧
      (table (n+1))[k]? = some (orderedImage p (extend n B q)) := by
  obtain ⟨j,g⟩ := matching_gate hm
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp hr
  have ha : a < stateCount n := by simpa only [table,List.size_toArray,List.length_map,List.length_range] using bound
  simpa only [smallImage_agrees] using (lower_raw_at g hn hr (allLower hn ha) fit)

theorem top_numeric (allTop : ∀ a : Nat, a < 1681 → topChecker column a = true) {a q : Nat} {B : State} (hr : (table 10)[a]? = some B)
    (hm : IsMatching q) (fit : admissible 10 B q = true) :
    EFL11.Cyclic.hasPalette (EFL11.PaletteCheck.decodeState (extend 10 B q)) := by
  obtain ⟨j,g⟩ := matching_gate hm
  obtain ⟨bound,_⟩ := Array.getElem?_eq_some_iff.mp hr
  have ten : stateCount 10 = 1681 := by decide +kernel
  have ha : a < 1681 := by simpa only [table,List.size_toArray,List.length_map,List.length_range,ten] using bound
  obtain ⟨c,raw,cover⟩ := top_at g hr (allTop a ha) fit
  exact chart_sound B c.labels c.colors c.left c.right c.spare q
    (Raw.chartCore_sound _ _ _ _ _ _ raw) hm cover

end E19Star.Data

namespace E19Star.Data
theorem registration_from_closed_checks (allLower : ∀ {n a : Nat}, n < 10 → a < stateCount n → lowerChecker column n a = true) (allTop : ∀ a : Nat, a < 1681 → topChecker column a = true) : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 :=
  EFL11.Cyclic.Vertex.registered_coloring_from_atlas
    (fun hn row matching permitted => E19Star.Data.step_numeric allLower hn row matching permitted)
    (fun row matching permitted => E19Star.Data.top_numeric allTop row matching permitted)

end E19Star.Data
