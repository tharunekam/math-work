import FiveRootCore
import FourSixPhysical
import Mathlib.Tactic.FinCases

namespace Erdos132.FiveSixSeed
open Erdos132.PatternRestriction (Colouring Realizable Embedding label restrict_realization)
open Erdos132.SixHereditary (Padded addRow Has)
open Erdos132.ReflectedPattern (digit)

def row (r : Nat) (i : Fin 4) : Fin 6 :=
  ⟨rDigit r i.val, Nat.mod_lt _ (by decide)⟩

def rowCode (v : Fin 4 → Fin 6) : Nat :=
  (v 0).val + 6*((v 1).val + 6*((v 2).val + 6*(v 3).val))

theorem rowCode_lt (v : Fin 4 → Fin 6) : rowCode v < 1296 := by
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  unfold rowCode
  omega

theorem row_decode (v : Fin 4 → Fin 6) : row (rowCode v) = v := by
  funext i
  have h0 := (v 0).isLt
  have h1 := (v 1).isLt
  have h2 := (v 2).isLt
  have h3 := (v 3).isLt
  apply Fin.ext
  fin_cases i <;> norm_num [row,rowCode,rDigit,Fin.val_zero] <;> omega

private theorem edge_value (k : Key) (bounds : 0<k.1 ∧ k.1≤6) (r : ℕ)
    (i j : Fin 5) (diff : i ≠ j) :
    (label (addRow (Padded 4 k bounds) (row r)) i j).val = edge k r i.val j.val := by
  fin_cases i <;> fin_cases j <;> first | rfl | exact (diff rfl).elim

private theorem swap_label {k n : ℕ} (d : Colouring n k) (i j : Fin n) :
    label d i j = label d j i := by rw [label,label,min_comm i j,max_comm i j]

private theorem eq_of_permCheck {n : ℕ} {f : ℕ → ℕ} (h : permCheck n f = true)
    (i j : Fin n) (eqn : f i.val = f j.val) : i=j := by
  apply Fin.ext
  have a := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have b := of_decide_eq_true (List.all_eq_true.mp a j.val (List.mem_range.mpr j.isLt))
  exact b.resolve_right (fun bad => bad eqn)

private def vertex (w : ℕ) (i : Fin 5) : Fin 5 :=
  ⟨siteNat w i.val,Nat.mod_lt _ (by decide)⟩

private def tint (w : ℕ) (i : Fin 6) : Fin 6 :=
  ⟨hueNat w i.val,Nat.mod_lt _ (by decide)⟩

private def skip (o : Fin 5) (i : Fin 4) : Fin 5 :=
  ⟨if i.val<o.val then i.val else i.val+1, by split <;> omega⟩

private theorem skip_rules : ∀ o : Fin 5, (∀ i : Fin 4, skip o i ≠ o) ∧
    (∀ i j : Fin 4, i<j → skip o i<skip o j) := by decide +kernel

private def dropped (d : Colouring 5 6) (o : Fin 5) : Colouring 4 6 :=
  fun i j => label d (skip o i) (skip o j)

private theorem dropped_label (d : Colouring 5 6) (o : Fin 5) (i j : Fin 4) :
    label (dropped d o) i j = label d (skip o i) (skip o j) := by
  rcases le_total i j with a|a
  · simp only [label,min_eq_left a,max_eq_right a,dropped]
  · change dropped d o (min i j) (max i j) = _
    simpa only [min_eq_right a,max_eq_left a,dropped] using swap_label d (skip o j) (skip o i)

private def drop_embedding (d : Colouring 5 6) (o : Fin 5) : Embedding (dropped d o) d where
  site := ⟨skip o, (show StrictMono (skip o) from fun _ _ lt => (skip_rules o).2 _ _ lt).injective⟩
  colour := Function.Embedding.refl _
  edges i j _ := (dropped_label d o i j).symm

private theorem impossible_mono (k : Key) (bounds : 0<k.1 ∧ k.1≤6) (r w : ℕ)
    (physical : Realizable (addRow (Padded 4 k bounds) (row r)))
    (zero : tag w=0) (ok : branchOK k r w=true) : False := by
  rw [branchOK,if_pos zero,Bool.and_eq_true] at ok
  let o : Fin 5 := ⟨addr w,of_decide_eq_true ok.1⟩
  let d := addRow (Padded 4 k bounds) (row r)
  have uniform (i j : Fin 4) (lt : i<j) :
      (label (dropped d o) i j).val = w/4096 := by
    rw [dropped_label]
    have old := (skip_rules o).2 i j lt
    let x := skip o i
    let y := skip o j
    have gx := List.all_eq_true.mp ok.2 x.val (List.mem_range.mpr x.isLt)
    have gxy := of_decide_eq_true (List.all_eq_true.mp gx y.val (List.mem_range.mpr y.isLt))
    have xi : x.val≠addr w := fun eqn => (skip_rules o).1 i (Fin.ext eqn)
    have yj : y.val≠addr w := fun eqn => (skip_rules o).1 j (Fin.ext eqn)
    exact (edge_value k bounds r x y old.ne).trans (gxy old xi yj)
  apply Erdos132.FourSixClassification.not_one (dropped d o)
    (restrict_realization (drop_embedding d o) physical)
  intro i j lt
  exact Fin.ext ((uniform i j lt).trans (uniform 0 1 (by decide)).symm)

/-- A nonmonochromatic branch stores all ten edge identities and a pair of
permutations. They act on actual sites and on all six palette coordinates. -/
private theorem chart_or_denied (k : Key) (bounds : 0<k.1 ∧ k.1≤6) (r w : ℕ)
    (nonzero : tag w≠0) (ok : branchOK k r w=true) :
    ∃ hk : 0<(chosen w).1 ∧ (chosen w).1≤6,
      chosen w ∈ (shapes w).toList ∧
      Nonempty (Embedding (Padded 5 (chosen w) hk) (addRow (Padded 4 k bounds) (row r))) := by
  simp only [branchOK,if_neg nonzero,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨hd,ps⟩,ph⟩,edgeOK⟩ := ok
  obtain ⟨_,address,lo,hi⟩ := of_decide_eq_true hd
  let hk : 0<(chosen w).1 ∧ (chosen w).1≤6 := ⟨lo,hi⟩
  have inside : chosen w ∈ (shapes w).toList := by
    change (shapes w).getD (addr w) (0,0) ∈ _
    rw [← Array.getElem_eq_getD (h:=address) (0,0)]
    exact Array.getElem_mem_toList address
  have vi : Function.Injective (vertex w) :=
    fun i j e => eq_of_permCheck ps i j (congrArg Fin.val e)
  have ti : Function.Injective (tint w) :=
    fun i j e => eq_of_permCheck ph i j (congrArg Fin.val e)
  let d := addRow (Padded 4 k bounds) (row r)
  let c := Padded 5 (chosen w) hk
  have ordered (i j : Fin 5) (lt : i<j) :
      label d (vertex w i) (vertex w j) = tint w (label c i j) := by
    apply Fin.ext
    rw [show (label d (vertex w i) (vertex w j)).val = _ from
      edge_value k bounds r (vertex w i) (vertex w j) (vi.ne lt.ne)]
    have e := List.all_eq_true.mp edgeOK i.val (List.mem_range.mpr i.isLt)
    have ee := of_decide_eq_true (List.all_eq_true.mp e j.val (List.mem_range.mpr j.isLt))
    simpa only [label,min_eq_left lt.le,max_eq_right lt.le] using
      (show edge k r (siteNat w i.val) (siteNat w j.val) =
        hueNat w (digit 5 (chosen w).2 i.val j.val % (chosen w).1) from ee lt)
  refine ⟨hk,inside,⟨⟨⟨vertex w,vi⟩,⟨tint w,ti⟩,?_⟩⟩⟩
  intro i j diff
  rcases lt_or_gt_of_ne diff with smaller|larger
  · exact ordered i j smaller
  · rw [swap_label d (vertex w i) (vertex w j),swap_label c i j]
    exact ordered j i larger

/-- The live realization chooses a positive root whenever a signed chart
or a four-point equidistant chart is encountered. -/
theorem accept_branch (deniedChart : ∀ q∈negativeKeys.toList, ∀ b : 0<q.1 ∧ q.1≤6,
      ¬ Realizable (Padded 5 q b))
    (k : Key) (bounds : 0<k.1 ∧ k.1≤6) (r w : ℕ)
    (physical : Realizable (addRow (Padded 4 k bounds) (row r)))
    (check : branchOK k r w=true) : Has positiveKeys.toList (addRow (Padded 4 k bounds) (row r)) := by
  by_cases mono : tag w=0
  · exact (impossible_mono k bounds r w physical mono check).elim
  obtain ⟨hk,inside,⟨e⟩⟩ := chart_or_denied k bounds r w mono check
  by_cases pos : tag w=1
  · exact ⟨chosen w,by simpa [shapes,pos] using inside,hk,⟨e⟩⟩
  · have hneg : chosen w∈negativeKeys.toList := by simpa [shapes,pos] using inside
    exact (deniedChart _ hneg hk (restrict_realization e physical)).elim

end Erdos132.FiveSixSeed
#print axioms Erdos132.FiveSixSeed.accept_branch
