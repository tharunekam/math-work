import ConicGenericBank
import ConicPolynomialReductionSoundness

namespace Erdos132.ConicGeneric
open Erdos132.ConicForest (Leaf)
open Erdos132.ConicReduction (Reduction reduction_sound)
open Erdos132.RealRootCover (Coeffs val val_agree)

/-- A genuinely measured seven-spoke word with a nonexceptional parameter
has an entry in the concrete list of Cramer charts. -/
theorem bank_to_chart (t : ℝ) (bad : List Coeffs) (sites : List Entry)
    (ws : List Reduction) (rows : List Routed) (b : Leaf)
    (checked : dispatch bad sites ws rows=true) (member : b∈rows.map Prod.fst)
    (parameter : ∀ j,j<bad.length → val t (bad.getD j [])≠0)
    (root : val t b.2=0) : ∃ e∈sites,e.chart.word=b.1 := by
  obtain ⟨verified,routes⟩:=Bool.and_eq_true_iff.mp checked
  obtain ⟨⟨p,k⟩,inRows,eq⟩:=List.mem_map.mp member
  change p=b at eq
  subst p
  have chosen:=List.all_eq_true.mp routes _ inRows
  cases k with
  | chart i =>
    cases he : sites[i]? with
    | none => simp [routeOK,he] at chosen
    | some e =>
      simp only [routeOK,he,Bool.and_eq_true_iff,decide_eq_true_eq] at chosen
      exact ⟨e,List.mem_of_getElem? he,chosen.1.symm⟩
  | exceptional i =>
    cases h : ws[i]? with
    | none => simp [routeOK,h] at chosen
    | some w =>
      simp only [routeOK,h] at chosen
      obtain ⟨certificate,one⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified w (List.mem_of_getElem? h))
      have raw : val t w.raw=0 := (val_agree t _ _ chosen).symm.trans root
      have out:=reduction_sound t bad w parameter certificate raw
      have fixed:=val_agree t _ _ one
      rw [out] at fixed
      simp [val] at fixed

end Erdos132.ConicGeneric
#print axioms Erdos132.ConicGeneric.bank_to_chart
