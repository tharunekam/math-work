module
public import CyclicTranslation
public import EmptyShadow0
public import EmptyShadow1
public import EmptyShadow2
public import EmptyShadow3
public import EmptyShadow4
public import EmptyShadow5
import all CyclicTranslation
import all EmptyShadow0
import all EmptyShadow1
import all EmptyShadow2
import all EmptyShadow3
import all EmptyShadow4
import all EmptyShadow5

public section
namespace E19CyclicShadow

def allEmptyShadows : List (List Nat) :=
  EmptyShadow0.configurations ++ (EmptyShadow1.configurations ++ (EmptyShadow2.configurations ++ (EmptyShadow3.configurations ++ (EmptyShadow4.configurations ++ (EmptyShadow5.configurations)))))

private theorem noEdges : allEmptyShadows.all (fun masks =>
    (List.finRange 13).all (fun x => !(coOccurs masks (Fin.last 12) x))) = true := by
  decide +kernel

/-- All 36 listed shadow obstructions exclude every pair-sum rule using only
twelve colors, including arbitrary source and palette labelings. -/
theorem all_36_exclude_raw_charts (masks : List Nat) (h : masks ∈ allEmptyShadows) :
    ¬ ∃ (label decode : Fin 13 → Fin 13) (omitted : Fin 13),
      (∀ x, decode (label x) = x) ∧ (∀ c, label (decode c) = c) ∧
      ∀ x y, x ≠ y → coOccurs masks x y = false → label x + label y ≠ omitted := by
  rintro ⟨label,decode,omitted,linv,rinv,pairs⟩
  have isolated (x : Fin 13) : coOccurs masks (Fin.last 12) x = false := by
    have check := List.all_eq_true.mp (List.all_eq_true.mp noEdges masks h) x (List.mem_finRange x)
    simpa only [Bool.not_eq_true'] using check
  have normalized := (shift_to_hole (coOccurs masks) (Fin.last 12) isolated
    label decode omitted linv rinv pairs).2
  simp only [allEmptyShadows,List.mem_append] at h
  rcases h with h|h|h|h|h|h
  · exact EmptyShadow0.excluded masks h normalized
  · exact EmptyShadow1.excluded masks h normalized
  · exact EmptyShadow2.excluded masks h normalized
  · exact EmptyShadow3.excluded masks h normalized
  · exact EmptyShadow4.excluded masks h normalized
  · exact EmptyShadow5.excluded masks h normalized

#print axioms all_36_exclude_raw_charts
end E19CyclicShadow
