import Semantics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
namespace W01MO364725.TwoComponent
set_option maxHeartbeats 2000000

theorem survivor_support : indices.filter (selected survivor) = [1,3,7,8,9,10] ∧
    ((indices.filter (selected survivor)).map tvec) =
      [(0,2),(1,-2),(1,2),(2,-1),(2,0),(2,1)] ∧ candidate survivor = true := by decide +kernel

def survivorPatterns : List (List Int) := [[-11,-9,9,11],
[-11,-9,10,10],
[-11,-4,4,11],
[-11,0,0,11],
[-11,0,2,9],
[-10,-10,9,11],
[-10,-10,10,10],
[-10,0,0,10],
[-10,0,4,8],
[-9,-8,8,9],
[-9,-2,0,11],
[-9,0,0,9],
[-8,-4,0,10],
[-8,-4,4,8],
[-8,0,0,8],
[-8,2,2,4],
[-4,-2,-2,8],
[-4,0,0,4],
[-2,-2,2,2],
[-2,0,0,2],
[0,0,0,0]]

theorem survivor_records (t : List Int) (ht : t ∈ patterns.toList) (hf : fits survivor t = true) :
    t ∈ survivorPatterns := by
  have h : patterns.toList.all (fun p => !fits survivor p || survivorPatterns.contains p) = true := by decide +kernel
  simpa [hf] using List.all_eq_true.mp h t ht
theorem actual_templates :
    ordered 0 2 3 1 3 4 = [-10,0,4,8] ∧
    ordered 0 4 3 3 4 1 = [-4,-2,-2,8] ∧
    ordered 0 1 3 1 4 1 = [-9,-2,0,11] ∧
    ordered 0 2 1 1 2 3 = [-10,-10,9,11] := by decide +kernel

noncomputable section
def unit (i : Nat) : Space := Finsupp.single i 1
-- A,B,C,D,E,F have zero-based indices 9,1,7,3,10,8.
def r₁ : Space := unit 7 + unit 3 - unit 9
def r₂ : Space := unit 7 - unit 3 - (unit 1 + unit 1)
def r₃ : Space := unit 10 - unit 8 - unit 1
def r₄ : Space := unit 10 + unit 8 - (unit 9 + unit 9)
theorem physicalRow0 : relation [-11,-9,9,11] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow1 : relation [-11,-9,10,10] = -r₄ := by
  norm_num [relation,oneFace,unit,r₄, Finsupp.single_neg]
  abel
theorem physicalRow2 : relation [-11,-4,4,11] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow3 : relation [-11,0,0,11] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow4 : relation [-11,0,2,9] = -r₃ := by
  norm_num [relation,oneFace,unit,r₃, Finsupp.single_neg]
  abel
theorem physicalRow5 : relation [-10,-10,9,11] = r₄ := by
  norm_num [relation,oneFace,unit,r₄, Finsupp.single_neg]
  abel
theorem physicalRow6 : relation [-10,-10,10,10] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow7 : relation [-10,0,0,10] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow8 : relation [-10,0,4,8] = r₁ := by
  norm_num [relation,oneFace,unit,r₁, Finsupp.single_neg]
  abel
theorem physicalRow9 : relation [-9,-8,8,9] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow10 : relation [-9,-2,0,11] = r₃ := by
  norm_num [relation,oneFace,unit,r₃, Finsupp.single_neg]
  abel
theorem physicalRow11 : relation [-9,0,0,9] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow12 : relation [-8,-4,0,10] = -r₁ := by
  norm_num [relation,oneFace,unit,r₁, Finsupp.single_neg]
  abel
theorem physicalRow13 : relation [-8,-4,4,8] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow14 : relation [-8,0,0,8] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow15 : relation [-8,2,2,4] = -r₂ := by
  norm_num [relation,oneFace,unit,r₂, Finsupp.single_neg]
  abel
theorem physicalRow16 : relation [-4,-2,-2,8] = r₂ := by
  norm_num [relation,oneFace,unit,r₂, Finsupp.single_neg]
  abel
theorem physicalRow17 : relation [-4,0,0,4] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow18 : relation [-2,-2,2,2] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow19 : relation [-2,0,0,2] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]
theorem physicalRow20 : relation [0,0,0,0] = 0 := by
  norm_num [relation,oneFace,unit, Finsupp.single_neg]

theorem survivor_class (t : List Int) (ht : t ∈ patterns.toList) (hf : fits survivor t = true) :
    relation t ∈ ([0,r₁,-r₁,r₂,-r₂,r₃,-r₃,r₄,-r₄] : List Space) := by
  have hh := survivor_records t ht hf
  simp only [survivorPatterns,List.mem_cons,List.not_mem_nil,or_false] at hh
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [physicalRow0]
  · simp [physicalRow1]
  · simp [physicalRow2]
  · simp [physicalRow3]
  · simp [physicalRow4]
  · simp [physicalRow5]
  · simp [physicalRow6]
  · simp [physicalRow7]
  · simp [physicalRow8]
  · simp [physicalRow9]
  · simp [physicalRow10]
  · simp [physicalRow11]
  · simp [physicalRow12]
  · simp [physicalRow13]
  · simp [physicalRow14]
  · simp [physicalRow15]
  · simp [physicalRow16]
  · simp [physicalRow17]
  · simp [physicalRow18]
  · simp [physicalRow19]
  · simp [physicalRow20]

/-- Four independent genuine relation vectors, over the rationals. -/
theorem survivor_independent (a b c d : ℚ) (h : a • r₁ + b • r₂ + c • r₃ + d • r₄ = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  have hC := DFunLike.congr_fun h 7
  have hD := DFunLike.congr_fun h 3
  have hE := DFunLike.congr_fun h 10
  have hF := DFunLike.congr_fun h 8
  norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.single_apply,Finsupp.smul_apply] at hC hD hE hF
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

/-- The two coordinate equations give an explicit expression in those four rows. -/
theorem survivor_generates (a b c d e f : ℚ) (hx : 2*a+c+d+2*e+2*f=0)
    (hy : 2*b+2*c-2*d+e-f=0) :
    a • unit 9 + b • unit 1 + c • unit 7 + d • unit 3 + e • unit 10 + f • unit 8 =
      ((c+d)/2) • r₁ + ((c-d)/2) • r₂ + ((e-f)/2) • r₃ + ((e+f)/2) • r₄ := by
  ext i
  by_cases hA : i = 9
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; linarith
  by_cases hB : i = 1
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; linarith
  by_cases hC : i = 7
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hD : i = 3
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hE : i = 10
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  by_cases hF : i = 8
  · subst i; norm_num [r₁,r₂,r₃,r₄,unit,Finsupp.smul_apply,Finsupp.single_apply]; ring
  simp [r₁,r₂,r₃,r₄,unit,Ne.symm hA,Ne.symm hB,
    Ne.symm hC,Ne.symm hD,Ne.symm hE,Ne.symm hF]

#print axioms survivor_support
#print axioms survivor_records
#print axioms actual_templates
#print axioms survivor_class
#print axioms survivor_independent
#print axioms survivor_generates
end
end W01MO364725.TwoComponent
