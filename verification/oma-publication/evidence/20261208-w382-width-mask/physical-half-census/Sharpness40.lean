import Init.Data.List.Lemmas

namespace Erdős142.Sharpness

/-- Forty chosen sites in the registered interval with the 23+17 split. -/
def witness : List Nat :=
  [1,2,3,5,6,8,9,10,17,18,19,21,22,27,29,30,33,34,35,37,38,40,44,
   56,60,63,64,65,69,71,74,76,77,78,81,82,84,88,89,90]

def containsFour (points : List Nat) (a d : Nat) : Bool :=
  points.contains a && points.contains (a+d) && points.contains (a+2*d) &&
    points.contains (a+3*d)

def passes (points : List Nat) : Bool :=
  (List.range 91).all fun a =>
    (List.range 30).all fun gap => !containsFour points a (gap+1)

theorem cardinality : witness.Nodup ∧ witness.length = 40 ∧
    (witness.filter (fun i => decide (i ≤ 45))).length = 23 ∧
    (witness.filter (fun i => decide (45 < i))).length = 17 ∧
    witness.all (fun i => decide (1 ≤ i ∧ i ≤ 90)) = true := by decide +kernel

theorem checked : passes witness = true := by decide +kernel

/-- Each possible positive difference is represented as one plus an element
of Fin 30. The start ranges from zero through ninety. -/
theorem no_four (a : Fin 91) (gap : Fin 30) :
    ¬ (a.val ∈ witness ∧ a.val+(gap.val+1) ∈ witness ∧
       a.val+2*(gap.val+1) ∈ witness ∧ a.val+3*(gap.val+1) ∈ witness) := by
  intro h
  obtain ⟨one,two,three,four⟩ := h
  have all := List.all_eq_true.mp checked a.val (List.mem_range.mpr a.isLt)
  have absent := List.all_eq_true.mp all gap.val (List.mem_range.mpr gap.isLt)
  simp [containsFour, one, two, three, four] at absent

end Erdős142.Sharpness

#print axioms Erdős142.Sharpness.cardinality
#print axioms Erdős142.Sharpness.no_four
