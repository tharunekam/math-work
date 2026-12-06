module
import Init
public section

theorem checkedRows : ∀ i<36, i≤i+1 := by
    let ok (i : Nat) : Prop := i≤i+1
    let dOk (i : Nat) : Decidable (ok i) := inferInstanceAs (Decidable (i≤i+1))
    have row {a : Nat} (old : ∀ i<a, ok i)
        (checked : @decide (ok a) (dOk a) = true) : ∀ i<a+1, ok i := by
      intro i hi
      by_cases early : i<a
      · exact old i early
      · have same : i=a := by omega
        exact same.symm ▸ @of_decide_eq_true (ok a) (dOk a) checked
    have beginRows : ∀ i<0, ok i := by intro i hi; omega
    have rows12 : ∀ i<12, ok i :=
      row (row (row (row (row (row (row (row (row (row (row (row (beginRows) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    have rows24 : ∀ i<24, ok i :=
      row (row (row (row (row (row (row (row (row (row (row (row (rows12) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    have rows36 : ∀ i<36, ok i :=
      row (row (row (row (row (row (row (row (row (row (row (row (rows24) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)) (by decide +kernel)
    exact rows36

#print axioms checkedRows
