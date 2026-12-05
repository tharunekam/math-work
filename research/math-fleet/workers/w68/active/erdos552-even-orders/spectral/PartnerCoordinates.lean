import Mathlib

namespace W68DefectOneCoordinates

/-- Choose one representative in each orbit of a fixed-point-free involution
of a finite type, with the involution becoming the switch of the Bool coordinate. -/
theorem exists_coordinates {V : Type*} [Fintype V] (T : V → V)
    (invol : Function.Involutive T) (free : ∀ v, T v ≠ v) :
    ∃ (P : Set V) (e : P × Bool ≃ V), ∀ i b, T (e (i,b))=e (i,!b) := by
  classical
  let loc := Fintype.equivFin V
  let P : Set V := {v | loc v < loc (T v)}
  have reverse (v : V) (h : ¬ loc v < loc (T v)) : loc (T v)<loc v :=
    lt_of_le_of_ne (le_of_not_gt h) (fun eq => free v (loc.injective eq))
  let lift (p : P × Bool) : V := if p.2 then T p.1.1 else p.1.1
  let index (v : V) : P × Bool :=
    if h : loc v < loc (T v) then (⟨v,h⟩,false)
    else (⟨T v, by change loc (T v)<loc (T (T v)); rw [invol]; exact reverse v h⟩,true)
  let e : P × Bool ≃ V := {
    toFun := lift
    invFun := index
    left_inv := by
      rintro ⟨⟨v,h⟩,b⟩
      change loc v < loc (T v) at h
      cases b
      · simp [lift,index,h]
      · have no : ¬ loc (T v)<loc (T (T v)) := by rw [invol]; exact not_lt_of_gt h
        simp [lift,index,no,invol,not_lt_of_gt h]
    right_inv := by
      intro v
      by_cases h : loc v < loc (T v)
      · simp [index,lift,h]
      · simp [index,lift,h,invol] }
  refine ⟨P,e,?_⟩
  intro i b
  cases b
  · rfl
  · exact invol i.1

end W68DefectOneCoordinates
