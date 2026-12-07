prelude
import LeastWheelUnit
import SelectMissingRight
import SeamPhases

namespace W388GapPersistence

/-- The exceptional width is determined entirely by the old wheel. Every fresh odd prime
    selects exactly two opposite ordinary boundaries with that width. -/
theorem classify_arbitrary_wheel {m : Nat} (hm : 3 ≤ m) :
    ∃ s, 2 ≤ s ∧ s < m ∧ m.Coprime s ∧
      (∀ j, 2 ≤ j → j < s → ¬m.Coprime j) ∧
      (∀ a b, a*b=s → a=1 ∨ b=1) ∧
      ∀ q, 3 ≤ q → m.Coprime q → (∀ x, (¬q ∣ x) → q.Coprime x) →
        ∃ R, R < q ∧ q ∣ R*m+1 ∧ 0 < R ∧ 0 < q-R ∧ q-R < q ∧ R ≠ q-R ∧
          ∀ t, 0 < t → t < q →
            (t = R → IsGap (m*q) (t*m-1) (t*m+s)) ∧
            (t = q-R → IsGap (m*q) (t*m-s) (t*m+1)) ∧
            (t ≠ R → t ≠ q-R → IsGap (m*q) (t*m-1) (t*m+1)) := by
  obtain ⟨s,s2,room,su,first,least,prime⟩ := least_wheel_unit hm
  refine ⟨s,s2,room,su,first,prime,?_⟩
  intro q q3 cop unit
  obtain ⟨R,rt,hit⟩ := select_missing_right (by omega : 0 < q) cop
  exact ⟨R,rt,hit,classify_seams_first_unit q3 s2 (least q (by omega) cop) room
    cop unit su first rt hit⟩

#print axioms classify_arbitrary_wheel

end W388GapPersistence
