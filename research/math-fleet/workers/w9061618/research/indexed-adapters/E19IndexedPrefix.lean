import Init.Data.List.Lemmas
import Init.Omega

namespace E19IndexedPrefix

def catalog {β : Type v} (previous : Nat → List β) (depth : Nat)
    (next : List β) (n : Nat) : List β :=
  if n = depth + 1 then next else previous n

/-- One successor theorem for an exact length extends a census for every
shorter length. The original list and its representation relation are preserved. -/
theorem extend {α : Type u} {β : Type v} {legal : List α → Prop}
    {represents : List α → β → Prop} {depth : Nat}
    {previous : Nat → List β} {next : List β}
    (before : ∀ {rs : List α}, legal rs → rs.Nodup → rs.length ≤ depth →
      ∃ p ∈ previous rs.length, represents rs p)
    (step : ∀ {x : α} {xs : List α}, legal (x :: xs) → (x :: xs).Nodup →
      xs.length = depth → ∃ p ∈ next, represents (x :: xs) p)
    {rows : List α} (ok : legal rows) (distinct : rows.Nodup)
    (size : rows.length ≤ depth + 1) :
    ∃ p ∈ catalog previous depth next rows.length, represents rows p := by
  by_cases small : rows.length ≤ depth
  · have ne : rows.length ≠ depth + 1 := by omega
    simpa only [catalog, if_neg ne] using before ok distinct small
  · cases rows with
    | nil => simp at small
    | cons x xs =>
      have endSize : (x :: xs).length = depth + 1 := by omega
      have tailSize : xs.length = depth := by
        simp only [List.length_cons] at endSize
        omega
      simpa only [catalog, if_pos endSize] using step ok distinct tailSize

end E19IndexedPrefix
#print axioms E19IndexedPrefix.extend
