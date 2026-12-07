prelude
import Init.Data.List.Lemmas
import Init.Omega

namespace PrimeWidth.Hall

universe u

/-- Select exactly k rows from the input, and one allowable phase from each
selected row. The final set is obtained by adjoining phases to the start. -/
inductive Selection {α : Type u} (join : α → α → α) :
    List (List α) → Nat → α → α → Prop where
  | nil (start : α) : Selection join [] 0 start start
  | skip {tail k start finish} (head : List α)
      (rest : Selection join tail k start finish) :
      Selection join (head::tail) k start finish
  | take {tail k start finish phase} (head : List α) (chosen : phase ∈ head)
      (rest : Selection join tail k (join start phase) finish) :
      Selection join (head::tail) (k+1) start finish

theorem Selection.count_le {α : Type u} {join : α → α → α}
    {rows k start finish} (tr : Selection join rows k start finish) : k ≤ rows.length := by
  induction tr with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => simp only [List.length_cons]; omega
  | take _ _ _ ih => simp only [List.length_cons]; omega

theorem Selection.size_le {α : Type u} {join : α → α → α} (size : α → Nat)
    (grow : ∀ a b, size a ≤ size (join a b))
    {rows k start finish} (tr : Selection join rows k start finish) : size start ≤ size finish := by
  induction tr with
  | nil => exact Nat.le_refl _
  | skip _ _ ih => exact ih
  | take _ _ _ ih => exact Nat.le_trans (grow _ _) ih

/-- Decide whether every way of selecting exactly need further rows meets
the original Hall target. Checking stops when the union is large enough
or too few rows remain to complete the selection. -/
def passes {α : Type u} (join : α → α → α) (size : α → Nat) (target : Nat) :
    List (List α) → Nat → α → Bool
  | [], need, used => decide (0<need ∨ target≤size used)
  | row::tail, need, used =>
    if target≤size used then true
    else if tail.length+1<need then true
    else match need with
      | 0 => false
      | k+1 =>
        passes join size target tail (k+1) used &&
        row.all (fun phase => passes join size target tail k (join used phase))

theorem passes_sound {α : Type u} (join : α → α → α) (size : α → Nat)
    (grow : ∀ a b, size a≤size (join a b)) (target : Nat)
    (rows : List (List α)) (need : Nat) (start finish : α)
    (pass : passes join size target rows need start = true)
    (tr : Selection join rows need start finish) : target≤size finish := by
  induction rows generalizing need start finish with
  | nil =>
    cases tr
    simpa [passes] using pass
  | cons row tail ih =>
    by_cases enough : target≤size start
    · exact Nat.le_trans enough (tr.size_le size grow)
    · have possible := tr.count_le
      simp only [List.length_cons] at possible
      have room : ¬tail.length+1<need := Nat.not_lt_of_ge possible
      cases need with
      | zero => simp [passes,enough,room] at pass
      | succ k =>
        simp only [passes,if_neg enough,if_neg room,Bool.and_eq_true] at pass
        cases tr with
        | skip _ rest => exact ih _ _ _ pass.1 rest
        | take _ chosen rest => exact ih _ _ _ (List.all_eq_true.mp pass.2 _ chosen) rest

#print axioms passes_sound

end PrimeWidth.Hall
