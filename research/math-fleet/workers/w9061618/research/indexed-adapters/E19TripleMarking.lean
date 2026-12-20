import Init.Data.List.Lemmas
import Init.Omega

namespace E19TripleMarking

/-- Choose k positions in their list order. Marking positions gives each
subfamily exactly once when the input lists distinct rows. -/
def selections {α : Type u} : Nat → List α → List (List α)
  | 0, _ => [[]]
  | _ + 1, [] => []
  | k + 1, x :: xs => selections (k + 1) xs ++ (selections k xs).map (x :: ·)

def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n (k + 1) + binomial n k

theorem selections_length {α : Type u} (rows : List α) (k : Nat) :
    (selections k rows).length = binomial rows.length k := by
  induction rows generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [selections, List.length_append, List.length_map, ih, List.length_cons, binomial]

def marks {α : Type u} (k : Nat) (families : List (List α)) : List (List α × List α) :=
  families.flatMap fun rows => (selections k rows).map fun chosen => (rows, chosen)

theorem marks_length {α : Type u} (k n : Nat) (families : List (List α))
    (uniform : ∀ rs ∈ families, rs.length = n) :
    (marks k families).length = families.length * binomial n k := by
  induction families with
  | nil => simp [marks]
  | cons r rs ih =>
    have tail : ∀ ys ∈ rs, ys.length = n := fun ys hy => uniform ys (List.mem_cons_of_mem _ hy)
    calc
      (marks k (r :: rs)).length = (selections k r).length + (marks k rs).length := by
        simp only [marks, List.flatMap_cons, List.length_append, List.length_map]
      _ = binomial n k + rs.length * binomial n k := by
        rw [selections_length, uniform r List.mem_cons_self, ih tail]
      _ = (r :: rs).length * binomial n k := by
        rw [List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem count_five {α : Type u} (families : List (List α)) (answer : Nat)
    (uniform : ∀ rs ∈ families, rs.length = 5)
    (counted : (marks 3 families).length = answer * 10) : families.length = answer := by
  rw [marks_length 3 5 families uniform] at counted
  change families.length * 10 = answer * 10 at counted
  omega

theorem count_six {α : Type u} (families : List (List α)) (answer : Nat)
    (uniform : ∀ rs ∈ families, rs.length = 6)
    (counted : (marks 3 families).length = answer * 20) : families.length = answer := by
  rw [marks_length 3 6 families uniform] at counted
  change families.length * 20 = answer * 20 at counted
  omega

end E19TripleMarking
#print axioms E19TripleMarking.selections_length
#print axioms E19TripleMarking.marks_length
#print axioms E19TripleMarking.count_five
#print axioms E19TripleMarking.count_six
