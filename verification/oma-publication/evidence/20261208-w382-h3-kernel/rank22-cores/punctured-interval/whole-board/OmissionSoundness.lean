module
prelude
public import Lean
public section

namespace OMA.Erdos142.Omission

/-- Count the physically missing sites on a list of possible omissions. -/
def weight (missing : Nat → Bool) : List Nat → Nat
  | [] => 0
  | x :: xs => (if missing x then 1 else 0) + weight missing xs

def Needs (missing : Nat → Bool) (xs : List Nat) : Prop :=
  ∃ x ∈ xs, missing x = true

theorem positive_of_witness {missing : Nat → Bool} {xs : List Nat}
    (h : Needs missing xs) : 0 < weight missing xs := by
  obtain ⟨x, hx, on⟩ := h
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with eq | later
    · subst y
      simp [weight, on]
    · have tail := ih later
      simp only [weight]
      omega

/-- Separate a potential missing set into a row and its complement. -/
theorem split_weight (missing member : Nat → Bool) (xs : List Nat) :
    weight missing xs = weight missing (xs.filter member) +
      weight missing (xs.filter (fun j => !(member j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hit : member x <;> simp [List.filter_cons, hit, weight, ih] <;> omega

/-- A row of required omissions needs a witness even after all other sites
have been fixed as present. -/
theorem project_required {missing : Nat → Bool} {original eligible : List Nat}
    (h : Needs missing original)
    (fixed : ∀ x ∈ original, x ∉ eligible → missing x = false) :
    Needs missing eligible := by
  obtain ⟨x, hx, on⟩ := h
  by_cases possible : x ∈ eligible
  · exact ⟨x, possible, on⟩
  · have off := fixed x hx possible
    rw [off] at on
    contradiction

def rest (xs row : List Nat) : List Nat := xs.filter (fun j => !(row.contains j))

/-- Check that each row consumes only sites which preceding rows did not use. -/
def packed : List Nat → List (List Nat) → Bool
  | _, [] => true
  | xs, row::rows => row.all xs.contains && packed (rest xs row) rows

theorem packing_lower_bound {missing : Nat → Bool} (rows : List (List Nat)) (xs : List Nat)
    (certified : packed xs rows = true)
    (needs : ∀ row ∈ rows, Needs missing row) :
    rows.length ≤ weight missing xs := by
  induction rows generalizing xs with
  | nil => simp
  | cons row rows ih =>
    have both := Bool.and_eq_true.mp certified
    have head := needs row (by simp)
    have tail := ih (rest xs row) both.2 (fun r hr => needs r (by simp [hr]))
    obtain ⟨j, contained, absent⟩ := head
    have inside := List.all_eq_true.mp both.1 j contained
    have inSelected : j ∈ xs.filter row.contains := by
      exact List.mem_filter.mpr ⟨List.contains_iff_mem.mp inside, List.contains_iff_mem.mpr contained⟩
    have positive := positive_of_witness (xs := xs.filter row.contains) ⟨j, inSelected, absent⟩
    have budget := split_weight missing row.contains xs
    change rows.length ≤ weight missing (xs.filter (fun j => !(row.contains j))) at tail
    simp only [List.length_cons]
    omega

/-- Every branch treats the first missing site of the active row as absent
and all its predecessors as present. -/
def EveryFirst (P : List Nat → Nat → Prop) : List Nat → List Nat → Prop
  | _, [] => True
  | earlier, x::xs => P earlier x ∧ EveryFirst P (x::earlier) xs

theorem first_witness {missing : Nat → Bool} {P : List Nat → Nat → Prop}
    (row earlier : List Nat) (needs : Needs missing row)
    (held : ∀ y ∈ earlier, missing y = false) (checked : EveryFirst P earlier row) :
    ∃ previous x, P previous x ∧ (∀ y ∈ previous, missing y = false) ∧ missing x = true := by
  induction row generalizing earlier with
  | nil => obtain ⟨x, hx, _⟩ := needs; simp at hx
  | cons x xs ih =>
    have children : P earlier x ∧ EveryFirst P (x::earlier) xs := checked
    cases present : missing x with
    | true => exact ⟨earlier, x, children.1, held, present⟩
    | false =>
      obtain ⟨y, hy, on⟩ := needs
      have later : y ∈ xs := by
        rcases List.mem_cons.mp hy with eq | hy'
        · subst y
          rw [present] at on
          contradiction
        · exact hy'
      apply ih (x::earlier) ⟨y, later, on⟩ _ children.2
      intro y hy
      rcases List.mem_cons.mp hy with eq | hy'
      · simpa [eq] using present
      · exact held y hy'

theorem cost_of_omission {missing : Nat → Bool} (xs : List Nat) (x : Nat)
    (available : x ∈ xs) (absent : missing x = true) :
    weight missing (rest xs [x]) + 1 ≤ weight missing xs := by
  have single : x ∈ xs.filter ([x] : List Nat).contains := by
    exact List.mem_filter.mpr ⟨available, by simp⟩
  have one := positive_of_witness (xs := xs.filter ([x] : List Nat).contains) ⟨x, single, absent⟩
  have combined := split_weight missing ([x] : List Nat).contains xs
  unfold rest
  omega

/-- If every first-omission branch requires its residual budget, a further
unit of budget is necessary at their parent. -/
theorem split_lower_bound {missing : Nat → Bool} (xs row : List Nat) (budget : Nat)
    (needs : Needs missing row)
    (children : EveryFirst (fun earlier x =>
      x ∈ xs ∧ ((∀ y ∈ earlier, missing y = false) → missing x = true →
        budget ≤ weight missing (rest xs [x]))) [] row) :
    budget < weight missing xs := by
  obtain ⟨earlier, x, cert, held, absent⟩ := first_witness row [] needs
    (by intro y hy; simp at hy) children
  have localBound := cert.2 held absent
  have cost := cost_of_omission xs x cert.1 absent
  omega

/-- Every physical positive-step four-term progression on a free board
contains a missing site. -/
def Free (s : Nat → Bool) (N : Nat) : Prop :=
  ∀ a d : Nat, 0 < d → a+3*d<N →
    s a=true → s (a+d)=true → s (a+2*d)=true → s (a+3*d)=true → False

theorem physical_row {s : Nat → Bool} {N : Nat} (free : Free s N)
    (a d : Nat) (step : 0<d) (inside : a+3*d<N) :
    Needs (fun j => !(s j)) [a,a+d,a+2*d,a+3*d] := by
  cases h0 : s a with
  | false => exact ⟨a, by simp, by simp [h0]⟩
  | true =>
    cases h1 : s (a+d) with
    | false => exact ⟨a+d, by simp, by simp [h1]⟩
    | true =>
      cases h2 : s (a+2*d) with
      | false => exact ⟨a+2*d, by simp, by simp [h2]⟩
      | true =>
        cases h3 : s (a+3*d) with
        | false => exact ⟨a+3*d, by simp, by simp [h3]⟩
        | true => exact (free a d step inside h0 h1 h2 h3).elim

end OMA.Erdos142.Omission

#print axioms OMA.Erdos142.Omission.packing_lower_bound
#print axioms OMA.Erdos142.Omission.split_lower_bound
#print axioms OMA.Erdos142.Omission.physical_row
