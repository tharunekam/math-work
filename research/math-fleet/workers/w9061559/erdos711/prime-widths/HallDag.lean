prelude
import HallReflection

namespace PrimeWidth.Hall

universe u

private theorem passes_of_cut {α : Type u} (join : α → α → α) (size : α → Nat)
    (target : Nat) (rows : List (List α)) (need : Nat) (used : α)
    (cut : target≤size used ∨ rows.length<need) :
    passes join size target rows need used = true := by
  cases rows with
  | nil =>
    simp only [List.length_nil] at cut
    simp only [passes,decide_eq_true_eq]
    exact cut.symm
  | cons row tail =>
    simp only [List.length_cons] at cut
    rcases cut with enough | impossible
    · simp [passes,enough]
    · by_cases enough : target≤size used
      · simp [passes,enough]
      · simp [passes,enough,impossible]

/-- A successor is discharged by enough occupied slots or by too few
remaining rows, or is explicitly present in the supplied next layer. -/
def acknowledged {α : Type u} [DecidableEq α] (size : α → Nat) (target left : Nat)
    (next : List (Nat × α)) (need : Nat) (used : α) : Bool :=
  decide (target≤size used ∨ left<need ∨ (need,used)∈next)

private theorem acknowledged_sound {α : Type u} [DecidableEq α] (join : α → α → α)
    (size : α → Nat) (target : Nat) (tail : List (List α)) (next : List (Nat×α))
    (need : Nat) (used : α)
    (accept : acknowledged size target tail.length next need used = true)
    (children : ∀ c∈next, passes join size target tail c.1 c.2=true) :
    passes join size target tail need used=true := by
  simp only [acknowledged,decide_eq_true_eq] at accept
  rcases accept with done|impossible|listed
  · exact passes_of_cut _ _ _ _ _ _ (Or.inl done)
  · exact passes_of_cut _ _ _ _ _ _ (Or.inr impossible)
  · exact children _ listed

def checkedCell {α : Type u} [DecidableEq α] (join : α → α → α) (size : α → Nat)
    (target left : Nat) (row : List α) (next : List (Nat×α)) (c : Nat×α) : Bool :=
  if target≤size c.2 then true
  else if left+1<c.1 then true
  else match c.1 with
    | 0 => false
    | k+1 => acknowledged size target left next (k+1) c.2 &&
        row.all (fun x => acknowledged size target left next k (join c.2 x))

/-- Verify local closure of the listed layers. The starting layer is passed
separately. Each supplied layer belongs to exactly one subsequent depth. -/
def verifyLayers {α : Type u} [DecidableEq α] (join : α → α → α) (size : α → Nat)
    (target : Nat) : List (List α) → List (Nat×α) → List (List (Nat×α)) → Bool
  | [], front, [] => front.all (fun c => passes join size target [] c.1 c.2)
  | row::tail, front, next::more =>
      front.all (checkedCell join size target tail.length row next) &&
      verifyLayers join size target tail next more
  | _, _, _ => false

theorem verifyLayers_implies_passes {α : Type u} [DecidableEq α]
    (join : α → α → α) (size : α → Nat) (target : Nat)
    (rows : List (List α)) (front : List (Nat×α)) (layers : List (List (Nat×α)))
    (verified : verifyLayers join size target rows front layers = true) :
    ∀ c∈front, passes join size target rows c.1 c.2=true := by
  induction rows generalizing front layers with
  | nil =>
    cases layers with
    | nil => exact List.all_eq_true.mp verified
    | cons => simp [verifyLayers] at verified
  | cons row tail ih =>
    cases layers with
    | nil => simp [verifyLayers] at verified
    | cons next more =>
      simp only [verifyLayers,Bool.and_eq_true] at verified
      have kids := ih next more verified.2
      intro c hc
      obtain ⟨need,used⟩ := c
      have step := List.all_eq_true.mp verified.1 (need,used) hc
      by_cases enough : target≤size used
      · exact passes_of_cut _ _ _ _ _ _ (Or.inl enough)
      by_cases impossible : tail.length+1<need
      · exact passes_of_cut _ _ _ _ _ _ (Or.inr impossible)
      cases need with
      | zero => simp [checkedCell,enough,impossible] at step
      | succ k =>
        simp only [checkedCell,if_neg enough,if_neg impossible,Bool.and_eq_true] at step
        simp only [passes,if_neg enough,if_neg impossible,Bool.and_eq_true]
        exact ⟨acknowledged_sound _ _ _ _ _ _ _ step.1 kids,
          List.all_eq_true.mpr (fun x hx => acknowledged_sound _ _ _ _ _ _ _
            (List.all_eq_true.mp step.2 x hx) kids)⟩

/-- The finite local certificate proves the Hall bound on every complete
selection. No relationship between the frontiers must be trusted. -/
theorem verified_hall {α : Type u} [DecidableEq α] (join : α → α → α) (size : α → Nat)
    (grow : ∀ a b, size a≤size (join a b)) (target : Nat) (rows : List (List α))
    (start finish : α) (layers : List (List (Nat×α)))
    (verified : verifyLayers join size target rows [(target,start)] layers=true)
    (chosen : Selection join rows target start finish) : target≤size finish :=
  passes_sound _ _ grow _ _ _ _ _
    (verifyLayers_implies_passes _ _ _ _ _ _ verified (target,start) (by simp)) chosen

#print axioms verifyLayers_implies_passes
#print axioms verified_hall

end PrimeWidth.Hall
