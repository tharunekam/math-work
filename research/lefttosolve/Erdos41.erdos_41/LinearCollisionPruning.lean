module
prelude
public import Init.Omega
public import Init.Data.List.Basic
public import Init.Data.Bool

@[expose] public section
namespace Erdos41.LinearCollisionPruning

/-- Entry r lists the remaining vertices of the edges with largest vertex r. -/
abbrev Family := Nat → List (List Nat)

def selectedTail (s : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => s x && selectedTail s xs

def activeTails (s : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | xs :: rest => (if selectedTail s xs then 1 else 0) + activeTails s rest

def triggered (F : Family) (s : Nat → Bool) (r : Nat) : Nat :=
  if s r then activeTails s (F r) else 0

def kept (F : Family) (s : Nat → Bool) (r : Nat) : Bool :=
  s r && decide (triggered F s r = 0)

def prefixSum (w : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum w n + w n

def population (s : Nat → Bool) (n : Nat) : Nat :=
  prefixSum (fun r => if s r then 1 else 0) n

theorem kept_sub (F : Family) (s : Nat → Bool) {r : Nat}
    (h : kept F s r = true) : s r = true := by
  simp [kept] at h
  exact h.1

private theorem tail_true (s : Nat → Bool) (xs : List Nat)
    (h : ∀ i, i ∈ xs → s i = true) : selectedTail s xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [selectedTail, Bool.and_eq_true]
    exact ⟨h x (.head _), ih (fun i hi => h i (.tail _ hi))⟩

private theorem active_pos (s : Nat → Bool) (family : List (List Nat)) (xs : List Nat)
    (hm : xs ∈ family) (ht : selectedTail s xs = true) : 0 < activeTails s family := by
  induction family with
  | nil => cases hm
  | cons ys rest ih =>
    cases hm with
    | head =>
      simp [activeTails, ht]
      omega
    | tail _ he =>
      have pos := ih he
      simp only [activeTails]
      omega

/-- Every edge loses a vertex, including when several edges share a maximum. -/
theorem independent (F : Family) (s : Nat → Bool) (r : Nat) (xs : List Nat)
    (he : xs ∈ F r) : ¬ (kept F s r = true ∧ ∀ i, i ∈ xs → kept F s i = true) := by
  intro h
  have htop := h.1
  simp [kept] at htop
  have ht := tail_true s xs (fun i hi => kept_sub F s (h.2 i hi))
  have pos := active_pos s (F r) xs he ht
  simp [triggered, htop.1] at htop
  omega

/-- The first n ranks lose at most the number of triggered edges ending there. -/
theorem prefix_bound (F : Family) (s : Nat → Bool) (n : Nat) :
    population s n ≤ population (kept F s) n + prefixSum (triggered F s) n := by
  unfold population
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum]
    cases hs : s n with
    | false => simp [kept, hs, triggered] at * <;> omega
    | true =>
      cases hz : triggered F s n with
      | zero => simp [kept, hs, hz] at * <;> omega
      | succ v => simp [kept, hs, hz] at * <;> omega

private theorem tail_congr (s t : Nat → Bool) (xs : List Nat)
    (h : ∀ i, i ∈ xs → s i = t i) : selectedTail s xs = selectedTail t xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [selectedTail]
    rw [h x (.head _), ih (fun i hi => h i (.tail _ hi))]

private theorem active_congr (s t : Nat → Bool) (family : List (List Nat))
    (h : ∀ xs, xs ∈ family → ∀ i, i ∈ xs → s i = t i) : activeTails s family = activeTails t family := by
  induction family with
  | nil => rfl
  | cons xs rest ih =>
    simp only [activeTails]
    rw [tail_congr s t xs (h xs (.head _)), ih (fun ys hy => h ys (.tail _ hy))]

/-- Decisions at any rank are unchanged by arbitrary choices beyond that rank. -/
theorem prefix_local (F : Family) (s t : Nat → Bool) (r : Nat)
    (ordered : ∀ xs, xs ∈ F r → ∀ i, i ∈ xs → i ≤ r)
    (agree : ∀ i, i ≤ r → s i = t i) : kept F s r = kept F t r := by
  have same := active_congr s t (F r) (fun xs hx i hi => agree i (ordered xs hx i hi))
  have sr := agree r (Nat.le_refl r)
  have fired : triggered F s r = triggered F t r := by
    unfold triggered
    rw [sr, same]
  let gate : Bool → Nat → Bool := fun pick k => pick && decide (k = 0)
  change gate (s r) (triggered F s r) = gate (t r) (triggered F t r)
  exact (congrArg (fun x => gate x (triggered F s r)) sr).trans
    (congrArg (gate (t r)) fired)

end Erdos41.LinearCollisionPruning

#print axioms Erdos41.LinearCollisionPruning.independent
#print axioms Erdos41.LinearCollisionPruning.prefix_bound
#print axioms Erdos41.LinearCollisionPruning.prefix_local
