prelude
import Init.Omega

namespace W388OneHole

def missing (active : Nat → Prop) (row : Nat → Nat) (x : Nat) : Prop :=
  ∀ i, active i → x % i ≠ row i % i

def ownedOnly (active : Nat → Prop) (row : Nat → Nat) (j x : Nat) : Prop :=
  x % j = row j % j ∧ ∀ i, active i → i ≠ j → x % i ≠ row i % i

def change (row : Nat → Nat) (j h i : Nat) : Nat := if i = j then h else row i

/-- Exact local effect of changing one residue, including shared sites. -/
theorem change_missing (active : Nat → Prop) (row : Nat → Nat) (j h x : Nat)
    (enabled : active j) :
    missing active (change row j h) x ↔
      x % j ≠ h % j ∧ (missing active row x ∨ ownedOnly active row j x) := by
  constructor
  · intro now
    have blocked : x % j ≠ h % j := by simpa [change] using now j enabled
    have others (i : Nat) (ok : active i) (ne : i ≠ j) : x % i ≠ row i % i := by
      simpa [change,ne] using now i ok
    refine ⟨blocked,?_⟩
    cases Nat.decEq (x % j) (row j % j) with
    | isTrue yes => exact Or.inr ⟨yes, others⟩
    | isFalse no =>
      refine Or.inl ?_
      intro i ok
      cases Nat.decEq i j with
      | isTrue same => subst i; exact no
      | isFalse ne => exact others i ok ne
  · rintro ⟨blocked,old⟩ i ok
    cases Nat.decEq i j with
    | isTrue same => subst i; simpa [change] using blocked
    | isFalse ne =>
      have safe : x % i ≠ row i % i := by
        cases old with
        | inl was => exact was i ok
        | inr sole => exact sole.2 i ok ne
      simpa [change,ne] using safe

/-- Sending a row with one private site to the hole exchanges the two sites. -/
theorem single_step (active I : Nat → Prop) (row : Nat → Nat) (j h a : Nat)
    (enabled : active j) (hmem : I h) (amem : I a)
    (one : ∀ x, I x → (missing active row x ↔ x = h))
    (privateSite : ∀ x, I x → (ownedOnly active row j x ↔ x = a)) :
    ∀ x, I x → (missing active (change row j h) x ↔ x = a) := by
  have hole : missing active row h := (one h hmem).2 rfl
  have sole : ownedOnly active row j a := (privateSite a amem).2 rfl
  have separated : a % j ≠ h % j := fun eq => hole j enabled (eq.symm.trans sole.1)
  intro x hx
  rw [change_missing active row j h x enabled]
  constructor
  · rintro ⟨safe,old⟩
    cases old with
    | inl was =>
      have id := (one x hx).1 was
      exact False.elim (safe (congrArg (fun b => b % j) id))
    | inr only => exact (privateSite x hx).1 only
  · intro id
    subst x
    exact ⟨separated,Or.inr sole⟩

/-- Sending any row to the unique hole makes that point its only private site. -/
theorem new_private (active I : Nat → Prop) (row : Nat → Nat) (j h : Nat)
    (enabled : active j) (hmem : I h)
    (one : ∀ x, I x → (missing active row x ↔ x = h)) :
    ∀ x, I x → (ownedOnly active (change row j h) j x ↔ x = h) := by
  have hole : missing active row h := (one h hmem).2 rfl
  intro x hx
  constructor
  · rintro ⟨hits,others⟩
    have hit : x % j = h % j := by simpa [change] using hits
    apply (one x hx).1
    intro i ok
    cases Nat.decEq i j with
    | isTrue same =>
      subst i
      exact fun old => hole j enabled (hit.symm.trans old)
    | isFalse ne => simpa [change,ne] using others i ok ne
  · intro id
    subst x
    constructor
    · simp [change]
    · intro i ok ne
      simpa [change,ne] using hole i ok

/-- A row with no private site fills the unique hole and ends the walk. -/
theorem redundant_step (active I : Nat → Prop) (row : Nat → Nat) (j h : Nat)
    (enabled : active j) (one : ∀ x, I x → (missing active row x ↔ x = h))
    (redundant : ∀ x, I x → ¬ownedOnly active row j x) :
    ∀ x, I x → ¬missing active (change row j h) x := by
  intro x hx missed
  have split := (change_missing active row j h x enabled).1 missed
  cases split.2 with
  | inl old =>
    exact split.1 (congrArg (fun b => b % j) ((one x hx).1 old))
  | inr only => exact redundant x hx only

#print axioms change_missing
#print axioms single_step
#print axioms new_private
#print axioms redundant_step

end W388OneHole
