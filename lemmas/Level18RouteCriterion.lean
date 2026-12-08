prelude
import Init.Data.List.Lemmas
import Init.Data.List.Notation
import Init.Data.Nat.Dvd
import Init.Data.Nat.Lemmas
import Init.Tactics

/-! Divisibility propagation on any of the finite level-18 successor paths. -/
namespace Level18RouteCriterion

structure Row where
  multiplier : Nat
  seed : Nat
  common : Nat
  left : List Nat
  right : Option (List Nat)

def endpoint (p : Nat) : List Nat → Nat
  | [] => p
  | s :: ss => endpoint s ss

def follows (p : Nat) : List Nat → Bool
  | [] => true
  | s :: ss => decide (s ∣ p+1) && follows s ss

def localVertices (w : Row) : List Nat :=
  w.seed :: w.common :: (w.left ++ w.right.getD [])

def valid (w : Row) : Bool :=
  follows w.seed w.left &&
  match w.right with
  | none => decide (w.common^2 ∣ endpoint w.seed w.left + 1)
  | some rs =>
    follows w.seed rs && decide (endpoint w.seed w.left ≠ endpoint w.seed rs ∧
      w.common ∣ endpoint w.seed w.left + 1 ∧ w.common ∣ endpoint w.seed rs + 1)

structure Rules (Eligible Present : Nat → Prop) : Prop where
  successor {p r : Nat} : Eligible p → Eligible r → Present p → r ∣ p+1 → Present r
  square {p r : Nat} : Eligible p → Eligible r → Present p → r^2 ∣ p+1 → False
  collision {p s r : Nat} : Eligible p → Eligible s → Eligible r → Present p → Present s →
    p ≠ s → r ∣ p+1 → r ∣ s+1 → False

private theorem endpoint_present {E P : Nat → Prop} (rules : Rules E P) (xs : List Nat)
    {p : Nat} (eligible : E p) (present : P p) (inside : ∀ x ∈ xs, E x)
    (path : follows p xs = true) : E (endpoint p xs) ∧ P (endpoint p xs) := by
  induction xs generalizing p with
  | nil => exact ⟨eligible,present⟩
  | cons s ss ih =>
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp path
    have es := inside s (.head _)
    exact ih es (rules.successor eligible es present (of_decide_eq_true step))
      (fun x hx => inside x (.tail _ hx)) tail

/-- A verified terminal square or a pair of different suppliers excludes its common seed. -/
theorem forbids_seed {E P : Nat → Prop} (rules : Rules E P) (w : Row)
    (inside : ∀ x ∈ localVertices w, E x) (cert : valid w = true) : ¬ P w.seed := by
  intro present
  have eq := inside w.seed (.head _)
  have er := inside w.common (.tail _ (.head _))
  have left (x : Nat) (hx : x ∈ w.left) : E x :=
    inside x (.tail _ (.tail _ (List.mem_append_left _ hx)))
  obtain ⟨route,terminal⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨ep, pp⟩ := endpoint_present rules w.left eq present left route
  cases shape : w.right with
  | none =>
    rw [shape] at terminal
    exact rules.square ep er pp (of_decide_eq_true terminal)
  | some rs =>
    rw [shape] at terminal
    obtain ⟨second,meet⟩ := Bool.and_eq_true_iff.mp terminal
    have right (x : Nat) (hx : x ∈ rs) : E x := by
      apply inside x
      apply List.Mem.tail
      apply List.Mem.tail
      apply List.mem_append_right
      simpa only [shape, Option.getD_some] using hx
    obtain ⟨es,sp⟩ := endpoint_present rules rs eq present right second
    obtain ⟨ne,d1,d2⟩ := of_decide_eq_true meet
    exact rules.collision ep es er pp sp ne d1 d2

end Level18RouteCriterion
