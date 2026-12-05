prelude
import Init.Data.List.Lemmas
import Init.Tactics
set_option Elab.async false

namespace W247.Parity

def weight : List Bool → List Bool → Bool
  | a :: as, b :: bs => (a && b) ^^ weight as bs
  | _, _ => false

def add : List Bool → List Bool → List Bool
  | a :: as, b :: bs => (a ^^ b) :: add as bs
  | _, _ => []

private theorem bitIdentity (a b c u v : Bool) :
    ((a && (b ^^ c)) ^^ (u ^^ v)) = (((a && b) ^^ u) ^^ ((a && c) ^^ v)) := by
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

theorem linear (values a b : List Bool) (h : a.length = b.length) :
    weight values (add a b) = (weight values a ^^ weight values b) := by
  induction values generalizing a b with
  | nil => rfl
  | cons v vs ih =>
    cases a with
    | nil => cases b <;> simp_all [add,weight]
    | cons x xs =>
      cases b with
      | nil => simp at h
      | cons y ys =>
        simp only [List.length_cons,Nat.succ.injEq] at h
        change ((v && (x ^^ y)) ^^ weight vs (add xs ys)) = _
        rw [ih xs ys h]
        exact bitIdentity v x y _ _

theorem zero (values : List Bool) (n : Nat) :
    weight values (List.replicate n false) = false := by
  induction values generalizing n with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero => rfl
    | succ n => simp [List.replicate_succ,weight,ih]

#print axioms linear
#print axioms zero
end W247.Parity
