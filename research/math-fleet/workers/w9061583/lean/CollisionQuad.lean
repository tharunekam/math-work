module
prelude
public import Init.Omega
public import Init.Data.List.Nat.Sum
public import Init.Data.List.Lemmas

@[expose] public section

namespace Erdos28.CollisionEnergy

/-- Sum a natural-valued weight over a list, retaining multiplicities. -/
def mass {α : Type} : List α → (α → Nat) → Nat
  | [], _ => 0
  | x :: xs, f => f x + mass xs f

private theorem add_mass {α : Type} (xs : List α) (f g : α → Nat) :
    mass xs (fun x => f x + g x) = mass xs f + mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x + g x) + mass xs (fun a => f a + g a) =
      (f x + mass xs f) + (g x + mass xs g)
    rw [ih]
    omega

private theorem zero_mass {α : Type} (xs : List α) : mass xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [mass,Nat.zero_add] using ih

private theorem mass_congr {α : Type} (xs : List α) (f g : α → Nat)
    (same : ∀ x, x ∈ xs → f x = g x) : mass xs f = mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change f x + mass xs f = g x + mass xs g
    rw [same x (by simp), ih (fun y hy => same y (List.mem_cons_of_mem x hy))]

theorem swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    mass xs (fun x => mass ys (f x)) = mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (zero_mass ys).symm
  | cons x xs ih =>
    change mass ys (f x) + mass xs (fun a => mass ys (f a)) =
      mass ys (fun y => f x y + mass xs (fun a => f a y))
    rw [add_mass,ih]

private theorem left_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => c*f x) = c*mass xs f := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [mass,ih,Nat.mul_add]

private theorem right_scale {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    mass xs (fun x => f x*c) = mass xs f*c := by
  simpa only [Nat.mul_comm c] using left_scale xs c f

def indicator (p : Prop) [Decidable p] : Nat := if p then 1 else 0

/-- Count every ordered quadruple, including repetitions of summands. -/
def quads (xs : List Nat) (f : Nat → Nat → Nat → Nat → Nat) : Nat :=
  mass xs (fun a => mass xs (fun b => mass xs (fun c => mass xs (f a b c))))

/-- The sign is retained even when the second summand is larger. -/
def diff (a b : Nat) : Int := (a : Int) - (b : Int)

theorem sum_eq_difference_quads (xs : List Nat) :
    quads xs (fun a b c d => indicator (a+b=c+d)) =
    quads xs (fun a b c d => indicator (diff a b=diff c d)) := by
  unfold quads
  apply mass_congr
  intro a _
  calc
    _ = mass xs (fun b => mass xs (fun c => mass xs (fun d =>
          indicator (diff a c=diff d b)))) := by
      apply mass_congr
      intro b _
      apply mass_congr
      intro c _
      apply mass_congr
      intro d _
      have eq : (a+b=c+d) ↔ (diff a c=diff d b) := by unfold diff; omega
      simp only [eq]
    _ = mass xs (fun c => mass xs (fun b => mass xs (fun d =>
          indicator (diff a c=diff d b)))) :=
      swap xs xs (fun b c => mass xs (fun d => indicator (diff a c=diff d b)))
    _ = _ := by
      apply mass_congr
      intro c _
      exact swap xs xs (fun b d => indicator (diff a c=diff d b))

#print axioms sum_eq_difference_quads

end Erdos28.CollisionEnergy
