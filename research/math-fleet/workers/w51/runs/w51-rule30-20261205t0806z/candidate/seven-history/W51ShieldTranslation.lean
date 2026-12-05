import Init

/-! Worst-case waiting times on the nonempty finite successor sets of a
moving strip. Equality after three pairs at one level propagates to all
later levels when the complete vector has translated by a constant. -/

namespace W51.ShieldTranslation

def largest {α : Type} (v : α → Nat) : List α → Nat → Nat
  | [],best => best
  | y::ys,best => largest v ys (max best (v y))

private theorem shifted_max (a b c : Nat) : max (a+c) (b+c)=max a b+c := by
  by_cases h : a≤b
  · rw [Nat.max_eq_right h,Nat.max_eq_right (by omega : a+c≤b+c)]
  · rw [Nat.max_eq_left (by omega : b≤a),Nat.max_eq_left (by omega : b+c≤a+c)]

theorem largest_shift {α : Type} (v : α → Nat) (ys : List α) (best c : Nat) :
    largest (fun x => v x+c) ys (best+c)=largest v ys best+c := by
  induction ys generalizing best with
  | nil => rfl
  | cons y ys ih =>
    simpa only [largest,shifted_max] using ih (max best (v y))

def advance {α : Type} (first : α → α) (others : α → List α) (delay : α → Nat)
    (v : α → Nat) (x : α) : Nat := delay x + largest v (others x) (v (first x))

theorem advance_shift {α : Type} (first : α → α) (others : α → List α) (delay v : α → Nat)
    (c : Nat) (x : α) : advance first others delay (fun y => v y+c) x=advance first others delay v x+c := by
  simp only [advance,largest_shift,Nat.add_assoc]

def values {α : Type} (first : α → α) (others : α → List α) (delay : α → Nat) : Nat → α → Nat
  | 0 => fun _ => 0
  | n+1 => advance first others delay (values first others delay n)

theorem propagate {α : Type} (first : α → α) (others : α → List α) (delay : α → Nat)
    (a period increment : Nat)
    (base : ∀ x, values first others delay (a+period) x=values first others delay a x+increment)
    (k : Nat) (x : α) :
    values first others delay (a+k+period) x=values first others delay (a+k) x+increment := by
  induction k generalizing x with
  | zero => simpa only [Nat.add_zero] using base x
  | succ k ih =>
    have same : values first others delay (a+k+period)=fun y => values first others delay (a+k) y+increment := funext ih
    rw [show a+(k+1)+period=(a+k+period)+1 by omega,
      show a+(k+1)=(a+k)+1 by omega,values,values,same,advance_shift]

#print axioms largest_shift
#print axioms advance_shift
#print axioms propagate
end W51.ShieldTranslation
