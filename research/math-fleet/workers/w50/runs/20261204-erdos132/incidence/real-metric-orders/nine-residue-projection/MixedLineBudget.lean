import Std

namespace Erdos132.F9MixedLine

def shortEdges : Nat → Nat
  | 0 | 1 => 0
  | 2 => 1
  | 3 => 3
  | _ => 5

def orderedCost : Nat → Nat → Nat
  | 0, _ => 0
  | 1, b => b
  | 2, 2 | 2, 3 => 3
  | 2, _ => 5
  | 3, 3 => 3
  | 3, _ => 6
  | _, _ => 7

def cost (a b : Nat) : Nat :=
  if a ≤ b then orderedCost a b else orderedCost b a

def admissible (k a b c : Nat) : Bool :=
  decide
    (cost a b ≤ k ∧ cost a c ≤ k ∧ cost b c ≤ k ∧
     ¬ (a = 3 ∧ b = 3 ∧ c = 3) ∧
     (k = 3 →
       ¬ ((0 < a ∧ b = 3 ∧ c = 3) ∨
          (0 < b ∧ a = 3 ∧ c = 3) ∨
          (0 < c ∧ a = 3 ∧ b = 3))))

def lineBudget (k w : Nat) : Prop :=
  ∀ a b c : Fin 5, admissible k a.val b.val c.val = true →
    2 * (a.val * b.val + a.val * c.val + b.val * c.val) +
      w * (shortEdges a.val + shortEdges b.val + shortEdges c.val) ≤
    (k + w) * (a.val + b.val + c.val)

instance (k w : Nat) : Decidable (lineBudget k w) := by
  unfold lineBudget
  infer_instance

theorem one : lineBudget 1 1 := by decide +kernel
theorem two : lineBudget 2 1 := by decide +kernel
theorem three : lineBudget 3 6 := by decide +kernel
theorem four : lineBudget 4 10 := by decide +kernel
theorem five : lineBudget 5 2 := by decide +kernel

structure Row where
  a : Fin 5
  b : Fin 5
  c : Fin 5

def Row.sites (r : Row) : Nat := r.a.val + r.b.val + r.c.val
def Row.cross (r : Row) : Nat :=
  r.a.val * r.b.val + r.a.val * r.c.val + r.b.val * r.c.val
def Row.short (r : Row) : Nat :=
  shortEdges r.a.val + shortEdges r.b.val + shortEdges r.c.val

def total (f : Row → Nat) : List Row → Nat
  | [] => 0
  | r :: rows => f r + total f rows

theorem lineSum {k w : Nat} (checked : lineBudget k w) (rows : List Row)
    (valid : ∀ r ∈ rows, admissible k r.a.val r.b.val r.c.val = true) :
    2 * total Row.cross rows + w * total Row.short rows ≤
      (k + w) * total Row.sites rows := by
  induction rows with
  | nil => simp [total]
  | cons r rows ih =>
    have front := checked r.a r.b r.c (valid r (by simp))
    change 2 * r.cross + w * r.short ≤ (k + w) * r.sites at front
    have tail := ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))
    simp only [total, Nat.mul_add]
    omega

theorem noCollection {k w n : Nat} (checked : lineBudget k w) (rows : List Row)
    (valid : ∀ r ∈ rows, admissible k r.a.val r.b.val r.c.val = true)
    (sitesTwice : total Row.sites rows = n + n)
    (shortMass : n + n ≤ total Row.short rows)
    (many : k * n < total Row.cross rows) : False := by
  have upper := lineSum checked rows valid
  have lower := Nat.mul_le_mul_left w shortMass
  simp only [sitesTwice, Nat.mul_add, Nat.add_mul] at upper lower
  omega

end Erdos132.F9MixedLine

#print axioms Erdos132.F9MixedLine.one
#print axioms Erdos132.F9MixedLine.two
#print axioms Erdos132.F9MixedLine.three
#print axioms Erdos132.F9MixedLine.four
#print axioms Erdos132.F9MixedLine.five
#print axioms Erdos132.F9MixedLine.lineSum
#print axioms Erdos132.F9MixedLine.noCollection
