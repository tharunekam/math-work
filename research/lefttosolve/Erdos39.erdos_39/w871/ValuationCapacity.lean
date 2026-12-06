prelude
import Init.Omega
import Init.Data.List.Basic
import Init.Data.Nat.Lemmas

/-! The binary residue-tree capacity bound. A block is represented by its trie
of residues, read from the least significant bit first. Two occupied children
at level r give a difference of binary valuation r. -/

namespace Erdos39.ValuationCapacity

inductive Trie where
  | leaf (occupied : Bool)
  | fork (even odd : Trie)

def marks : Trie → Nat
  | .leaf false => 0
  | .leaf true => 1
  | .fork l r => marks l + marks r

/-- An inactive level allows at most one occupied child in each residue class. -/
def Fits : List Bool → Trie → Prop
  | [], .leaf _ => True
  | b :: bs, .fork l r =>
    Fits bs l ∧ Fits bs r ∧ (b = false → marks l = 0 ∨ marks r = 0)
  | _, _ => False

def capacity : List Bool → Nat
  | [] => 1
  | false :: bs => capacity bs
  | true :: bs => 2 * capacity bs

theorem marks_le_capacity (levels : List Bool) (tree : Trie) (h : Fits levels tree) :
    marks tree ≤ capacity levels := by
  induction levels generalizing tree with
  | nil =>
    cases tree with
    | leaf b => cases b <;> decide
    | fork _ _ => exact False.elim h
  | cons b bs ih =>
    cases tree with
    | leaf _ => exact False.elim h
    | fork l r =>
      obtain ⟨hl, hr, hb⟩ := h
      have al := ih l hl
      have ar := ih r hr
      cases b with
      | false =>
        change marks l + marks r ≤ capacity bs
        rcases hb rfl with he | he <;> omega
      | true =>
        change marks l + marks r ≤ 2 * capacity bs
        omega

/-- The three nonoverlapping choices for each level of two masks of equal length. -/
inductive Split : List Bool → List Bool → List Bool → Prop where
  | nil : Split [] [] []
  | neither {a b c} : Split a b c → Split (false :: a) (false :: b) (false :: c)
  | left {a b c} : Split a b c → Split (true :: a) (false :: b) (true :: c)
  | right {a b c} : Split a b c → Split (false :: a) (true :: b) (true :: c)

theorem capacity_split {a b total} (h : Split a b total) :
    capacity a * capacity b = capacity total := by
  induction h with
  | nil => decide
  | neither _ ih => exact ih
  | left _ ih =>
    simp only [capacity]
    rw [Nat.mul_assoc, ih]
  | right _ ih =>
    simp only [capacity]
    rw [Nat.mul_left_comm, ih]

inductive Assigned : List Bool → List Trie → Prop where
  | empty (unused : List Bool) : Assigned unused []
  | add {new rest total tree trees} :
    Fits new tree → Assigned rest trees → Split new rest total → Assigned total (tree :: trees)

def productMarks : List Trie → Nat
  | [] => 1
  | t :: ts => marks t * productMarks ts

theorem capacity_pos (levels : List Bool) : 0 < capacity levels := by
  induction levels with
  | nil => decide
  | cons b bs ih => cases b <;> simp only [capacity] <;> omega

theorem product_le_capacity {levels trees} (h : Assigned levels trees) :
    productMarks trees ≤ capacity levels := by
  induction h with
  | empty unused => exact capacity_pos unused
  | add hfit _ hsplit ih =>
    rw [← capacity_split hsplit]
    exact Nat.mul_le_mul (marks_le_capacity _ _ hfit) ih

theorem capacity_le_power (levels : List Bool) : capacity levels ≤ 2 ^ levels.length := by
  induction levels with
  | nil => decide
  | cons b bs ih =>
    cases b <;> simp only [capacity, List.length_cons, Nat.pow_succ] <;> omega

/-- Any finite family with disjoint binary branching levels has a product of
populations at most the ambient power of two. -/
theorem product_le_binary_width {levels trees} (h : Assigned levels trees) :
    productMarks trees ≤ 2 ^ levels.length :=
  Nat.le_trans (product_le_capacity h) (capacity_le_power levels)

/-- The 15 exact minimum quotas at scales 15 through 29 cannot be assigned
mutually exclusive binary branching levels at depth 29. -/
theorem no_scale_29_assignment {levels trees} (h : Assigned levels trees)
    (hd : levels.length = 29) (hsize : 5898816000 ≤ productMarks trees) : False := by
  have cap := product_le_binary_width h
  rw [hd] at cap
  have small : (2 : Nat) ^ 29 < 5898816000 := by decide
  omega

end Erdos39.ValuationCapacity
