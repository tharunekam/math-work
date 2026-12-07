module
prelude
public import Init.Omega
public import Init.Data.Fin.Fold
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Bitwise.Lemmas
public import Init.RCases

@[expose] public section
namespace W868.OddWord

universe u

/-- The coordinate sum in the ternary field, where each negative sign is represented by 2. -/
def scalarSum (length signs : Nat) : Nat :=
  ((List.range length).foldl (fun x i => x + (if signs.testBit i then 2 else 1)) 0) % 3

theorem scalar_one : ∀ s : Fin 2, scalarSum 1 s.val ≠ 0 := by decide

theorem scalar_three : ∀ s : Fin 8, scalarSum 3 s.val = 0 ↔ s.val=0 ∨ s.val=7 := by decide

theorem scalar_five : ∀ s : Fin 32, scalarSum 5 s.val = 0 ↔
    [1,2,4,8,16,30,29,27,23,15].contains s.val := by decide

/-- At a one-negative homogeneous word, the integer discrepancy counts the
positive-positive and negative-negative carries in a sum of two representatives. -/
theorem odd_length_of_one_negative_carries (n positive negative : Nat)
    (odd : n % 2 = 1) (unique : positive ≤ 1)
    (balance : (n : Int) - 2 = 3 * ((positive : Int) - (negative : Int))) :
    n=5 ∧ positive=1 ∧ negative=0 := by omega

/-- Support information at a position-two sum. For one operand, the middle
of the other operand is its first or third coordinate according to its order. -/
structure SecondSlot {D : Type u} (add : D → D → D → Prop)
    (first mid third : D → Nat) : Prop where
  rise : ∀ {a b c}, add a b c → mid a < mid c ∧ mid b < mid c
  start : ∀ {a b c}, add a b c → first c < mid a ∧ first c < mid b
  partner : ∀ {a b c}, add a b c →
    (mid b < mid a ∧ mid b = first a) ∨
    (mid a < mid b ∧ mid b = third a ∧ first b = mid a)

/-- Three faces of a positively oriented tetrahedron contradict the
position-two support constraints. The proof also applies after order reversal. -/
theorem second_slot_no_tetrahedron {D : Type u} {add : D → D → D → Prop}
    {first mid third : D → Nat} (h : SecondSlot add first mid third)
    {u v t w y z : D} (uv : add u v w) (vt : add v t y) (uy : add u y z) : False := by
  have growth := (h.rise vt).1
  have early := (h.start vt).1
  rcases h.partner uv with ⟨hv,ev⟩ | ⟨hv,ev,fv⟩
  · rcases h.partner uy with ⟨hy,ey⟩ | ⟨hy,ey,fy⟩
    · omega
    · omega
  · rcases h.partner uy with ⟨hy,ey⟩ | ⟨hy,ey,fy⟩
    · omega
    · omega

end W868.OddWord

#print axioms W868.OddWord.scalar_one
#print axioms W868.OddWord.scalar_three
#print axioms W868.OddWord.scalar_five
#print axioms W868.OddWord.odd_length_of_one_negative_carries
#print axioms W868.OddWord.second_slot_no_tetrahedron
