import Init

namespace Erdos132.ThirdGradeMass

/-- A line of child residue digits in characteristic three, padded with empty children. -/
structure Block where
  first : Fin 5
  second : Fin 5
  third : Fin 5

def size (v : Block) : Nat := v.first.val + v.second.val + v.third.val

def cross (v : Block) : Nat :=
  v.first.val * v.second.val + v.first.val * v.third.val + v.second.val * v.third.val

def pairs (s : Nat) : Nat := s * (s - 1) / 2

/-- The two points and three points in a forbidden unit-distance K₂,₃ may lie
on either side of the partition into one child and its complement. -/
def twoCircles (a b : Nat) : Prop :=
  (3 ≤ a → b ≤ 1) ∧ (2 ≤ a → b ≤ 2)

def oneColor (v : Block) : Prop :=
  twoCircles v.first.val (v.second.val + v.third.val) ∧
  twoCircles v.second.val (v.first.val + v.third.val) ∧
  twoCircles v.third.val (v.first.val + v.second.val)

def diamondCap (v : Block) : Prop :=
  (v.first.val = 4 → v.second.val + v.third.val ≤ 3) ∧
  (v.second.val = 4 → v.first.val + v.third.val ≤ 3) ∧
  (v.third.val = 4 → v.first.val + v.second.val ≤ 3)

def hasChildAndOthers (v : Block) (c outside : Nat) : Prop :=
  (v.first.val = c ∧ outside ≤ v.second.val + v.third.val) ∨
  (v.second.val = c ∧ outside ≤ v.first.val + v.third.val) ∨
  (v.third.val = c ∧ outside ≤ v.first.val + v.second.val)

instance (a b : Nat) : Decidable (twoCircles a b) := by unfold twoCircles; infer_instance
instance (v : Block) : Decidable (oneColor v) := by unfold oneColor; infer_instance
instance (v : Block) : Decidable (diamondCap v) := by unfold diamondCap; infer_instance
instance (v : Block) (c outside : Nat) : Decidable (hasChildAndOthers v c outside) := by
  unfold hasChildAndOthers
  infer_instance

/-- The degree bound four counts each bank edge exactly once per subparent. -/
theorem cross_cap (v : Block) : cross v ≤ 4 * size v := by
  have h : ∀ a b c : Fin 5, cross ⟨a,b,c⟩ ≤ 4 * size ⟨a,b,c⟩ := by decide +kernel
  exact h v.first v.second v.third

/-- All unordered pairs in a one-colour subparent together cost at most two per site. -/
theorem one_small (v : Block) (h : oneColor v) :
    size v ≤ 5 ∧ pairs (size v) ≤ 2 * size v := by
  have check : ∀ a b c : Fin 5, oneColor ⟨a,b,c⟩ →
      size ⟨a,b,c⟩ ≤ 5 ∧ pairs (size ⟨a,b,c⟩) ≤ 2 * size ⟨a,b,c⟩ := by decide +kernel
  exact check v.first v.second v.third h

/-- Two abundant colours force a triangle with four exterior sites in the
same subparent, after applying the two-colour cap around every diamond. -/
theorem two_shape (v : Block) (h : 2 * size v < cross v) (cap : diamondCap v) :
    7 ≤ size v ∧ hasChildAndOthers v 3 4 := by
  have check : ∀ a b c : Fin 5, 2 * size ⟨a,b,c⟩ < cross ⟨a,b,c⟩ →
      diamondCap ⟨a,b,c⟩ → 7 ≤ size ⟨a,b,c⟩ ∧ hasChildAndOthers ⟨a,b,c⟩ 3 4 := by
    decide +kernel
  exact check v.first v.second v.third h cap

/-- Three abundant colours force a diamond with six exterior sites in the same subparent. -/
theorem three_shape (v : Block) (h : 3 * size v < cross v) :
    10 ≤ size v ∧ hasChildAndOthers v 4 6 := by
  have check : ∀ a b c : Fin 5, 3 * size ⟨a,b,c⟩ < cross ⟨a,b,c⟩ →
      10 ≤ size ⟨a,b,c⟩ ∧ hasChildAndOthers ⟨a,b,c⟩ 4 6 := by decide +kernel
  exact check v.first v.second v.third h

#print axioms cross_cap
#print axioms one_small
#print axioms two_shape
#print axioms three_shape

end Erdos132.ThirdGradeMass
