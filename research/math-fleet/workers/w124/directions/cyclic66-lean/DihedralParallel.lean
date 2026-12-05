import Std

/-! Count the fixed blocks of a reflection in a putative dihedral action
on a Steiner 2-(66,6,1) design, using both kinds of invariant point pair. -/
namespace MO460505.DihedralParallel

inductive Fixed
  | none | two | four | six
  deriving DecidableEq

def fixedPairs : Fixed → Nat
  | .none => 0 | .two => 1 | .four => 6 | .six => 15

def swapsInBlock : Fixed → Nat
  | .none => 3 | .two => 2 | .four => 1 | .six => 0

def swapsInSpace : Fixed → Nat
  | .none => 33 | .two => 32 | .four => 31 | .six => 30

def count (f : Fixed) : List Fixed → Nat
  | [] => 0
  | x :: xs => (if f = x then 1 else 0) + count f xs

theorem fixedMomentIdentities (blocks : List Fixed) :
    blocks.length =
      count .none blocks + count .two blocks + count .four blocks + count .six blocks ∧
    (blocks.map fixedPairs).sum =
      count .two blocks + 6 * count .four blocks + 15 * count .six blocks ∧
    (blocks.map swapsInBlock).sum =
      3 * count .none blocks + 2 * count .two blocks + count .four blocks := by
  induction blocks with
  | nil => decide
  | cons x xs ih =>
    obtain ⟨h0,h1,h2⟩ := ih
    cases x <;> simp [count, fixedPairs, swapsInBlock] <;> omega

def inventory : Fixed → Nat × Nat × Nat × Nat
  | .none => (11,0,0,0) | .two => (10,1,0,0)
  | .four => (10,0,1,0) | .six => (10,0,0,1)

/-- Each possible number of reflection-fixed points forces exactly eleven
fixed blocks. If there are fixed points, they are all on the single fixed
block that contains any of them. -/
theorem reflectionInventory (f : Fixed) (blocks : List Fixed)
    (cap : blocks.length ≤ 13)
    (fixedCoverage : (blocks.map fixedPairs).sum = fixedPairs f)
    (swappedCoverage : (blocks.map swapsInBlock).sum = swapsInSpace f) :
    blocks.length = 11 ∧
    (count .none blocks, count .two blocks, count .four blocks, count .six blocks) =
      inventory f := by
  obtain ⟨h0,h1,h2⟩ := fixedMomentIdentities blocks
  cases f <;> simp [fixedPairs, swapsInSpace, inventory] at fixedCoverage swappedCoverage ⊢ <;> omega

#print axioms reflectionInventory

end MO460505.DihedralParallel
