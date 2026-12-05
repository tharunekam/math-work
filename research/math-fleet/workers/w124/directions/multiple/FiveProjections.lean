import Std

/-!
A Steiner 2-(66,6,1) design with five disjoint 13-direction projections.
Each projection meets a block in zero, one or three points and induces an
STS(13). The five projections leave a single direction at infinity.
The statements below start at the indicated incidence and cross-pair counts.
-/
namespace MO460505.FiveProjections

inductive Kind
  | none | single | double
  deriving DecidableEq

/-- How many of the five projections supply three points to this block. -/
def multiplicity : Kind → Nat
  | .none => 0
  | .single => 1
  | .double => 2

def count (k : Kind) (blocks : List Kind) : Nat := blocks.count k

theorem partition (blocks : List Kind) :
    count .none blocks + count .single blocks + count .double blocks = blocks.length ∧
    count .single blocks + 2 * count .double blocks = (blocks.map multiplicity).sum := by
  induction blocks with
  | nil => decide
  | cons k ks ih =>
    unfold count at *
    cases k <;> simp [multiplicity] at * <;> omega

/-- There are 26 secants to each projection. A block with no secant must use
the unique direction outside the five projections, which lies on 13 blocks. -/
theorem noDoubleSecant (blocks : List Kind)
    (size : blocks.length = 143)
    (secants : (blocks.map multiplicity).sum = 5 * 26)
    (infinity : count .none blocks ≤ 13) :
    count .double blocks = 0 ∧ count .none blocks = 13 ∧ count .single blocks = 130 := by
  have h := partition blocks
  omega

/-- For groups a,b use oab to count a-secants omitting b, oba conversely.
The remaining three classes have 78 secants in total. Each omits at most one
of a,b. ca and cb are the two omission-column sums. -/
theorem crossPairInventory (oab oba ca cb ab ba others : Nat)
    (aSecants : ab + oab = 26)
    (bSecants : ba + oba = 26)
    (otherSecants : others + ca + cb = 78 + oab + oba)
    (pairs : 13 + 3 * ab + 3 * ba + others = 169) :
    ca + cb + 2 * (oab + oba) = 78 := by omega

/-- Sum the pair relation over the four other groups. All row sums are 26,
and all omission columns together total 130. -/
theorem omissionColumn (ca otherCols row : Nat)
    (outgoing : row = 26) (total : ca + otherCols = 130)
    (fourPairs : 4 * ca + otherCols + 2 * (row + ca) = 4 * 78) :
    ca = 26 := by omega

theorem oppositeOmissions (oab oba : Nat)
    (pairs : 26 + 26 + 2 * (oab + oba) = 78) :
    oab + oba = 13 := by omega

/-- For a point in group a and another group b, among the twelve incident
secants every incident block focusing on b accounts for two omissions of b.
The block at infinity supplies the thirteenth baseline cross pair. -/
theorem pointOmissionParity (missing focus single : Nat)
    (incidence : missing + focus + single = 12)
    (crossPairs : 1 + 3 * focus + single = 13) :
    missing = 2 * focus ∧ 2 ∣ missing := by
  constructor
  · omega
  · exact ⟨focus, by omega⟩

#print axioms pointOmissionParity
#print axioms partition
#print axioms noDoubleSecant
#print axioms crossPairInventory
#print axioms omissionColumn
#print axioms oppositeOmissions

end MO460505.FiveProjections
