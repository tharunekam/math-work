import Init

namespace MultiSectorWitness

/-- Candidate minimum total deficits, indexed by sector count. -/
def minimum (r : Nat) : Nat :=
  [0, 114, 250, 397, 533, 669, 816, 952, 1371, 2073, 2492, 3194, 3896,
   4598, 5300, 6002, 6704][r]?.getD 0

/-- Sum of the upper binary exponents of the attaining tuple. -/
def widthSum (r : Nat) : Nat :=
  [0, 653, 1432, 2274, 3053, 3832, 4674, 5453, 7853, 11874, 14274, 18295,
   22316, 26337, 30358, 34379, 38400][r]?.getD 0

/-- Explicit attaining deficits for each sector count from one through sixteen. -/
def word : Nat → List Nat
  | 1 => [114]
  | 2 => [114, 136]
  | 3 => [125, 136, 136]
  | 4 => [125, 136, 136, 136]
  | 5 => [125, 136, 136, 136, 136]
  | 6 => List.replicate 6 136
  | 7 => List.replicate 7 136
  | 8 => List.replicate 7 136 ++ [419]
  | 9 => List.replicate 6 136 ++ List.replicate 3 419
  | r => List.replicate (16 - r) 136 ++ List.replicate (2 * r - 16) 419

def binaryWidth (d : Nat) : Nat := (53 ^ d).log2 + 1

/-- The binary exponent at each positive deficit gives the first dyadic power
strictly above its power of 53. -/
def positiveGap (d : Nat) : Prop :=
  0 < d ∧ 2 ^ (binaryWidth d - 1) ≤ 53 ^ d ∧ 53 ^ d < 2 ^ binaryWidth d

instance (d : Nat) : Decidable (positiveGap d) := by
  unfold positiveGap
  infer_instance

/-- Integer form of the joint strict ratio bound. -/
def belowCap (deficit width : Nat) : Prop :=
  64 * 53 ^ 10 * 2 ^ width < 65 * (53 ^ 10 + 1) * 53 ^ deficit

instance (d w : Nat) : Decidable (belowCap d w) := by
  unfold belowCap
  infer_instance

/-- The tuple realizes both table entries and satisfies the strict joint bound. -/
def realizes (r : Nat) (ds : List Nat) : Prop :=
  ds.length = r ∧ ds.sum = minimum r ∧
  (∀ d ∈ ds, positiveGap d) ∧
  (ds.map binaryWidth).sum = widthSum r ∧
  belowCap ds.sum (ds.map binaryWidth).sum

instance (r : Nat) (ds : List Nat) : Decidable (realizes r ds) := by
  unfold realizes
  infer_instance

set_option exponentiation.threshold 40000 in
private theorem allWords : ∀ i : Fin 16, realizes (i.val + 1) (word (i.val + 1)) := by
  decide +kernel

theorem word_realizes (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 16) : realizes r (word r) := by
  have ix : r - 1 < 16 := by omega
  have eq : r - 1 + 1 = r := by omega
  simpa only [eq] using allWords ⟨r - 1, ix⟩

theorem attains (r : Nat) (lo : 1 ≤ r) (hi : r ≤ 16) :
    ∃ ds : List Nat, realizes r ds :=
  ⟨word r, word_realizes r lo hi⟩

#print axioms word_realizes
#print axioms attains

end MultiSectorWitness

