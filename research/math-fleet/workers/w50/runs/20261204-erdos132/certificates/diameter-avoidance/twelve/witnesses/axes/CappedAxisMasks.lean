module
prelude
public import CappedSparseRows

@[expose] public section

namespace Erdos132.CappedAxisMasks
open Erdos132.FourCoefficient
open Erdos132.CappedSparseRows

/-- Lexicographically ordered unordered pairs from the six or seven boundary sites. -/
def chords : Shape → Array (Nat × Nat)
  | .hex => #[(1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]
  | .hept => #[(0,1), (0,2), (0,3), (0,4), (0,5), (0,6), (1,2), (1,3), (1,4), (1,5), (1,6), (2,3), (2,4), (2,5), (2,6), (3,4), (3,5), (3,6), (4,5), (4,6), (5,6)]

/-- The set of chords parallel to each boundary chord, by index in `chords`. -/
def masks : Shape → Array Nat
  | .hex => #[1025, 4354, 2052, 8232, 656, 8232, 16448, 656, 4354, 656, 1025, 2052, 4354, 8232, 16448]
  | .hept => #[1050625, 33794, 532484, 16904, 4240, 65824, 393280, 4240, 65824, 16904, 33794, 1050625, 4240, 532484, 16904, 33794, 65824, 393280, 393280, 532484, 1050625]

def bit (c : Shape) (a b : Nat) : Bool := ((masks c)[a]?.getD 0).testBit b

def parallel (c : Shape) (i j k l : Nat) : Prop :=
  let m := mul (modulus c)
  let d := sub (add (edge c i l) (edge c j k)) (add (edge c i k) (edge c j l))
  m d d = scale 4 (m (edge c i j) (edge c k l))

instance (c : Shape) (i j k l : Nat) : Decidable (parallel c i j k l) := by
  unfold parallel
  infer_instance

def pair (c : Shape) (index : Nat) : Nat × Nat := (chords c)[index]?.getD (0,0)

def agrees (c : Shape) (a b : Nat) : Bool :=
  let u := pair c a
  let v := pair c b
  decide (parallel c u.1 u.2 v.1 v.2) == bit c a b

theorem sound (c : Shape) (a b : Nat) (valid : agrees c a b = true) :
    parallel c (pair c a).1 (pair c a).2 (pair c b).1 (pair c b).2 ↔ bit c a b = true := by
  have eq : decide (parallel c (pair c a).1 (pair c a).2 (pair c b).1 (pair c b).2) =
      bit c a b := beq_iff_eq.mp valid
  rw [← eq, decide_eq_true_eq]

end Erdos132.CappedAxisMasks
