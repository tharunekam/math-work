import Mathlib

namespace W28SharpSixExpected

def extend (xs : List (ℤ × ℕ)) (p : ℕ) : List (ℤ × ℕ) :=
  xs.map (fun a => ((p : ℤ) * a.1, (p - 1) * a.2)) ++
  xs.map (fun a => (((p - 1 : ℕ) : ℤ) * a.1, a.2))

def denominator : ℤ := 510510

def atoms : List (ℤ × ℕ) :=
  let base := ([2, 3, 5, 7, 11, 13, 17] : List ℕ).foldl extend [(1, 1)]
  base.map (fun a => (64 * a.1, a.2))

def intervalMass (lo hi : ℤ) : List (ℤ × ℕ) → ℕ
  | [] => 0
  | a :: rest =>
      (if lo ≤ a.1 ∧ a.1 < hi then a.2 else 0) + intervalMass lo hi rest

def binWeight (z j : ℤ) : ℕ :=
  intervalMass (z + j * denominator) (z + (j + 1) * denominator) atoms

end W28SharpSixExpected

open W28SharpSixExpected in
def W28ExpectedInteger : Prop :=
  (∀ z : ℤ, 40 * denominator ≤ z → z ≤ 56 * denominator →
    ∃ low high : ℤ, -4 ≤ low ∧ low ≤ 3 ∧ -4 ≤ high ∧ high ≤ 3 ∧
      499 * binWeight z low ≤ 15 * binWeight z high) ∧
  ([-4, -3, -2, -1, 0, 1, 2, 3] : List ℤ).map (binWeight 24074577) =
    [3992, 120, 128, 2400, 2000, 1440, 1536, 1328]

namespace W28SharpSixExpected

noncomputable def centreIndex (x : ℝ) : ℤ := ⌈(32672640 : ℝ)*x⌉

noncomputable def density (x : ℝ) (j : ℤ) : ℝ := 64*(binWeight (centreIndex x) j : ℝ)/510510

end W28SharpSixExpected

open W28SharpSixExpected in
def W28Expected : Prop :=
  (∀ (x : ℝ) (v b : ℤ), (x + (b : ℝ)/64 ≤ (v : ℝ)/32672640 ∧
    (v : ℝ)/32672640 < x + ((b : ℝ)+1)/64) ↔
    (centreIndex x + b*denominator ≤ v ∧ v < centreIndex x+(b+1)*denominator)) ∧
  W28ExpectedInteger ∧
  ((∀ x L : ℝ, 5/8 ≤ x → x ≤ 7/8 → 0 < L →
    ∃ i j : ℤ, -4 ≤ i ∧ i ≤ 3 ∧ -4 ≤ j ∧ j ≤ 3 ∧
      (242/257 : ℝ)*L ≤ max |density x i-L| |density x j-L|) ∧
  (∀ j : ℤ, -4 ≤ j → j ≤ 3 →
    |density (14/19) j-65792/255255| ≤ (242/257 : ℝ)*(65792/255255)))
