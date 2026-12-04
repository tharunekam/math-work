import Mathlib

namespace MathFleetVegaDegree34

abbrev V := Fin 16

def W8 : V → ℤ := ![63,119,119,119,119,147,119,119,111,123,119,123,123,119,63,147]
def W9 : V → ℤ := ![147,119,119,119,119,63,119,119,123,111,119,123,123,119,147,63]
def W10 : V → ℤ := ![126,98,98,98,98,126,98,98,102,102,98,102,102,112,42,126]
def W11 : V → ℤ := ![63,119,119,119,119,147,119,119,123,123,119,111,123,119,147,63]
def W12 : V → ℤ := ![147,119,119,119,119,63,119,119,123,123,119,123,111,119,63,147]
def W13 : V → ℤ := ![126,98,98,98,98,126,98,98,102,102,112,102,102,98,126,42]

def W (i j : V) : ℤ :=
  match i.val with
  | 8 => W8 j
  | 9 => W9 j
  | 10 => W10 j
  | 11 => W11 j
  | 12 => W12 j
  | 13 => W13 j
  | _ => 0

def A (i : V) : ℤ := 336 + if i = 0 then 168 else 0
def B (i : V) : ℤ := 336 + if i = 5 then 168 else 0
def R (i : V) : ℤ := W10 i + W13 i
def diff (i : V) : ℤ := (if i = 0 then 1 else 0) - (if i = 5 then 1 else 0)
def ell (i : V) : ℤ :=
  if i = 0 ∨ i = 5 then 1778112
  else if i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 12 then 169344 else 0

def tensor (i j k : V) : ℤ :=
  88200 * R i -
    A i * (W10 j * W11 k + W13 j * W8 k) -
    B i * (W10 j * W9 k + W13 j * W12 k)

def corrected (i j k : V) : ℤ :=
  tensor i j k - diff i * diff j * ell k

def symmetrized (i j k : V) : ℤ :=
  corrected i j k + corrected i k j + corrected j i k +
    corrected j k i + corrected k i j + corrected k j i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem symmetrized_nonneg : ∀ i j k : V, 0 ≤ symmetrized i j k := by
  decide

theorem ell_nonneg : ∀ i : V, 0 ≤ ell i := by decide

noncomputable def weight (p : V → ℝ) (i : V) : ℝ :=
  (∑ j, (W i j : ℝ) * p j) / 1050
noncomputable def degree0 (p : V → ℝ) : ℝ := 17 / 50 - (2 / 25) * p 0
noncomputable def degree5 (p : V → ℝ) : ℝ := 17 / 50 - (2 / 25) * p 5

end MathFleetVegaDegree34
