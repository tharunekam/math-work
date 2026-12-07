import Mathlib

/-!
# Window counts for dyadic Sidon blocks

All pair counts below are doubled, so the statements use integer polynomials.
The application takes the mass identity and weighted pair budget as hypotheses.
Their interpretation for interval windows is proved in the accompanying note.
-/

namespace SidonWindow

open scoped BigOperators

/-- Twice the number of unordered pairs when the argument is nonnegative. -/
def pairs₂ (x : ℤ) : ℤ := x * (x - 1)

/-- The integer parabola lies above the line through its consecutive values
at `u` and `u+1`. -/
theorem tangent (u x : ℤ) :
    (2 * u) * x - u * (u + 1) ≤ pairs₂ x := by
  by_cases hx : u < x
  · have hp : 0 ≤ (x - u) * (x - u - 1) := mul_nonneg (by omega) (by omega)
    unfold pairs₂
    nlinarith only [hp]
  · have hp : 0 ≤ (x - u) * (x - u - 1) :=
      mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    unfold pairs₂
    nlinarith only [hp]

/-- Given total occupancy `card * u + v`, the balanced distribution gives a
lower bound. The inequality holds for every integer choice of `u`. -/
theorem fixedTotal {ι : Type*} (s : Finset ι) (c : ι → ℤ) (u v : ℤ)
    (mass : (∑ i ∈ s, c i) = (s.card : ℤ) * u + v) :
    (s.card : ℤ) * pairs₂ u + 2 * u * v ≤ ∑ i ∈ s, pairs₂ (c i) := by
  have h : (∑ i ∈ s, ((2 * u) * c i - u * (u + 1))) ≤
      ∑ i ∈ s, pairs₂ (c i) :=
    Finset.sum_le_sum fun i _ => tangent u (c i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, mass] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  unfold pairs₂ at *
  nlinarith only [h]

/-- Sum the balanced lower bounds over rows, each representing a block and a
residue class. In the geometric application `budget` counts each available
positive difference with its window multiplicity. -/
theorem windowCertificate {ι κ : Type*} (rows : Finset ι) (slots : ι → Finset κ)
    (c : ι → κ → ℤ) (u v : ι → ℤ) (h : ℤ)
    (mass : ∀ i ∈ rows, (∑ x ∈ slots i, c i x) = ((slots i).card : ℤ) * u i + v i)
    (budget : (∑ i ∈ rows, ∑ x ∈ slots i, pairs₂ (c i x)) ≤ pairs₂ h) :
    (∑ i ∈ rows, (((slots i).card : ℤ) * pairs₂ (u i) + 2 * u i * v i)) ≤ pairs₂ h :=
  le_trans (Finset.sum_le_sum fun i hi => fixedTotal (slots i) (c i) (u i) (v i) (mass i hi))
    budget

def points : Fin 8 → ℤ := ![45, 64, 90, 128, 181, 256, 362, 512]

def rowSlots (i : Fin 8) : ℤ := 2 ^ (13 + i.val) + 2048 - 1
def rowMass (i : Fin 8) : ℤ := 2048 * points i
def level (i : Fin 8) : ℤ := rowMass i / rowSlots i
def extra (i : Fin 8) : ℤ := rowMass i % rowSlots i

theorem eightMass : ∀ i : Fin 8, rowMass i = rowSlots i * level i + extra i := by
  decide

theorem eightCost :
    (∑ i : Fin 8, (rowSlots i * pairs₂ (level i) + 2 * level i * extra i)) = 4735174 := by
  decide

/-- No family of occupancy rows has both the masses from the eight dyadic
blocks in the note and the pair budget of a width-2048 window. -/
theorem eightImpossible {κ : Type*} (slots : Fin 8 → Finset κ) (c : Fin 8 → κ → ℤ)
    (size : ∀ i, ((slots i).card : ℤ) = rowSlots i)
    (mass : ∀ i, (∑ x ∈ slots i, c i x) = rowMass i)
    (budget : (∑ i : Fin 8, ∑ x ∈ slots i, pairs₂ (c i x)) ≤ pairs₂ 2048) : False := by
  have bound := windowCertificate Finset.univ slots c level extra 2048
    (fun i _ => by rw [mass i, size i, eightMass i]) budget
  simp only [size] at bound
  rw [eightCost] at bound
  norm_num [pairs₂] at bound

end SidonWindow
