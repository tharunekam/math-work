import Mathlib

/-!
Parameter reconstruction for the exact exceptional Kaprekar histogram families.
This is a supporting lemma for the existing coverage target, not a new reduction
or a standalone completion claim. Source reviewed; awaiting Lean compilation.
-/

namespace MathFleetW11.KaprekarCoverage

def phaseA (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, a, 0, b+1, c+2, c+1, b+2, 0, a+1, 0]

def phaseB (a b c : ℕ) : Fin 10 → ℕ :=
  ![1, c, a+2, b+1, 0, 0, b+1, a+1, c+2, 0]

def phaseC (a b c : ℕ) : Fin 10 → ℕ :=
  ![0, 0, c+2, b+1, a+1, a+1, b+2, c, 1, 0]

def KnownFamilyNat (h : Fin 10 → ℕ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 + 1 = h 4 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 + 1 = h 2 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 + 2 = h 2)

/-- The integer predicate is exactly the arithmetic model's predicate. -/
def KnownFamilyInt (h : Fin 10 → ℤ) : Prop :=
  (h 0 = 1 ∧ h 2 = 0 ∧ h 7 = 0 ∧ h 9 = 0 ∧
    1 ≤ h 3 ∧ 2 ≤ h 4 ∧ h 5 = h 4 - 1 ∧
    h 6 = h 3 + 1 ∧ h 8 = h 1 + 1) ∨
  (h 0 = 1 ∧ h 4 = 0 ∧ h 5 = 0 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ h 6 = h 3 ∧
    h 7 = h 2 - 1 ∧ h 8 = h 1 + 2) ∨
  (h 0 = 0 ∧ h 1 = 0 ∧ h 8 = 1 ∧ h 9 = 0 ∧
    2 ≤ h 2 ∧ 1 ≤ h 3 ∧ 1 ≤ h 4 ∧
    h 5 = h 4 ∧ h 6 = h 3 + 1 ∧ h 7 = h 2 - 2)

theorem knownFamily_nat_of_int (h : Fin 10 → ℕ)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) : KnownFamilyNat h := by
  dsimp only [KnownFamilyInt] at hh
  dsimp only [KnownFamilyNat]
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    right; left
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega⟩
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    right; right
    exact ⟨by omega, by omega, by omega, by omega, by omega,
      by omega, by omega, by omega, by omega, by omega⟩

theorem sum_phaseA (a b c : ℕ) :
    (∑ i : Fin 10, phaseA a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseA, Fin.sum_univ_succ] <;> omega

theorem sum_phaseB (a b c : ℕ) :
    (∑ i : Fin 10, phaseB a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseB, Fin.sum_univ_succ] <;> omega

theorem sum_phaseC (a b c : ℕ) :
    (∑ i : Fin 10, phaseC a b c i) = 8 + 2*(a+b+c) := by
  simp [phaseC, Fin.sum_univ_succ] <;> omega

theorem knownFamily_witness (h : Fin 10 → ℕ) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c := by
  rcases hh with hA | hB | hC
  · rcases hA with ⟨h0, h2, h7, h9, h3, h4, h5, h6, h8⟩
    refine ⟨h 1, h 3 - 1, h 4 - 2, Or.inl ?_⟩
    funext i
    fin_cases i <;> simp [phaseA] <;> omega
  · rcases hB with ⟨h0, h4, h5, h9, h2, h3, h6, h7, h8⟩
    refine ⟨h 2 - 2, h 3 - 1, h 1, Or.inr (Or.inl ?_)⟩
    funext i
    fin_cases i <;> simp [phaseB] <;> omega
  · rcases hC with ⟨h0, h1, h8, h9, h2, h3, h4, h5, h6, h7⟩
    refine ⟨h 4 - 1, h 3 - 1, h 2 - 2, Or.inr (Or.inr ?_)⟩
    funext i
    fin_cases i <;> simp [phaseC] <;> omega

theorem knownFamily_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n) (hh : KnownFamilyNat h) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) := by
  obtain ⟨a, b, c, hf⟩ := knownFamily_witness h hh
  refine ⟨a, b, c, ?_, hf⟩
  have hs : (∑ i : Fin 10, h i) = 8 + 2*(a+b+c) := by
    rcases hf with rfl | rfl | rfl
    · exact sum_phaseA a b c
    · exact sum_phaseB a b c
    · exact sum_phaseC a b c
  exact hs.symm.trans hw

theorem knownFamily_int_with_width (h : Fin 10 → ℕ) (n : ℕ)
    (hw : (∑ i : Fin 10, h i) = n)
    (hh : KnownFamilyInt (fun i => (h i : ℤ))) :
    ∃ a b c : ℕ, 8 + 2*(a+b+c) = n ∧
      (h = phaseA a b c ∨ h = phaseB a b c ∨ h = phaseC a b c) :=
  knownFamily_with_width h n hw (knownFamily_nat_of_int h hh)

end MathFleetW11.KaprekarCoverage

#print "W11_DEVELOPMENT_e94be9df7d766f8b1431edd94eed80a2"
#print axioms _root_.MathFleetW11.KaprekarCoverage.knownFamily_int_with_width
