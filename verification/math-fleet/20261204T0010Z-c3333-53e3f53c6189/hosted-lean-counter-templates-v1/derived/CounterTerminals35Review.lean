import SignedGateAssembly35Review

open Std.Sat

namespace Packing35.CounterTerminalsReview

open SignedGateAssemblyReview
universe u

def areaTerminal : CNF (Fin 7) :=
  ⟨#[
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, true)],
    [(0, true), (1, false), (2, true), (3, true), (4, true), (5, true), (6, true)],
    [(0, false), (1, false), (2, true), (3, true), (4, true), (5, true), (6, true)],
    [(0, true), (1, true), (2, false), (3, true), (4, true), (5, true), (6, true)],
    [(0, false), (1, true), (2, false), (3, true), (4, true), (5, true), (6, true)],
    [(0, false), (1, false), (2, false), (3, true), (4, true), (5, true), (6, true)],
    [(0, true), (1, true), (2, true), (3, false), (4, true), (5, true), (6, true)],
    [(0, false), (1, true), (2, true), (3, false), (4, true), (5, true), (6, true)],
    [(0, true), (1, false), (2, true), (3, false), (4, true), (5, true), (6, true)],
    [(0, true), (1, true), (2, false), (3, false), (4, true), (5, true), (6, true)],
    [(0, false), (1, true), (2, false), (3, false), (4, true), (5, true), (6, true)],
    [(0, true), (1, false), (2, false), (3, false), (4, true), (5, true), (6, true)],
    [(0, false), (1, false), (2, false), (3, false), (4, true), (5, true), (6, true)],
    [(0, false), (1, true), (2, true), (3, true), (4, false), (5, true), (6, true)],
    [(0, true), (1, false), (2, true), (3, true), (4, false), (5, true), (6, true)],
    [(0, false), (1, false), (2, true), (3, true), (4, false), (5, true), (6, true)],
    [(0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (6, true)],
    [(0, true), (1, false), (2, false), (3, true), (4, false), (5, true), (6, true)],
    [(0, false), (1, false), (2, false), (3, true), (4, false), (5, true), (6, true)],
    [(0, true), (1, true), (2, true), (3, false), (4, false), (5, true), (6, true)],
    [(0, false), (1, true), (2, true), (3, false), (4, false), (5, true), (6, true)],
    [(0, false), (1, false), (2, true), (3, false), (4, false), (5, true), (6, true)],
    [(0, true), (1, true), (2, false), (3, false), (4, false), (5, true), (6, true)],
    [(0, false), (1, true), (2, false), (3, false), (4, false), (5, true), (6, true)],
    [(0, true), (1, false), (2, false), (3, false), (4, false), (5, true), (6, true)],
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, false), (6, true)],
    [(0, false), (1, true), (2, true), (3, true), (4, true), (5, false), (6, true)],
    [(0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true)],
    [(0, false), (1, false), (2, true), (3, true), (4, true), (5, false), (6, true)],
    [(0, false), (1, true), (2, false), (3, true), (4, true), (5, false), (6, true)],
    [(0, true), (1, false), (2, false), (3, true), (4, true), (5, false), (6, true)],
    [(0, false), (1, false), (2, false), (3, true), (4, true), (5, false), (6, true)],
    [(0, true), (1, true), (2, true), (3, false), (4, true), (5, false), (6, true)],
    [(0, true), (1, false), (2, true), (3, false), (4, true), (5, false), (6, true)],
    [(0, false), (1, false), (2, true), (3, false), (4, true), (5, false), (6, true)],
    [(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (6, true)],
    [(0, false), (1, true), (2, false), (3, false), (4, true), (5, false), (6, true)],
    [(0, false), (1, false), (2, false), (3, false), (4, true), (5, false), (6, true)],
    [(0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (6, true)],
    [(0, false), (1, true), (2, true), (3, true), (4, false), (5, false), (6, true)],
    [(0, true), (1, false), (2, true), (3, true), (4, false), (5, false), (6, true)],
    [(0, true), (1, true), (2, false), (3, true), (4, false), (5, false), (6, true)],
    [(0, false), (1, true), (2, false), (3, true), (4, false), (5, false), (6, true)],
    [(0, true), (1, false), (2, false), (3, true), (4, false), (5, false), (6, true)],
    [(0, false), (1, false), (2, false), (3, true), (4, false), (5, false), (6, true)],
    [(0, false), (1, true), (2, true), (3, false), (4, false), (5, false), (6, true)],
    [(0, true), (1, false), (2, true), (3, false), (4, false), (5, false), (6, true)],
    [(0, false), (1, false), (2, true), (3, false), (4, false), (5, false), (6, true)],
    [(0, true), (1, true), (2, false), (3, false), (4, false), (5, false), (6, true)],
    [(0, true), (1, false), (2, false), (3, false), (4, false), (5, false), (6, true)],
    [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, true)],
    [(0, true), (1, true), (2, true), (3, true), (4, true), (5, true), (6, false)],
    [(0, false), (1, true), (2, true), (3, true), (4, true), (5, true), (6, false)],
    [(0, false), (1, false), (2, true), (3, true), (4, true), (5, true), (6, false)],
    [(0, true), (1, true), (2, false), (3, true), (4, true), (5, true), (6, false)],
    [(0, false), (1, true), (2, false), (3, true), (4, true), (5, true), (6, false)],
    [(0, true), (1, false), (2, false), (3, true), (4, true), (5, true), (6, false)],
    [(0, true), (1, true), (2, true), (3, false), (4, true), (5, true), (6, false)],
    [(0, false), (1, true), (2, true), (3, false), (4, true), (5, true), (6, false)],
    [(0, true), (1, false), (2, true), (3, false), (4, true), (5, true), (6, false)],
    [(0, false), (1, false), (2, true), (3, false), (4, true), (5, true), (6, false)],
    [(0, false), (1, true), (2, false), (3, false), (4, true), (5, true), (6, false)],
    [(0, true), (1, false), (2, false), (3, false), (4, true), (5, true), (6, false)],
    [(0, false), (1, false), (2, false), (3, false), (4, true), (5, true), (6, false)],
    [(0, true), (1, true), (2, true), (3, true), (4, false), (5, true), (6, false)],
    [(0, true), (1, false), (2, true), (3, true), (4, false), (5, true), (6, false)],
    [(0, false), (1, false), (2, true), (3, true), (4, false), (5, true), (6, false)],
    [(0, true), (1, true), (2, false), (3, true), (4, false), (5, true), (6, false)],
    [(0, false), (1, true), (2, false), (3, true), (4, false), (5, true), (6, false)],
    [(0, false), (1, false), (2, false), (3, true), (4, false), (5, true), (6, false)],
    [(0, true), (1, true), (2, true), (3, false), (4, false), (5, true), (6, false)],
    [(0, false), (1, true), (2, true), (3, false), (4, false), (5, true), (6, false)],
    [(0, true), (1, false), (2, true), (3, false), (4, false), (5, true), (6, false)],
    [(0, true), (1, true), (2, false), (3, false), (4, false), (5, true), (6, false)],
    [(0, false), (1, true), (2, false), (3, false), (4, false), (5, true), (6, false)],
    [(0, true), (1, false), (2, false), (3, false), (4, false), (5, true), (6, false)],
    [(0, false), (1, false), (2, false), (3, false), (4, false), (5, true), (6, false)],
    [(0, false), (1, true), (2, true), (3, true), (4, true), (5, false), (6, false)],
    [(0, true), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false)],
    [(0, false), (1, false), (2, true), (3, true), (4, true), (5, false), (6, false)],
    [(0, true), (1, true), (2, false), (3, true), (4, true), (5, false), (6, false)],
    [(0, true), (1, false), (2, false), (3, true), (4, true), (5, false), (6, false)],
    [(0, false), (1, false), (2, false), (3, true), (4, true), (5, false), (6, false)],
    [(0, true), (1, true), (2, true), (3, false), (4, true), (5, false), (6, false)],
    [(0, false), (1, true), (2, true), (3, false), (4, true), (5, false), (6, false)],
    [(0, false), (1, false), (2, true), (3, false), (4, true), (5, false), (6, false)],
    [(0, true), (1, true), (2, false), (3, false), (4, true), (5, false), (6, false)],
    [(0, false), (1, true), (2, false), (3, false), (4, true), (5, false), (6, false)],
    [(0, true), (1, false), (2, false), (3, false), (4, true), (5, false), (6, false)],
    [(0, true), (1, true), (2, true), (3, true), (4, false), (5, false), (6, false)],
    [(0, false), (1, true), (2, true), (3, true), (4, false), (5, false), (6, false)],
    [(0, true), (1, false), (2, true), (3, true), (4, false), (5, false), (6, false)],
    [(0, false), (1, false), (2, true), (3, true), (4, false), (5, false), (6, false)],
    [(0, false), (1, true), (2, false), (3, true), (4, false), (5, false), (6, false)],
    [(0, true), (1, false), (2, false), (3, true), (4, false), (5, false), (6, false)],
    [(0, false), (1, false), (2, false), (3, true), (4, false), (5, false), (6, false)],
    [(0, true), (1, true), (2, true), (3, false), (4, false), (5, false), (6, false)],
    [(0, true), (1, false), (2, true), (3, false), (4, false), (5, false), (6, false)],
    [(0, false), (1, false), (2, true), (3, false), (4, false), (5, false), (6, false)],
    [(0, true), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false)],
    [(0, false), (1, true), (2, false), (3, false), (4, false), (5, false), (6, false)],
    [(0, false), (1, false), (2, false), (3, false), (4, false), (5, false), (6, false)]
  ]⟩

def areaWord (a : Fin 7 → Bool) : ℕ := CounterGatesReview.bit (a 0) + 2 * CounterGatesReview.bit (a 1) + 4 * CounterGatesReview.bit (a 2) + 8 * CounterGatesReview.bit (a 3) + 16 * CounterGatesReview.bit (a 4) + 32 * CounterGatesReview.bit (a 5) + 64 * CounterGatesReview.bit (a 6)

private theorem area_table : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    areaTerminal.eval ![b0, b1, b2, b3, b4, b5, b6] = true ↔ areaWord ![b0, b1, b2, b3, b4, b5, b6] % 5 = 1 := by
  decide +kernel

theorem area_terminal_iff (a : Fin 7 → Bool) :
    areaTerminal.eval a = true ↔ areaWord a % 5 = 1 := by
  have same : (![a 0, a 1, a 2, a 3, a 4, a 5, a 6] : Fin 7 → Bool) = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [same] using area_table (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)

theorem area_substitution_iff {α : Type u} (f : Fin 7 → Signed α) (a : α → Bool) :
    (substituteCNF f areaTerminal).eval a = true ↔
      areaWord (fun i => literalValue a (f i)) % 5 = 1 := by
  rw [substituteCNF_eval]
  exact area_terminal_iff _

def axisTerminal : CNF (Fin 6) :=
  ⟨#[
    [(0, true)],
    [(1, false)],
    [(2, false)],
    [(3, true)],
    [(4, true)],
    [(5, false)]
  ]⟩

def axisWord (a : Fin 6 → Bool) : ℕ := CounterGatesReview.bit (a 0) + 2 * CounterGatesReview.bit (a 1) + 4 * CounterGatesReview.bit (a 2) + 8 * CounterGatesReview.bit (a 3) + 16 * CounterGatesReview.bit (a 4) + 32 * CounterGatesReview.bit (a 5)

private theorem axis_table : ∀ b0 b1 b2 b3 b4 b5 : Bool,
    axisTerminal.eval ![b0, b1, b2, b3, b4, b5] = true ↔ axisWord ![b0, b1, b2, b3, b4, b5] = 25 := by
  decide +kernel

theorem axis_terminal_iff (a : Fin 6 → Bool) :
    axisTerminal.eval a = true ↔ axisWord a = 25 := by
  have same : (![a 0, a 1, a 2, a 3, a 4, a 5] : Fin 6 → Bool) = a := by
    funext i
    fin_cases i <;> rfl
  simpa only [same] using axis_table (a 0) (a 1) (a 2) (a 3) (a 4) (a 5)

theorem axis_substitution_iff {α : Type u} (f : Fin 6 → Signed α) (a : α → Bool) :
    (substituteCNF f axisTerminal).eval a = true ↔
      axisWord (fun i => literalValue a (f i)) = 25 := by
  rw [substituteCNF_eval]
  exact axis_terminal_iff _

#print axioms area_terminal_iff
#print axioms area_substitution_iff
#print axioms axis_terminal_iff
#print axioms axis_substitution_iff

end Packing35.CounterTerminalsReview
