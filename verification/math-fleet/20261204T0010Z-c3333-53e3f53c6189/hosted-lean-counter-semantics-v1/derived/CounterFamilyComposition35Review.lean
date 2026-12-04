import SignedGateAssembly35Review

/-! Composition of fresh extensions for circuits with a shared old boundary.
    Each block supplies only its own witness, input support and output support.
    No satisfaction of the combined formula is assumed. -/
namespace Packing35.CounterFamilyCompositionReview

abbrev Assignment := ℕ → Bool
def Agrees (limit : ℕ) (new old : Assignment) : Prop :=
  ∀ idx, idx ≤ limit → new idx = old idx

def Supported (limit : ℕ) (p : Assignment → Prop) : Prop :=
  ∀ old new, Agrees limit new old → p old → p new

structure Block (boundary : ℕ) where
  before : ℕ
  after : ℕ
  required : Assignment → Prop
  satisfied : Assignment → Prop
  extend : Assignment → Assignment
  input_support : Supported boundary required
  formula_support : Supported after satisfied
  correct : ∀ old, required old → Agrees before (extend old) old ∧ satisfied (extend old)

def OrderedFrom {b : ℕ} (n : ℕ) : List (Block b) → Prop
  | [] => True
  | x :: xs => n ≤ x.before ∧ x.before ≤ x.after ∧ OrderedFrom x.after xs

def extendFamily {b : ℕ} : List (Block b) → Assignment → Assignment
  | [], a => a
  | x :: xs, a => extendFamily xs (x.extend a)

/-- The final computed assignment preserves the starting prefix and all
    component constraints, even when different blocks use the same old inputs. -/
theorem extendFamily_correct {boundary : ℕ} (blocks : List (Block boundary)) :
    ∀ start a, boundary ≤ start → OrderedFrom start blocks →
      (∀ x ∈ blocks, x.required a) →
      Agrees start (extendFamily blocks a) a ∧
      ∀ x ∈ blocks, x.satisfied (extendFamily blocks a) := by
  induction blocks with
  | nil =>
    intro start a hroot chain pre
    exact ⟨fun _ _ => rfl, by simp⟩
  | cons x xs ih =>
    intro start a hroot chain pre
    obtain ⟨floor, step, tail⟩ := chain
    obtain ⟨kept, sat⟩ := x.correct a (pre x (by simp))
    have oldInputs : Agrees boundary (x.extend a) a :=
      fun i hi => kept i (hi.trans (hroot.trans floor))
    have tailPre : ∀ y ∈ xs, y.required (x.extend a) := by
      intro y hy
      exact y.input_support a (x.extend a) oldInputs (pre y (List.mem_cons_of_mem _ hy))
    have endFacts := ih x.after (x.extend a) ((hroot.trans floor).trans step) tail tailPre
    constructor
    · intro i hi
      exact (endFacts.1 i ((hi.trans floor).trans step)).trans (kept i (hi.trans floor))
    · intro y hy
      rcases List.mem_cons.mp hy with same | later
      · subst y
        exact x.formula_support (x.extend a) (extendFamily xs (x.extend a)) endFacts.1 sat
      · exact endFacts.2 y later

#print axioms extendFamily_correct
end Packing35.CounterFamilyCompositionReview
