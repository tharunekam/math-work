module
public import Mathlib.Data.Fin.Tuple.Basic
public section

namespace W863WordSubdivision

abbrev Word (j : ℕ) (V : Type*) := Fin (j + 1) → V

def drop {j : ℕ} {V : Type*} (v : Word (j + 1) V) (i : Fin (j + 2)) : Word j V :=
  v ∘ i.succAbove

def prepend {j : ℕ} {V : Type*} (a : V) (v : Word j V) : Word (j + 1) V :=
  Fin.cons a v

theorem drop_zero {j : ℕ} {V : Type*} (a : V) (v : Word j V) :
    drop (prepend a v) 0 = v := by
  funext i
  change Fin.cons (α := fun _ : Fin (j+2) => V) a v ((0 : Fin (j + 2)).succAbove i) = v i
  rw [Fin.succAbove_zero, Fin.cons_succ]

theorem drop_succ {j : ℕ} {V : Type*} (a : V) (v : Word (j + 1) V) (i : Fin (j + 2)) :
    drop (prepend a v) i.succ = prepend a (drop v i) :=
  Fin.cons_comp_succ_succAbove a v i

end W863WordSubdivision

#print axioms W863WordSubdivision.Word
#print axioms W863WordSubdivision.drop
#print axioms W863WordSubdivision.prepend
#print axioms W863WordSubdivision.drop_zero
#print axioms W863WordSubdivision.drop_succ
