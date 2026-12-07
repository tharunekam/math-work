import TruthSelections

namespace Erdos142Interval90.RankedTails
open Erdos142Interval90.TruthColumns

/-- The bits of a column describe the corresponding site in every ranked word. -/
structure Pool where
  length : Nat
  word : Nat → Nat
  col : Nat → Nat
  correct : ∀ i, i < length → ∀ j, (col j).testBit i = (word i).testBit j

def Occurs (p : Pool) (w : Nat) : Prop := ∃ i, i < p.length ∧ p.word i = w

def empty : Pool where
  length := 0
  word := fun _ => 0
  col := fun _ => 0
  correct := by intro i h; omega

def single (w : Nat) : Pool where
  length := 1
  word := fun _ => w
  col := fun j => if w.testBit j then 1 else 0
  correct := by
    intro i h j
    have zero : i = 0 := by omega
    subst i
    cases b : w.testBit j <;> simp [b]

def append (a b : Pool) : Pool where
  length := a.length+b.length
  word := fun i => if i < a.length then a.word i else b.word (i-a.length)
  col := fun j => TruthColumns.append (a.col j) (b.col j) a.length
  correct := by
    intro i within j
    rw [TruthColumns.append_get]
    by_cases first : i < a.length
    · simpa only [if_pos first] using a.correct i first j
    · simpa only [if_neg first] using b.correct (i-a.length) (by omega) j

theorem occurs_left {a : Pool} (b : Pool) {w : Nat} (h : Occurs a w) :
    Occurs (append a b) w := by
  obtain ⟨i,inside,same⟩ := h
  refine ⟨i,by change i<a.length+b.length; omega,?_⟩
  simpa only [append,if_pos inside] using same

theorem occurs_right (a : Pool) {b : Pool} {w : Nat} (h : Occurs b w) :
    Occurs (append a b) w := by
  obtain ⟨i,inside,same⟩ := h
  refine ⟨a.length+i,by change a.length+i<a.length+b.length; omega,?_⟩
  have above : ¬a.length+i<a.length := by omega
  have offset : a.length+i-a.length=i := by omega
  simpa only [append,if_neg above,offset] using same

def raise (n : Nat) (p : Pool) : Pool where
  length := p.length
  word := fun i => p.word i ||| 2^n
  col := fun j => if j = n then 2^p.length-1 else p.col j
  correct := by
    intro i inside j
    by_cases same : j=n
    · subst j
      simp [Nat.testBit_or,Nat.testBit_two_pow,Nat.testBit_two_pow_sub_one,inside]
    · have reverse : n ≠ j := Ne.symm same
      simp only [if_neg same,Nat.testBit_or,Nat.testBit_two_pow_of_ne reverse,Bool.or_false,p.correct i inside]

theorem occurs_raise {p : Pool} {w : Nat} (n : Nat) (h : Occurs p w) :
    Occurs (raise n p) (w ||| 2^n) := by
  obtain ⟨i,inside,same⟩ := h
  exact ⟨i,inside,by change p.word i ||| 2^n = w ||| 2^n; rw [same]⟩

end Erdos142Interval90.RankedTails
