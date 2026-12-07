import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace W868.SequenceCuts

variable {L : Type*} [LinearOrder L]

def column (o : Option (ℕ × Bool)) (i : ℕ) : Bool × Bool :=
  match o with
  | none => (true,false)
  | some (n,e) => (decide (i < n) || (decide (i = n) && e), decide (n ≤ i))

def pattern (a b : ℕ → L) (i j : ℕ) : Bool × Bool :=
  (decide (a i ≤ b j),decide (b j ≤ a i))

/-- A single point cuts a strictly increasing sequence at an integer, or
above every entry. Keep an equality bit at the first weak upper crossing. -/
theorem point_cut (a : ℕ → L) (inc : StrictMono a) (y : L) :
    ∃ o, ∀ i, column o i = (decide (a i ≤ y), decide (y ≤ a i)) := by
  classical
  by_cases h : ∃ i, y ≤ a i
  · let n := Nat.find h
    have ge : y ≤ a n := Nat.find_spec h
    refine ⟨some (n,decide (a n = y)),?_⟩
    intro i
    rcases lt_trichotomy i n with l | e | r
    · have small : ¬ y ≤ a i := Nat.find_min h l
      have ai := (lt_of_not_ge small).le
      simp [column,l,l.ne,not_le.mpr l,small,ai]
    · subst i
      have iff : a n ≤ y ↔ a n = y := ⟨fun le => le_antisymm le ge,fun eq => eq.le⟩
      simp [column,iff,ge]
    · have large := lt_of_le_of_lt ge (inc r)
      simp [column,not_lt.mpr r.le,r.ne',r.le,large.le,not_le.mpr large]
  · refine ⟨none,?_⟩
    intro i
    have small : ¬ y ≤ a i := fun le => h ⟨i,le⟩
    simp [column,small,(lt_of_not_ge small).le]

abbrev Table := Σ n : ℕ, Fin n → Option (ℕ × Bool)

def decode (t : Table) (i j : ℕ) : Bool × Bool :=
  column (if h : j < t.1 then t.2 ⟨j,h⟩ else none) i

/-- If one sequence rises above the whole other sequence, its full comparison
matrix is encoded by finitely many integer cuts, even in an arbitrary chain. -/
theorem separated_pattern (a b : ℕ → L) (ha : StrictMono a) (hb : StrictMono b)
    (sep : ∃ k, ∀ i, a i < b k) : ∃ t : Table, decode t = pattern a b := by
  classical
  obtain ⟨k,high⟩ := sep
  choose o ho using fun j : Fin k => point_cut a ha (b j)
  refine ⟨⟨k,o⟩,?_⟩
  funext i j
  by_cases h : j < k
  · simpa [decode,pattern,h] using ho ⟨j,h⟩ i
  · have far := (high i).trans_le (hb.monotone (Nat.le_of_not_gt h))
    simp [decode,pattern,h,column,far.le,not_le.mpr far]

theorem countably_many_separated_patterns :
    Set.Countable {p | ∃ a b : ℕ → L, StrictMono a ∧ StrictMono b ∧
      (∃ k, ∀ i, a i < b k) ∧ pattern a b = p} := by
  apply (Set.countable_range decode).mono
  rintro _ ⟨a,b,ha,hb,sep,rfl⟩
  exact separated_pattern a b ha hb sep

end W868.SequenceCuts

#print axioms W868.SequenceCuts.point_cut
#print axioms W868.SequenceCuts.separated_pattern
#print axioms W868.SequenceCuts.countably_many_separated_patterns
