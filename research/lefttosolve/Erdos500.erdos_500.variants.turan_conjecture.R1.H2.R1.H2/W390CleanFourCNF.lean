import W390CNF
import Mathlib.Tactic

/-! Legal four-set counts and prescribed pivot traces give Boolean clauses on eleven slots. -/

namespace W390CleanFour

open W390CNF

abbrev Slot := Fin 11
abbrev Bits := Slot → Slot → Slot → Bool

def column (c : Fin 4) : Slot := ⟨c.val+1, by have := c.isLt; omega⟩
def witness (r : Fin 6) : Slot := ⟨r.val+5, by have := r.isLt; omega⟩

/-- The pair traces 01, 02, 12, 03, 13, 23, encoded by their four membership bits. -/
def pairMask (r : Fin 6) (c : Fin 4) : Bool :=
  ((![3,5,6,9,10,12] : Fin 6 → ℕ) r).testBit c.val

def Legal (n : ℕ) : Prop := n ≠ 1 ∧ n ≠ 4

def AllLegal (b : Bits) : Prop := ∀ i j k l,
  Legal ((b i j k).toNat + (b i j l).toNat + (b i k l).toNat + (b j k l).toNat)

def HasPairs (b : Bits) : Prop :=
  ∀ c r, b 0 (column c) (witness r) = pairMask r c

def key (i j k : Slot) : ℕ := 121*i.val + 11*j.val + k.val

private def slot (n : ℕ) : Slot := ⟨n%11, Nat.mod_lt _ (by decide)⟩
private def decode (n : ℕ) : Slot × Slot × Slot := (slot (n/121), slot (n/11), slot n)

private theorem decode_key : ∀ i j k : Slot, decode (key i j k) = (i,j,k) := by
  decide +kernel

def assignment (b : Bits) (n : ℕ) : Bool :=
  let t := decode n
  b t.1 t.2.1 t.2.2

theorem assignment_key (b : Bits) (i j k : Slot) : assignment b (key i j k) = b i j k :=
  congrArg (fun t : Slot × Slot × Slot => b t.1 t.2.1 t.2.2) (decode_key i j k)

/-- Rule zero excludes four faces. Each remaining rule excludes its indicated singleton. -/
def polarity (r : Fin 5) (face : ℕ) : Bool := decide (r.val ≠ 0 ∧ r.val ≠ face)

def quartetClause (x y z w : ℕ) (r : Fin 5) : Clause :=
  [(x,polarity r 1), (y,polarity r 2), (z,polarity r 3), (w,polarity r 4)]

private theorem legal_bits : ∀ (a b c d : Bool) (r : Fin 5),
    Legal (a.toNat+b.toNat+c.toNat+d.toNat) →
      a = polarity r 1 ∨ b = polarity r 2 ∨ c = polarity r 3 ∨ d = polarity r 4 := by
  unfold Legal
  decide +kernel

private theorem quartet_satisfied (σ : ℕ → Bool) (x y z w : ℕ) (r : Fin 5)
    (h : Legal ((σ x).toNat+(σ y).toNat+(σ z).toNat+(σ w).toNat)) :
    ∃ l ∈ quartetClause x y z w r, σ l.1 = l.2 := by
  rcases legal_bits _ _ _ _ r h with hx | hy | hz | hw
  · exact ⟨(x,polarity r 1), by simp [quartetClause], hx⟩
  · exact ⟨(y,polarity r 2), by simp [quartetClause], hy⟩
  · exact ⟨(z,polarity r 3), by simp [quartetClause], hz⟩
  · exact ⟨(w,polarity r 4), by simp [quartetClause], hw⟩

inductive Origin where
  | trace (c : Fin 4) (r : Fin 6)
  | quartet (i j k l : Slot) (r : Fin 5)
  deriving DecidableEq

def clause : Origin → Clause
  | .trace c r => [(key 0 (column c) (witness r), pairMask r c)]
  | .quartet i j k l r => quartetClause (key i j k) (key i j l) (key i k l) (key j k l) r

private theorem origin_satisfied (b : Bits) (clean : AllLegal b) (pairs : HasPairs b)
    (o : Origin) : ∃ l ∈ clause o, assignment b l.1 = l.2 := by
  cases o with
  | trace c r =>
    exact ⟨(key 0 (column c) (witness r), pairMask r c), by simp [clause],
      (assignment_key b _ _ _).trans (pairs c r)⟩
  | quartet i j k l r =>
    apply quartet_satisfied
    simpa only [assignment_key] using clean i j k l

/-- Each clause carries its mathematical origin. Any selection of these clauses
must hold on the triple values of a legal system with all six prescribed traces. -/
theorem models (b : Bits) (clean : AllLegal b) (pairs : HasPairs b) (origins : Array Origin) :
    Models (origins.map clause) (assignment b) := by
  intro i C hC
  cases ho : origins[i]? with
  | none => simp [ho] at hC
  | some o =>
    have hc : clause o = C := by simpa [ho] using hC
    exact hc ▸ origin_satisfied b clean pairs o

end W390CleanFour
