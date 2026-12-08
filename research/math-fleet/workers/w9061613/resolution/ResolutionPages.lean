import Resolution

namespace PentominoResolution

open Erdos142Interval90.Resolution

def weakens (a b : Clause) : Bool :=
  (a.1 &&& b.1 == a.1) && (a.2 &&& b.2 == a.2)

theorem weaken_sat {a b : Clause} {v : Valuation}
    (h : weakens a b = true) (ha : Sat v a) : Sat v b := by
  have both : a.1 &&& b.1 = a.1 ∧ a.2 &&& b.2 = a.2 := by simpa [weakens] using h
  rcases ha with ⟨i, hi, hv⟩ | ⟨i, hi, hv⟩
  · refine Or.inl ⟨i, ?_, hv⟩
    have bits := congrArg (fun m : Nat => m.testBit i) both.1
    simpa [hi] using bits
  · refine Or.inr ⟨i, ?_, hv⟩
    have bits := congrArg (fun m : Nat => m.testBit i) both.2
    simpa [hi] using bits

def prior (i : Nat) (table : Nat → Clause) (j : Nat) : Clause :=
  if j < i then table j else taut

def checked (table : Nat → Clause) (parents : Nat → List Nat) (i : Nat) : Bool :=
  weakens (derive (prior i table) (parents i)) (table i)

theorem extend {v : Valuation} {table : Nat → Clause} {parents : Nat → List Nat}
    {first stop : Nat} (before : ∀ i < first, Sat v (table i))
    (ok : ∀ i, first ≤ i → i < stop → checked table parents i = true) :
    ∀ i < stop, Sat v (table i) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro bound
    by_cases old : i < first
    · exact before i old
    · apply weaken_sat (ok i (by omega) bound)
      apply derive_sat
      intro j
      by_cases smaller : j < i
      · simpa [prior, smaller] using ih j smaller (by omega)
      · simpa [prior, smaller] using taut_sat v

theorem page {v : Valuation} {table : Nat → Clause} {parents : Nat → List Nat}
    {offset length : Nat} (before : ∀ i < offset, Sat v (table i))
    (ok : (List.range length).all (fun j => checked table parents (offset+j)) = true) :
    ∀ i < offset + length, Sat v (table i) := by
  apply extend before
  intro i hi he
  have valid : i-offset ∈ List.range length := List.mem_range.mpr (by omega)
  have result := List.all_eq_true.mp ok (i-offset) valid
  simpa [Nat.add_sub_cancel' hi] using result

end PentominoResolution

#print axioms PentominoResolution.page
