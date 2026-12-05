module
public import CoverageRows
public section
namespace Erdos132.Coverage.SignatureRows

structure Layout (n k : Nat) where
  first : Fin 5 → Fin n
  other : Fin k → Fin n
  home : Fin n → Sum (Fin 5) (Fin k)

@[expose] def Layout.complete {n k} (s : Layout n k) : Prop :=
  ∀ i, Sum.elim s.first s.other (s.home i) = i

instance {n k} (s : Layout n k) : Decidable s.complete := by
  unfold Layout.complete
  infer_instance

@[expose] def assemble {n k} (s : Layout n k) (old free : Nat) : Fin n → Fin 4 :=
  fun i => match s.home i with
    | .inl j => digit old j.val
    | .inr j => digit free j.val

theorem reconstruct {n k} (s : Layout n k) (valid : s.complete) (f : Fin n → Fin 4) :
    assemble s (encodeRow 5 (f ∘ s.first)) (encodeRow k (f ∘ s.other)) = f := by
  funext i
  have hi := valid i
  cases eq : s.home i with
  | inl j =>
    have h : s.first j = i := by simpa [eq] using hi
    simpa [assemble, eq, Function.comp_def, h] using digit_encodeRow 5 (f ∘ s.first) j
  | inr j =>
    have h : s.other j = i := by simpa [eq] using hi
    simpa [assemble, eq, Function.comp_def, h] using digit_encodeRow k (f ∘ s.other) j

structure Test (n : Nat) where
  scope : Fin 5 → Fin n
  mask : Nat

@[expose] def passes {n} (f : Fin n → Fin 4) (t : Test n) : Bool :=
  t.mask.testBit (encodeRow 5 (f ∘ t.scope))

@[expose] def accepted {n} (tests : List (Test n)) (positive : List Nat) (f : Fin n → Fin 4) : Bool :=
  !(tests.all (passes f)) || decide (encodeRow n f ∈ positive)

@[expose] def check {n k} (s : Layout n k) (initial : List Nat)
    (tests : List (Test n)) (positive : List Nat) : Bool :=
  initial.all fun z => (List.range (4 ^ k)).all fun other =>
    accepted tests positive (assemble s z other)

/-- The finite replay covers each accepted first partial profile and every assignment to
the remaining coordinates. The selected slots and their complement are checked in Lean. -/
theorem complete {n k} (s : Layout n k) (layout : s.complete) (initial : List Nat)
    (tests : List (Test n)) (positive : List Nat) (audit : check s initial tests positive = true)
    (f : Fin n → Fin 4) (hfirst : encodeRow 5 (f ∘ s.first) ∈ initial)
    (hrest : tests.all (passes f) = true) : encodeRow n f ∈ positive := by
  have full := List.all_eq_true.mp audit (encodeRow 5 (f ∘ s.first)) hfirst
  have bound := encodeRow_lt k (f ∘ s.other)
  have row := List.all_eq_true.mp full (encodeRow k (f ∘ s.other)) (List.mem_range.mpr bound)
  rw [reconstruct s layout f] at row
  simpa [accepted, hrest] using row

end Erdos132.Coverage.SignatureRows
#print axioms Erdos132.Coverage.SignatureRows.complete
