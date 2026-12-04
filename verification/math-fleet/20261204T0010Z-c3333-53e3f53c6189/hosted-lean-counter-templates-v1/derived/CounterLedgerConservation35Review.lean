import SignedGateAssembly35Review

/-! Conservation for a weighted list of signed half/full adders. Repeating
    a wire represents its weight. The finite certificate is a permutation of
    signed occurrences, independent of the Boolean assignment. -/

namespace Packing35.CounterLedgerConservationReview

open SignedGateAssemblyReview

universe u
variable {α : Type u}

def value (assign : α → Bool) : List (Signed α) → ℕ
  | [] => 0
  | a :: xs => CounterGatesReview.bit (literalValue assign a) + value assign xs

private theorem value_append (a : α → Bool) (xs ys : List (Signed α)) :
    value a (xs ++ ys) = value a xs + value a ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih => simp [value, ih, Nat.add_assoc]

private theorem value_perm (a : α → Bool) {xs ys : List (Signed α)}
    (p : List.Perm xs ys) : value a xs = value a ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [value, ih]
  | swap _ _ _ => simp only [value]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def copies (xs : List (Signed α)) : ℕ → List (Signed α)
  | 0 => []
  | n + 1 => xs ++ copies xs n

private theorem value_copies (a : α → Bool) (xs : List (Signed α)) (n : ℕ) :
    value a (copies xs n) = n * value a xs := by
  induction n with
  | zero => simp [copies, value]
  | succ n ih => simp [copies, value_append, ih, Nat.succ_mul, Nat.add_comm]

def inputs : Gate α → List (Signed α)
  | .half a b _ _ => [a,b]
  | .full a b c _ _ => [a,b,c]

def outputs : Gate α → List (Signed α)
  | .half _ _ s c => [s,c,c]
  | .full _ _ _ s c => [s,c,c]

private theorem gate_value (a : α → Bool) (g : Gate α) (h : g.arithmetic a) :
    value a (inputs g) = value a (outputs g) := by
  cases g <;> simp only [Gate.arithmetic, inputs, outputs, value] at * <;> omega

def occurrences (side : Gate α → List (Signed α)) :
    List (ℕ × Gate α) → List (Signed α)
  | [] => []
  | (w,g) :: gs => copies (side g) w ++ occurrences side gs

theorem gates_conserve (a : α → Bool) (ledger : List (ℕ × Gate α))
    (valid : ∀ entry ∈ ledger, entry.2.arithmetic a) :
    value a (occurrences inputs ledger) = value a (occurrences outputs ledger) := by
  induction ledger with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨w,g⟩
    have hg := gate_value a g (valid (w,g) (by simp))
    have hr := ih (fun e he => valid e (List.mem_cons_of_mem _ he))
    simp only [occurrences, value_append, value_copies, hg, hr]

/-- Given an input/output incidence certificate, satisfaction of just the
    adder clauses forces equality of the two prescribed boundary totals.
    Repeated literals, both signs, and non-unit wire weights are permitted. -/
theorem incidence_conserves (a : α → Bool) (ledger : List (ℕ × Gate α))
    (boundary terminal : List (Signed α))
    (incidence : List.Perm (boundary ++ occurrences outputs ledger)
      (terminal ++ occurrences inputs ledger))
    (sat : (assemble (ledger.map Prod.snd)).eval a = true) :
    value a boundary = value a terminal := by
  have valid := assemble_arithmetic a (ledger.map Prod.snd) sat
  have balance := gates_conserve a ledger (by
    intro e he
    exact valid e.2 (List.mem_map.mpr ⟨e, he, rfl⟩))
  have eqn := value_perm a incidence
  rw [value_append, value_append, balance] at eqn
  omega

#print axioms gates_conserve
#print axioms incidence_conserves

end Packing35.CounterLedgerConservationReview
