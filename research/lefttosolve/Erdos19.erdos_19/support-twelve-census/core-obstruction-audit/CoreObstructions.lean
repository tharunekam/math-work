module
public import Init

@[expose] public section

/-! A complete search for edge colorings of a list of nonnegative integer masks.
Bits in each previously occupied color record the vertices already using it. -/
namespace E19Obstruction

def addLine {k : Nat} (used : Fin k → Nat) (c : Fin k) (line : Nat) : Fin k → Nat :=
  fun i => if i = c then used i ||| line else used i

def search {k : Nat} : List Nat → (Fin k → Nat) → Bool
  | [], _ => true
  | m :: rows, used => (List.finRange k).any fun c =>
    (m &&& used c == 0) && search rows (addLine used c m)

/-- Failure of the Boolean search excludes every coloring of the line masks. -/
theorem complete {k : Nat} (paint : Nat → Fin k) (rows : List Nat) (used : Fin k → Nat)
    (free : ∀ m ∈ rows, m &&& used (paint m) = 0)
    (proper : rows.Pairwise fun a b => paint a = paint b → a &&& b = 0) :
    search rows used = true := by
  induction rows generalizing used with
  | nil => rfl
  | cons a rows ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp proper
    apply List.any_eq_true.mpr
    refine ⟨paint a, by simp, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
    · exact beq_iff_eq.mpr (free a (by simp))
    · apply ih _ _ tail
      intro b hb
      have old := free b (List.mem_cons_of_mem _ hb)
      by_cases h : paint b = paint a
      · have disjoint := head b hb h.symm
        simp only [addLine, if_pos h, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
        exact ⟨old, (Nat.and_comm b a).trans disjoint⟩
      · simpa only [addLine, if_neg h] using old

theorem impossible (rows : List Nat) (k : Nat)
    (rejected : search rows (fun _ : Fin k => 0) = false) :
    ¬ ∃ paint : Nat → Fin k,
      rows.Pairwise fun a b => paint a = paint b → a &&& b = 0 := by
  rintro ⟨paint, good⟩
  have yes := complete paint rows (fun _ => 0) (fun _ _ => Nat.and_zero _) good
  simp [rejected] at yes

#print axioms complete
#print axioms impossible

end E19Obstruction
