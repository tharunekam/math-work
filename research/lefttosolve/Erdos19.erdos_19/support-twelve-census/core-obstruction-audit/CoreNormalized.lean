module
public import CoreObstructions

@[expose] public section
namespace E19Obstruction

/-- All occupied colors and the first empty color suffice at each branch. -/
def available {k : Nat} (used : Fin k → Nat) (c : Fin k) : Bool :=
  used c != 0 || (List.finRange k).find? (fun i => used i == 0) == some c

def normalized {k : Nat} : List Nat → (Fin k → Nat) → Bool
  | [], _ => true
  | m :: rows, used => (List.finRange k).any fun c =>
    available used c && (m &&& used c == 0) && normalized rows (addLine used c m)

private def swap {k : Nat} (a b c : Fin k) := if c = a then b else if c = b then a else c

private theorem swap_twice {k : Nat} (a b c : Fin k) : swap a b (swap a b c) = c := by
  by_cases h : c = a
  · subst c
    by_cases e : a = b <;> simp_all [swap]
  · by_cases h' : c = b <;> simp_all [swap]

private theorem choose_available {k : Nat} (paint : Nat → Fin k) (used : Fin k → Nat) (a : Nat) :
    ∃ newPaint : Nat → Fin k, available used (newPaint a) = true ∧
      (∀ m, used (newPaint m) = used (paint m)) ∧
      (∀ i j, newPaint i = newPaint j → paint i = paint j) := by
  by_cases empty : used (paint a) = 0
  · cases h : (List.finRange k).find? (fun i => used i == 0) with
    | none =>
      have contradiction := List.find?_eq_none.mp h (paint a) (List.mem_finRange _)
      simp [empty] at contradiction
    | some c =>
      have hc : used c = 0 := beq_iff_eq.mp (List.find?_some (p := fun i : Fin k => used i == 0) h)
      refine ⟨fun i => swap (paint a) c (paint i), ?_, ?_, ?_⟩
      · simp [swap,available,h]
      · intro m
        by_cases hm : paint m = paint a <;> by_cases hh : paint m = c <;> simp_all [swap]
      · intro i j eq
        have applied := congrArg (swap (paint a) c) eq
        simpa only [swap_twice] using applied
  · exact ⟨paint,by simp [available,empty], fun _ => rfl, fun _ _ h => h⟩

theorem normalized_complete {k : Nat} (paint : Nat → Fin k) (rows : List Nat) (used : Fin k → Nat)
    (free : ∀ m ∈ rows, m &&& used (paint m) = 0)
    (proper : rows.Pairwise fun a b => paint a = paint b → a &&& b = 0) :
    normalized rows used = true := by
  induction rows generalizing used paint with
  | nil => rfl
  | cons a rows ih =>
    obtain ⟨repaint,allowed,preserve,reflect⟩ := choose_available paint used a
    have newFree (m) (hm : m ∈ a :: rows) : m &&& used (repaint m) = 0 := by
      rw [preserve]; exact free m hm
    have newProper : (a :: rows).Pairwise fun u v => repaint u = repaint v → u &&& v = 0 :=
      proper.imp fun eq h => eq (reflect _ _ h)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp newProper
    apply List.any_eq_true.mpr
    refine ⟨repaint a,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · exact Bool.and_eq_true_iff.mpr ⟨allowed,beq_iff_eq.mpr (newFree a (by simp))⟩
    · apply ih repaint _ _ tail
      intro b hb
      have old := newFree b (List.mem_cons_of_mem _ hb)
      by_cases h : repaint b = repaint a
      · have disjoint := head b hb h.symm
        simp only [addLine, if_pos h, Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
        exact ⟨old,(Nat.and_comm b a).trans disjoint⟩
      · simpa only [addLine,if_neg h] using old

theorem normalized_impossible (rows : List Nat) (k : Nat)
    (rejected : normalized rows (fun _ : Fin k => 0) = false) :
    ¬ ∃ paint : Nat → Fin k,
      rows.Pairwise fun a b => paint a = paint b → a &&& b = 0 := by
  rintro ⟨paint,good⟩
  have yes := normalized_complete paint rows (fun _ => 0) (fun _ _ => Nat.and_zero _) good
  simp [rejected] at yes
#print axioms normalized_complete
#print axioms normalized_impossible
end E19Obstruction
