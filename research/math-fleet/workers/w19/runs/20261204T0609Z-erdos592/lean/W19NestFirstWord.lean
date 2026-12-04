import W19NestFirstLayouts
import W19NestFirstTrace

/-!
The single S(0) word with physical gap values taken directly from the three
indexed owner layouts. No independent choices of gaps or masks are made
when projecting it back onto the three vertices.
-/

namespace W19NestFirstWord

open W19ClockTraps W19EventModel W19NestFirstClocks W19NestFirstGeometry
  W19NestFirstTrace W19NestFirstLayouts

variable {m n : ℕ}

private theorem before_only (o : Owner) (z : Bool) (g : Fin (m+n) → ℕ) (i : Fin m)
    (hz : ¬ (z=true ∧ i.val=0)) :
    ev o false true (before (localEvent o z m n g) i).gap =
      before (localEvent o z m n g) i := by
  have hn : ¬ m ≤ i.val := Nat.not_le_of_lt i.isLt
  have hi : i.val ≤ m := i.isLt.le
  simp [before, localEvent, ev, hn, hi, hz]

private theorem initial_both (o : Owner) (g : Fin ((m+1)+n) → ℕ) :
    ev o true true 0 = before (localEvent o true (m+1) n g) 0 := by
  rfl

private theorem middle_both (o : Owner) (z : Bool) (g : Fin (m+n) → ℕ) :
    ev o true true (middle (localEvent o z m n g)).gap =
      middle (localEvent o z m n g) := by
  simp [middle, localEvent, ev]

private theorem after_only (o : Owner) (z : Bool) (g : Fin (m+n) → ℕ) (i : Fin n) :
    ev o true false (after (localEvent o z m n g) i).gap =
      after (localEvent o z m n g) i := by
  have h : m ≤ m+(i.val+1) := by omega
  have h' : ¬ m+(i.val+1) ≤ m := by omega
  simp [after, localEvent, ev, h, h']

def A (P : Profiles) :=
  localEvent .a true (P.ac.n+1) P.ab.n (joinGaps P.ac.first (fun a => P.ab.first a.succ))
def B (P : Profiles) :=
  localEvent .b false (P.bc.n+1) P.ab.n (joinGaps P.bc.first P.ab.second)
def C (P : Profiles) :=
  localEvent .c false P.bc.n P.ac.n (joinGaps P.bc.second P.ac.second)

def bcRows (P : Profiles) := List.ofFn fun i : Fin P.bc.n =>
  ((before (B P) i.castSucc).gap, (before (C P) i).gap)

def acRows (P : Profiles) := List.ofFn fun i : Fin P.ac.n =>
  ((before (A P) i.succ).gap, (after (C P) i).gap)

def abRows (P : Profiles) := List.ofFn fun i : Fin P.ab.n =>
  ((after (B P) i).gap, (after (A P) i).gap)

def nestWord (P : Profiles) : List Event :=
  word (bcRows P) (acRows P) (abRows P) (before (B P) (Fin.last P.bc.n)).gap
    (middle (C P)).gap (middle (B P)).gap (middle (A P)).gap

theorem nestWord_clocks (P : Profiles) : CompleteClocks (terminalClocks P) (nestWord P) := by
  unfold nestWord
  simpa only [bcRows, acRows, abRows, List.length_ofFn, ends, terminalClocks] using
    word_complete (bcRows P) (acRows P) (abRows P) (before (B P) (Fin.last P.bc.n)).gap
      (middle (C P)).gap (middle (B P)).gap (middle (A P)).gap

theorem trace_A (P : Profiles) : ownerTrace .a (nestWord P) = List.ofFn (A P) := by
  unfold nestWord
  rw [(word_traces _ _ _ _ _ _ _).1, ofFn_initial (A P)]
  have hi (i : Fin P.ac.n) :
      ev .a false true (before (A P) i.succ).gap = before (A P) i.succ :=
    before_only _ _ _ _ (by simp)
  simp only [acRows, abRows, List.map_ofFn, Function.comp_def, hi]
  rw [show ev .a true true 0 = before (A P) 0 from initial_both _ _]
  simp only [A, middle_both, after_only]

theorem trace_B (P : Profiles) : ownerTrace .b (nestWord P) = List.ofFn (B P) := by
  unfold nestWord
  rw [(word_traces _ _ _ _ _ _ _).2.1, ofFn_penultimate (B P)]
  have hi (i : Fin (P.bc.n+1)) :
      ev .b false true (before (B P) i).gap = before (B P) i :=
    before_only _ _ _ _ (by simp)
  simp only [bcRows, abRows, List.map_ofFn, Function.comp_def, hi]
  simp only [B, middle_both, after_only]

theorem trace_C (P : Profiles) : ownerTrace .c (nestWord P) = List.ofFn (C P) := by
  unfold nestWord
  rw [(word_traces _ _ _ _ _ _ _).2.2, ofFn_seam (C P)]
  have hi (i : Fin P.bc.n) :
      ev .c false true (before (C P) i).gap = before (C P) i :=
    before_only _ _ _ _ (by simp)
  simp only [bcRows, acRows, List.map_ofFn, Function.comp_def, hi]
  simp only [C, middle_both, after_only]

end W19NestFirstWord
