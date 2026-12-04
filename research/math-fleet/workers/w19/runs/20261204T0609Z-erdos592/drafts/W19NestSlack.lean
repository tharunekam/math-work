import W19NestFirst
import W19NestSlackGeometry
import W19NestSlackClocks

/-!
A strict-slack first-host constructor. Common endpoint cuts are unnecessary:
the final inner A leaf and the outer A leaf closing its host are distinct.
Only the inequality max(X_AC) ≤ X_AB[0] is required.
-/

namespace W19NestSlack

open W19ClockTraps W19EventModel W19GapTree W19NestFirstClocks W19NestFirstGeometry
  W19NestFirstTrace W19NestFirstLayouts W19NestFirstWord W19NestSlackClocks
  W19NestSlackGeometry

variable {m n : ℕ}

private theorem interior (g : Fin ((m+1)+(n+1)) → ℕ) (i : Fin m) :
    let L := slackEvent .a (m+1) n g
    ev .a false true (before L i.succ).gap = before L i.succ := by
  have h : i.val+1 ≤ m+1 := by have := i.isLt; omega
  have h' : ¬ m+1 < i.val+1 := Nat.not_lt.mpr h
  simp [before, slackEvent, ev, h, h']

private theorem initial (g : Fin ((m+1)+(n+1)) → ℕ) :
    ev .a true true 0 = before (slackEvent .a (m+1) n g) 0 := rfl

private theorem seam_only (g : Fin ((m+1)+(n+1)) → ℕ) :
    let L := slackEvent .a (m+1) n g
    ev .a false true (middle L).gap = middle L := by
  simp [middle, slackEvent, ev]

private theorem later (g : Fin ((m+1)+(n+1)) → ℕ) (i : Fin (n+1)) :
    let L := slackEvent .a (m+1) n g
    ev .a true false (after L i).gap = after L i := by
  have h : m+1 < (m+1)+(i.val+1) := by omega
  have h' : ¬ (m+1)+(i.val+1) ≤ m+1 := by omega
  simp [after, slackEvent, ev, h, h']

def SA (P : Profiles) :=
  slackEvent .a (P.ac.n+1) P.ab.n (joinGaps P.ac.first P.ab.first)

def acSlack (P : Profiles) := List.ofFn fun i : Fin P.ac.n =>
  ((before (SA P) i.succ).gap, (after (C P) i).gap)

def abSlack (P : Profiles) := List.ofFn fun i : Fin P.ab.n =>
  ((after (B P) i).gap, (after (SA P) i.succ).gap)

def witness (P : Profiles) : List Event :=
  slackWord (bcRows P) (acSlack P) (abSlack P) (before (B P) (Fin.last P.bc.n)).gap
    (middle (C P)).gap (middle (B P)).gap (middle (SA P)).gap
    (after (SA P) (0 : Fin (P.ab.n+1))).gap

theorem clocks (P : Profiles) : CompleteClocks (terminalClocks P) (witness P) := by
  unfold witness
  simpa only [bcRows, acSlack, abSlack, List.length_ofFn, ends, terminalClocks] using
    slack_complete (bcRows P) (acSlack P) (abSlack P) (before (B P) (Fin.last P.bc.n)).gap
      (middle (C P)).gap (middle (B P)).gap (middle (SA P)).gap
      (after (SA P) (0 : Fin (P.ab.n+1))).gap

theorem traceA (P : Profiles) : ownerTrace .a (witness P) = List.ofFn (SA P) := by
  unfold witness
  rw [(slack_traces _ _ _ _ _ _ _ _).1, ofFn_initial (SA P),
    List.ofFn_succ (f := after (SA P))]
  have hi (i : Fin P.ac.n) :
    ev .a false true (before (SA P) i.succ).gap = before (SA P) i.succ := interior _ i
  have hm : ev .a false true (middle (SA P)).gap = middle (SA P) := seam_only _
  have he (i : Fin (P.ab.n+1)) :
    ev .a true false (after (SA P) i).gap = after (SA P) i := later _ i
  rw [show ev .a true true 0 = before (SA P) 0 from initial _]
  simp only [acSlack, abSlack, List.map_ofFn, Function.comp_def, hi, hm, he,
    List.append_assoc, List.cons_append, List.nil_append]

theorem traceB (P : Profiles) : ownerTrace .b (witness P) = List.ofFn (B P) := by
  have h := trace_B P
  rw [nestWord, (word_traces _ _ _ _ _ _ _).2.1] at h
  rw [witness, (slack_traces _ _ _ _ _ _ _ _).2.1]
  simpa only [abRows, abSlack, List.map_ofFn, Function.comp_def] using h

theorem traceC (P : Profiles) : ownerTrace .c (witness P) = List.ofFn (C P) := by
  have h := trace_C P
  rw [nestWord, (word_traces _ _ _ _ _ _ _).2.2] at h
  rw [witness, (slack_traces _ _ _ _ _ _ _ _).2.2]
  simpa only [acRows, acSlack, List.map_ofFn, Function.comp_def] using h

def certificate (K : ℕ) (P : Profiles)
    (hab : W19NestFirst.Bounded K P.ab) (hac : W19NestFirst.Bounded K P.ac)
    (hbc : W19NestFirst.Bounded K P.bc) (hhost : wholeMax P.ac.first ≤ P.ab.first 0) :
    Certificate K P (witness P) where
  clocks := clocks P
  ownerA := slackOwner .a _ P.ac.first P.ab.first (traceA P) hac.1 hab.1 hhost
  ownerB := splitOwner .b _ P.bc.first P.ab.second (traceB P) hbc.1 hab.2
  ownerC := splitOwner .c _ P.bc.second P.ac.second (traceC P) hbc.2 hac.2

theorem sound (K : ℕ) (P : Profiles)
    (hab : W19NestFirst.Bounded K P.ab) (hac : W19NestFirst.Bounded K P.ac)
    (hbc : W19NestFirst.Bounded K P.bc) (hhost : wholeMax P.ac.first ≤ P.ab.first 0) :
    let cert := certificate K P hab hac hbc hhost
    Runs (terminalClocks P) zeroClocks (terminalClocks P) ∧
      OwnerGeometry cert.ownerA ∧ OwnerGeometry cert.ownerB ∧ OwnerGeometry cert.ownerC :=
  (certificate K P hab hac hbc hhost).sound

end W19NestSlack
