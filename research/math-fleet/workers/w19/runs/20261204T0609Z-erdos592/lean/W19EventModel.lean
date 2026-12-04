import W19ClockTraps
import W19GapTree
import Mathlib.Data.Finset.Sort

/-!
Explicit finite event certificates for the synchronous inside model.

An event carries the original owner/mask move and the physical gap since
that owner's preceding retained event. Clock validity is checked on the
actual event list. For each owner, two order embeddings enumerate exactly
the events marked by its two mask bits; adjacent marked gaps are measured
by the canonical finite interval maximum.

This model contains no Architect strategy, adaptive header, or assertion
that a finite certificate can be realized by an online game play.
-/

namespace W19EventModel

open W19ClockTraps W19GapTree

structure Event where
  move : Move
  gap : ℕ

def zeroClocks : Clocks := ⟨0, 0, 0⟩

def runClocks : Clocks → List Event → Clocks
  | s, [] => s
  | s, event :: rest => runClocks (advance s event.move) rest

def ClockLegal (e : Clocks) : Clocks → List Event → Prop
  | _, [] => True
  | s, event :: rest => Legal e s event.move ∧ ClockLegal e (advance s event.move) rest

theorem runClocks_append (s : Clocks) (u v : List Event) :
    runClocks s (u ++ v) = runClocks (runClocks s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons event rest ih => exact ih (advance s event.move)

theorem clockLegal_append (e s : Clocks) (u v : List Event) :
    ClockLegal e s (u ++ v) ↔
      ClockLegal e s u ∧ ClockLegal e (runClocks s u) v := by
  induction u generalizing s with
  | nil => simp [ClockLegal, runClocks]
  | cons event rest ih =>
    simp only [List.cons_append, ClockLegal, runClocks, ih, and_assoc]

/-- Every legal event list induces an actual path in the independently
defined completion-sensitive clock relation. -/
theorem runs_of_clockLegal {e s : Clocks} {word : List Event}
    (h : ClockLegal e s word) : Runs e s (runClocks s word) := by
  induction word generalizing s with
  | nil => exact Runs.refl s
  | cons event rest ih =>
    exact Runs.cons ⟨event.move, h.1, rfl⟩ (ih h.2)

def CompleteClocks (e : Clocks) (word : List Event) : Prop :=
  ClockLegal e zeroClocks word ∧ runClocks zeroClocks word = e

theorem CompleteClocks.runs {e : Clocks} {word : List Event}
    (h : CompleteClocks e word) : Runs e zeroClocks e := by
  simpa only [h.2] using runs_of_clockLegal h.1

/-- Successful explicit certificates inherit the true finish-order invariant
at every prefix, including prefixes of arbitrary length. -/
theorem CompleteClocks.prefix_ab_end_implies_ac_end
    {e : Clocks} {u v : List Event} (h : CompleteClocks e (u ++ v))
    (hodd : e.ac % 2 = 1) (hab : e.ab ≤ (runClocks zeroClocks u).ab) :
    (runClocks zeroClocks u).ac = e.ac := by
  have htail := (clockLegal_append e zeroClocks u v).mp h.1 |>.2
  have hr : Runs e (runClocks zeroClocks u) e := by
    have hend : runClocks (runClocks zeroClocks u) v = e := by
      rw [← runClocks_append]
      exact h.2
    simpa only [hend] using runs_of_clockLegal htail
  exact coaccessible_ab_end_implies_ac_end hodd hr ⟨rfl, rfl, rfl⟩ hab

def ownerTrace (owner : Owner) (word : List Event) : List Event :=
  word.filter fun event => event.move.owner == owner

/-- `false` selects the first incident pair and `true` the second. -/
def selected (side : Bool) (event : Event) : Bool :=
  if side then event.move.second else event.move.first

def traceAt (first : Event) (rest : List Event) (i : Fin (rest.length + 1)) : Event :=
  (first :: rest).get i

/-- Gap a lies between owner leaves a and a+1. The first event's zero gap
is deliberately excluded from the physical gap vector. -/
def traceGaps (rest : List Event) (a : Fin rest.length) : ℕ :=
  (rest.get a).gap

/-- Enumerate all and only the mask-selected owner events in increasing order. -/
structure MarkedSubsequence (first : Event) (rest : List Event) (side : Bool) (k : ℕ) where
  index : Fin (k + 1) ↪o Fin (rest.length + 1)
  range_iff : ∀ j, (∃ i, index i = j) ↔ selected side (traceAt first rest j) = true

/-- Exactly the owner-local leaf positions selected by a given mask bit. -/
def markedLeaves (first : Event) (rest : List Event) (side : Bool) :
    Finset (Fin (rest.length + 1)) :=
  Finset.univ.filter fun j => selected side (traceAt first rest j)

@[simp] theorem mem_markedLeaves (first : Event) (rest : List Event) (side : Bool)
    (j : Fin (rest.length + 1)) :
    j ∈ markedLeaves first rest side ↔ selected side (traceAt first rest j) = true := by
  simp [markedLeaves]

/-- The actual mask count determines its canonical increasing enumeration. -/
def MarkedSubsequence.ofCount (first : Event) (rest : List Event) (side : Bool)
    {k : ℕ} (h : (markedLeaves first rest side).card = k + 1) :
    MarkedSubsequence first rest side k where
  index := (markedLeaves first rest side).orderEmbOfFin h
  range_iff j := by
    change j ∈ Set.range ((markedLeaves first rest side).orderEmbOfFin h) ↔ _
    rw [Finset.range_orderEmbOfFin]
    exact mem_markedLeaves first rest side j

/-- A proposed increasing enumeration cannot alter the mark indices: it
agrees with Mathlib's unique sorted enumeration of the actual mask set. -/
theorem MarkedSubsequence.index_eq_ofCount
    {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    (marks : MarkedSubsequence first rest side k)
    (h : (markedLeaves first rest side).card = k + 1) :
    marks.index = (MarkedSubsequence.ofCount first rest side h).index := by
  apply Finset.orderEmbOfFin_unique' h
  intro i
  exact (mem_markedLeaves _ _ _ _).mpr ((marks.range_iff _).mp ⟨i, rfl⟩)

def RealizesProfile {first : Event} {rest : List Event} {side : Bool} {k : ℕ}
    (marks : MarkedSubsequence first rest side k) (height : Fin k → ℕ) : Prop :=
  ∀ a, intervalMax (traceGaps rest) (marks.index a.castSucc) (marks.index a.succ) = height a

/-- The actual retained trace of one owner with both exact marked profiles. -/
structure OwnerCertificate (K : ℕ) (owner : Owner) (word : List Event)
    (k₀ k₁ : ℕ) (height₀ : Fin k₀ → ℕ) (height₁ : Fin k₁ → ℕ) where
  first : Event
  rest : List Event
  trace_eq : ownerTrace owner word = first :: rest
  first_gap : first.gap = 0
  gap_bounds : ∀ a, 1 ≤ traceGaps rest a ∧ traceGaps rest a ≤ K
  firstMarks : MarkedSubsequence first rest false k₀
  secondMarks : MarkedSubsequence first rest true k₁
  first_profile : RealizesProfile firstMarks height₀
  second_profile : RealizesProfile secondMarks height₁

/-- A pair has n+2 first-owner marks and n+1 second-owner marks. Hence its
two gap profiles have lengths n+1 and n, including the empty second profile. -/
structure PairProfile where
  n : ℕ
  first : Fin (n + 1) → ℕ
  second : Fin n → ℕ

structure Profiles where
  ab : PairProfile
  ac : PairProfile
  bc : PairProfile

def terminalClocks (profiles : Profiles) : Clocks :=
  ⟨2 * profiles.ab.n + 3, 2 * profiles.ac.n + 3, 2 * profiles.bc.n + 3⟩

/-- A certificate checks the common actual word, its clock chronology, and
all six marked profiles; it does not postulate independent pair realizations. -/
structure Certificate (K : ℕ) (profiles : Profiles) (word : List Event) where
  clocks : CompleteClocks (terminalClocks profiles) word
  ownerA : OwnerCertificate K .a word
    (profiles.ab.n + 1) (profiles.ac.n + 1) profiles.ab.first profiles.ac.first
  ownerB : OwnerCertificate K .b word
    profiles.ab.n (profiles.bc.n + 1) profiles.ab.second profiles.bc.first
  ownerC : OwnerCertificate K .c word
    profiles.ac.n profiles.bc.n profiles.ac.second profiles.bc.second

theorem Certificate.runs {K : ℕ} {profiles : Profiles} {word : List Event}
    (cert : Certificate K profiles word) :
    Runs (terminalClocks profiles) zeroClocks (terminalClocks profiles) :=
  cert.clocks.runs

theorem Certificate.prefix_ab_end_implies_ac_end
    {K : ℕ} {profiles : Profiles} {u v : List Event}
    (cert : Certificate K profiles (u ++ v))
    (hab : (terminalClocks profiles).ab ≤ (runClocks zeroClocks u).ab) :
    (runClocks zeroClocks u).ac = (terminalClocks profiles).ac := by
  apply cert.clocks.prefix_ab_end_implies_ac_end _ hab
  simp [terminalClocks, Nat.add_mod]

end W19EventModel
