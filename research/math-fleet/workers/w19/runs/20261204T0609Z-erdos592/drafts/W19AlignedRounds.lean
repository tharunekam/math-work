import W19EventModel

/-!
An explicit family of legal, complete synchronous schedules with variable
heights. A, B and C make a round of shared cuts for each common prefix gap;
the last A/B events finish the first-owner streams. The intended aligned
profiles are X = Y ++ [last]. All data are carried by the actual event
word. No adaptive strategy or ordinal conclusion is part of this module.
-/

namespace W19AlignedRounds

open W19ClockTraps W19EventModel W19GapTree

def both (o : Owner) (g : ℕ) : Event := ⟨⟨o, true, true⟩, g⟩

def lastB (g : ℕ) : Event := ⟨⟨.b, false, true⟩, g⟩

def round (g : ℕ) : List Event := [both .a g, both .b g, both .c g]

def tail (g : ℕ) : List Event := [both .a g, lastB g]

def uniformClock (n : ℕ) : Clocks := ⟨n, n, n⟩

def word (y : List ℕ) (last : ℕ) : List Event :=
  (0 :: y).flatMap round ++ tail last

theorem run_round (n g : ℕ) :
    runClocks (uniformClock n) (round g) = uniformClock (n + 2) := by
  rfl

theorem legal_round (n g e : ℕ) (hne : 2*n + 2 < e) :
    ClockLegal (uniformClock e) (uniformClock (2*n)) (round g) := by
  have h₀ : 2*n < e := by omega
  have h₁ : 2*n + 1 < e := by omega
  have hp₀ : (2*n) % 2 = 0 := by omega
  have hp₁ : (2*n+1) % 2 = 1 := by omega
  simp [ClockLegal, round, both, uniformClock, Legal, Cuttable, Ready, activeAB,
    activeAC, activeBC, advance, bit, h₀, h₁, hp₀, hp₁]

theorem legal_rounds (gs : List ℕ) (start e : ℕ) (h : 2*(start+gs.length) < e) :
    ClockLegal (uniformClock e) (uniformClock (2*start)) (gs.flatMap round) ∧
    runClocks (uniformClock (2*start)) (gs.flatMap round) = uniformClock (2*(start+gs.length)) := by
  induction gs generalizing start with
  | nil => simp [ClockLegal, runClocks]
  | cons g rest ih =>
    have h₁ : 2*start+2 < e := by simp only [List.length_cons] at h; omega
    have h₂ : 2*(start+1+rest.length) < e := by simp only [List.length_cons] at h; omega
    have next := ih (start+1) h₂
    have heq : 2*start+2 = 2*(start+1) := by omega
    simp only [List.flatMap_cons, clockLegal_append, runClocks_append, run_round, heq,
      List.length_cons]
    exact ⟨⟨legal_round start g e h₁, next.1⟩,
      next.2.trans (congrArg uniformClock (by omega))⟩

theorem legal_tail (n g : ℕ) :
    ClockLegal (uniformClock (2*n+1)) (uniformClock (2*n)) (tail g) ∧
    runClocks (uniformClock (2*n)) (tail g) = uniformClock (2*n+1) := by
  have hp : (2*n) % 2 = 0 := by omega
  simp [ClockLegal, runClocks, tail, both, lastB, uniformClock, Legal, Cuttable,
    Ready, activeAB, activeAC, activeBC, advance, bit, hp]

/-- The common event sequence is legal for every word length, and reaches
the precise completion state (not merely a sequence of individual plays). -/
theorem complete_word (y : List ℕ) (last : ℕ) :
    CompleteClocks (uniformClock (2*y.length+3)) (word y last) := by
  let n := (0 :: y).length
  have he : 2*y.length+3 = 2*n+1 := by simp [n]; omega
  rw [he]
  have hrs := legal_rounds (0 :: y) 0 (2*n+1) (by simp [n])
  have hstart : uniformClock (2*0) = zeroClocks := rfl
  have hrun : runClocks zeroClocks ((0::y).flatMap round) = uniformClock (2*n) := by
    simpa only [hstart, Nat.zero_add, n] using hrs.2
  obtain ⟨ht, ht'⟩ := legal_tail n last
  constructor
  · apply (clockLegal_append _ _ _ _).mpr
    exact ⟨hrs.1, hrun ▸ ht⟩
  · rw [word, runClocks_append, hrun, ht']

theorem runs_word (y : List ℕ) (last : ℕ) :
    Runs (uniformClock (2*y.length+3)) zeroClocks (uniformClock (2*y.length+3)) :=
  (complete_word y last).runs

/-- These trace equations retain the closing B event's single mask bit.
Thus A marks both complete streams, B marks both until its final event,
and C marks both throughout the common prefix. -/
theorem ownerTrace_rounds (o : Owner) (gs : List ℕ) :
    ownerTrace o (gs.flatMap round) = gs.map (both o) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases o <;> simp_all [ownerTrace, round, both, List.filter_append]

theorem ownerTrace_A (y : List ℕ) (last : ℕ) :
    ownerTrace .a (word y last) = (0::y).map (both .a) ++ [both .a last] := by
  change ownerTrace .a ((0::y).flatMap round ++ tail last) = _
  rw [show ownerTrace .a ((0::y).flatMap round ++ tail last) =
    ownerTrace .a ((0::y).flatMap round) ++ ownerTrace .a (tail last) from List.filter_append ..,
    ownerTrace_rounds]
  rfl

theorem ownerTrace_B (y : List ℕ) (last : ℕ) :
    ownerTrace .b (word y last) = (0::y).map (both .b) ++ [lastB last] := by
  change ownerTrace .b ((0::y).flatMap round ++ tail last) = _
  rw [show ownerTrace .b ((0::y).flatMap round ++ tail last) =
    ownerTrace .b ((0::y).flatMap round) ++ ownerTrace .b (tail last) from List.filter_append ..,
    ownerTrace_rounds]
  rfl

theorem ownerTrace_C (y : List ℕ) (last : ℕ) :
    ownerTrace .c (word y last) = (0::y).map (both .c) := by
  change ownerTrace .c ((0::y).flatMap round ++ tail last) = _
  rw [show ownerTrace .c ((0::y).flatMap round ++ tail last) =
    ownerTrace .c ((0::y).flatMap round) ++ ownerTrace .c (tail last) from List.filter_append ..,
    ownerTrace_rounds]
  exact List.append_nil _

end W19AlignedRounds
