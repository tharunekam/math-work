import W51SponsorStripLanguage
import Ruliology.CellularAutomata.Rule30LongRunTails

/-! The width-five language and the 35-state DFA are due to Katip Kurtuluş
and the contributors credited in Rule30LongRunTails (PRs 437 and 456).
A six-bit factor stops that DFA from every live state. A fifteen-bit loop
in the six-cell observer contains the factor, so a fixed prefix embeds the
whole six-cell language outside every factor of the published block language. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace W51.SponsorStripSeparation

open Ruliology.CellularAutomata
open Rule30LongRunTails
open W51.StripAutomaton
open W51.SponsorStripLanguage (blackPrefix)

def barrier : List Bool := [false, true, false, true, false, false]
def loopWord : List Bool := List.replicate 8 false ++ (barrier ++ [true])
def wordStart : List Bool := blackPrefix ++ loopWord

/-- A factor of any finite concatenation covered by the sponsor's width-five
long-run theorem. This permits the factor to cross arbitrarily many block
boundaries, with an independent shield length and tail in each block. -/
def FiveFactor (w : List Bool) : Prop :=
  ∃ (bs : List (Nat × List Bool)) (a b : List Bool),
    (∀ u ∈ bs, 9 ≤ u.1 ∧ tailOK 5 (longSet 5 9) u.2 = true) ∧
    bs.flatMap block = a ++ (w ++ b)

private theorem run_append (u v : List Bool) (q : Nat) :
    tail5MinDfaRun q (u ++ v) =
      match tail5MinDfaRun q u with
      | some t => tail5MinDfaRun t v
      | none => none := by
  induction u generalizing q with
  | nil => rfl
  | cons b u ih =>
    simp only [List.cons_append, tail5MinDfaRun]
    cases tail5MinDfaStep q b with
    | none => rfl
    | some t => exact ih t

private theorem step_lt {q t : Nat} {b : Bool} (h : tail5MinDfaStep q b = some t) : t < 35 := by
  let j := if b then minDfa35Next1.getD q 35 else minDfa35Next0.getD q 35
  change (if j < 35 then some j else none) = some t at h
  by_cases hj : j < 35
  · rw [if_pos hj] at h
    exact Option.some.inj h ▸ hj
  · rw [if_neg hj] at h
    contradiction

private theorem output_lt (u : List Bool) (q t : Nat) (hq : q < 35)
    (h : tail5MinDfaRun q u = some t) : t < 35 := by
  induction u generalizing q with
  | nil =>
    have eq : q = t := Option.some.inj h
    omega
  | cons b u ih =>
    cases e : tail5MinDfaStep q b with
    | none => simp [tail5MinDfaRun, e] at h
    | some j => exact ih j (step_lt e) (by simpa only [tail5MinDfaRun, e] using h)

private theorem stop_all : ∀ q : Fin 35, tail5MinDfaRun q.val barrier = none := by
  decide +kernel

private theorem reset_nine : ∀ q : Fin 35,
    tail5MinDfaRun q.val (List.replicate 9 true) = some 0 := by decide +kernel

private theorem black_zero : ∀ k : Nat, tail5MinDfaRun 0 (List.replicate k true) = some 0
  | 0 => rfl
  | k+1 => black_zero k

private theorem reset_long (q : Fin 35) (r : Nat) (hr : 9 ≤ r) :
    tail5MinDfaRun q.val (List.replicate r true) = some 0 := by
  have split_nine (k : Nat) : List.replicate (k+9) true =
      List.replicate 9 true ++ List.replicate k true := rfl
  rw [show r = (r-9)+9 by omega, split_nine, run_append, reset_nine q]
  exact black_zero _

private theorem blocks_run (bs : List (Nat × List Bool)) (q : Fin 35)
    (good : ∀ u ∈ bs, 9 ≤ u.1 ∧ tailOK 5 (longSet 5 9) u.2 = true) :
    ∃ t : Nat, tail5MinDfaRun q.val (bs.flatMap block) = some t := by
  induction bs generalizing q with
  | nil => exact ⟨q.val,rfl⟩
  | cons u bs ih =>
    obtain ⟨shield,allowed⟩ := good u (by simp)
    have accepted := (tailOK5_iff_minDfa35 u.2).mp allowed
    cases e : tail5MinDfaRun 0 u.2 with
    | none => simp [tail5MinDfaAccepts, e] at accepted
    | some j =>
      have first : tail5MinDfaRun q.val (block u) = some j := by
        rw [block, run_append, reset_long q u.1 shield]
        exact e
      obtain ⟨t, ht⟩ := ih (⟨j, output_lt u.2 0 j (by decide) e⟩ : Fin 35)
        (fun v hv => good v (List.mem_cons_of_mem _ hv))
      exact ⟨t, by simpa only [List.flatMap_cons, run_append, first] using ht⟩

private theorem no_run (q : Fin 35) (a b : List Bool) :
    tail5MinDfaRun q.val (a ++ (barrier ++ b)) = none := by
  rw [run_append]
  cases h : tail5MinDfaRun q.val a with
  | none => rfl
  | some t =>
    change tail5MinDfaRun t (barrier ++ b) = none
    have stopped := stop_all (⟨t, output_lt a q.val t q.isLt h⟩ : Fin 35)
    rw [run_append, stopped]

theorem barrier_outside_five (a b : List Bool) : ¬ FiveFactor (a ++ (barrier ++ b)) := by
  rintro ⟨bs, u, v, good, found⟩
  obtain ⟨t, live⟩ := blocks_run bs (0 : Fin 35) good
  have stopped := no_run (0 : Fin 35) (u ++ a) (b ++ v)
  rw [found] at live
  simp only [List.append_assoc] at live stopped
  rw [stopped] at live
  contradiction

theorem loop_preserves_six (v : List Bool) : accepts 0 (loopWord ++ v) = accepts 0 v := rfl

theorem marked_outside_five (v : List Bool) : ¬ FiveFactor (wordStart ++ v) := by
  have h := barrier_outside_five (blackPrefix ++ List.replicate 8 false) (true :: v)
  simpa only [wordStart, loopWord, List.append_assoc, List.cons_append, List.nil_append] using h

/-- At length n+24 there are at least (3/2)^n / 4 distinct excluded words
that occur in no concatenation of width-five long-run blocks. -/
theorem many_separated (n : Nat) : ∃ ws : List (List Bool), ws.Nodup ∧
    3^n ≤ 4*(2^n*ws.length) ∧ ∀ w ∈ ws, w.length = n+24 ∧
      ¬ Rule30StripCertificates.EventuallyWord w ∧ ¬ FiveFactor w := by
  refine ⟨(words n 0).map (wordStart ++ ·), ?_, by simpa using many_words n, ?_⟩
  · apply List.pairwise_map.mpr
    exact (words_nodup n 0).imp (fun ne eq => ne ((List.append_right_inj wordStart).mp eq))
  · intro w mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp mem
    obtain ⟨length, valid⟩ := words_spec n 0 hv
    have size : wordStart.length = 24 := by decide +kernel
    have excluded := W51.SponsorStripLanguage.singleton_excluded
      (v := loopWord ++ v) (by rw [loop_preserves_six]; exact valid)
    exact ⟨by rw [List.length_append, size, length]; omega,
      by simpa only [wordStart, List.append_assoc] using excluded, marked_outside_five v⟩

#print axioms barrier_outside_five
#print axioms loop_preserves_six
#print axioms marked_outside_five
#print axioms many_separated
end W51.SponsorStripSeparation
