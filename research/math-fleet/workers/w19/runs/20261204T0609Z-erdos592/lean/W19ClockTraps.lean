import Mathlib.Data.Fin.Basic

/-!
Completion-sensitive invariants of the synchronous inside schedule model.
This is the explicit cut-clock abstraction, not a full Architect strategy
or a simulation of asynchronous label buffering.
-/

namespace W19ClockTraps

inductive Owner where
  | a | b | c
  deriving DecidableEq

structure Clocks where
  ab : ℕ
  ac : ℕ
  bc : ℕ
  deriving DecidableEq

structure Move where
  owner : Owner
  first : Bool
  second : Bool

def bit (b : Bool) : ℕ := if b then 1 else 0

def cDone (e s : Clocks) : Prop := s.ac = e.ac ∧ s.bc = e.bc

instance (e s : Clocks) : Decidable (cDone e s) :=
  inferInstanceAs (Decidable (s.ac = e.ac ∧ s.bc = e.bc))

def activeAB (e s : Clocks) : Owner :=
  if s.ab < e.ab then (if s.ab % 2 = 0 then .a else .b) else .b

def activeAC (e s : Clocks) : Owner :=
  if s.ac < e.ac then (if s.ac % 2 = 0 then .a else .c)
  else if cDone e s then .a else .c

def activeBC (e s : Clocks) : Owner :=
  if s.bc < e.bc then (if s.bc % 2 = 0 then .b else .c)
  else if cDone e s then .b else .c

def Ready (e s : Clocks) : Owner → Prop
  | .a => activeAB e s = .a ∧ activeAC e s = .a
  | .b => activeAB e s = .b ∧ activeBC e s = .b
  | .c => activeAC e s = .c ∧ activeBC e s = .c

def Cuttable (e s : Clocks) (m : Move) : Prop :=
  match m.owner with
  | .a => (m.first = true → s.ab < e.ab) ∧ (m.second = true → s.ac < e.ac)
  | .b => (m.first = true → s.ab < e.ab) ∧ (m.second = true → s.bc < e.bc)
  | .c => (m.first = true → s.ac < e.ac) ∧ (m.second = true → s.bc < e.bc)

def Legal (e s : Clocks) (m : Move) : Prop :=
  Ready e s m.owner ∧ Cuttable e s m ∧ (m.first || m.second) = true

def advance (s : Clocks) (m : Move) : Clocks :=
  match m.owner with
  | .a => ⟨s.ab + bit m.first, s.ac + bit m.second, s.bc⟩
  | .b => ⟨s.ab + bit m.first, s.ac, s.bc + bit m.second⟩
  | .c => ⟨s.ab, s.ac + bit m.first, s.bc + bit m.second⟩

def Step (e s t : Clocks) : Prop := ∃ m, Legal e s m ∧ t = advance s m

inductive Runs (e : Clocks) : Clocks → Clocks → Prop
  | refl (s : Clocks) : Runs e s s
  | cons {s t u : Clocks} : Step e s t → Runs e t u → Runs e s u

def EarlyABEnd (e s : Clocks) : Prop := e.ab ≤ s.ab ∧ s.ac < e.ac

def Finished (e s : Clocks) : Prop := s.ab = e.ab ∧ s.ac = e.ac ∧ s.bc = e.bc

theorem advance_mono (s : Clocks) (m : Move) :
    s.ab ≤ (advance s m).ab ∧ s.ac ≤ (advance s m).ac ∧ s.bc ≤ (advance s m).bc := by
  rcases m with ⟨o, x, y⟩
  cases o <;> simp [advance]

theorem step_mono {e s t : Clocks} (h : Step e s t) :
    s.ab ≤ t.ab ∧ s.ac ≤ t.ac ∧ s.bc ≤ t.bc := by
  obtain ⟨m, _, rfl⟩ := h
  exact advance_mono s m

theorem runs_mono {e s t : Clocks} (h : Runs e s t) :
    s.ab ≤ t.ab ∧ s.ac ≤ t.ac ∧ s.bc ≤ t.bc := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | cons hst _ ih =>
      obtain ⟨hab, hac, hbc⟩ := step_mono hst
      exact ⟨hab.trans ih.1, hac.trans ih.2.1, hbc.trans ih.2.2⟩

/-- Once AB finishes too early, its first owner can never make the final AC
cut. A C-owned AC step cannot reach an odd terminal clock. -/
theorem early_ab_end_step {e s t : Clocks} (hodd : e.ac % 2 = 1)
    (htrap : EarlyABEnd e s) (hstep : Step e s t) : EarlyABEnd e t := by
  obtain ⟨⟨o, x, y⟩, hlegal, rfl⟩ := hstep
  rcases htrap with ⟨hab, hac⟩
  cases o with
  | a =>
      have hr : activeAB e s = .a := hlegal.1.1
      have hn : ¬ s.ab < e.ab := Nat.not_lt.mpr hab
      simp [activeAB, hn] at hr
  | b =>
      change e.ab ≤ s.ab + bit x ∧ s.ac < e.ac
      exact ⟨hab.trans (Nat.le_add_right _ _), hac⟩
  | c =>
      have hr : activeAC e s = .c := hlegal.1.1
      have hpar : s.ac % 2 ≠ 0 := by
        intro hz
        simp [activeAC, hac, hz] at hr
      have hpar' : s.ac % 2 = 1 := by omega
      change e.ab ≤ s.ab ∧ s.ac + bit x < e.ac
      refine ⟨hab, ?_⟩
      cases x <;> simp only [bit, Bool.false_eq_true, if_false, if_true, Nat.add_zero]
      · exact hac
      · omega

theorem early_ab_end_runs {e s t : Clocks} (hodd : e.ac % 2 = 1)
    (h : Runs e s t) : EarlyABEnd e s → EarlyABEnd e t := by
  induction h with
  | refl => exact id
  | cons hst _ ih => exact fun hs => ih (early_ab_end_step hodd hs hst)

theorem no_finish_after_early_ab_end {e s t : Clocks} (hodd : e.ac % 2 = 1)
    (htrap : EarlyABEnd e s) (h : Runs e s t) : ¬ Finished e t := by
  intro hf
  have ht := (early_ab_end_runs hodd h htrap).2
  rw [hf.2.1] at ht
  exact Nat.lt_irrefl _ ht

/-- Every prefix that still has a successful completion must finish AC by
the time AB has finished. This holds for arbitrary profile lengths. -/
theorem coaccessible_ab_end_implies_ac_end {e s t : Clocks}
    (hodd : e.ac % 2 = 1) (hr : Runs e s t) (hf : Finished e t)
    (hab : e.ab ≤ s.ab) : s.ac = e.ac := by
  have hle : s.ac ≤ e.ac := by
    have hm := (runs_mono hr).2.1
    rwa [hf.2.1] at hm
  by_contra hne
  have hlt : s.ac < e.ac := by omega
  exact no_finish_after_early_ab_end hodd ⟨hab, hlt⟩ hr hf

/-- Making only AC's first cut before AB starts produces a deadlock, also
when AC has only a single first-owner cut. -/
theorem initial_ac_only_deadlock (e : Clocks)
    (hab : 0 < e.ab) (hbc : 0 < e.bc) (o : Owner) :
    ¬ Ready e ⟨0, 1, 0⟩ o := by
  have hn : (0 : ℕ) ≠ e.bc := Nat.ne_of_lt hbc
  have hc : activeAC e ⟨0, 1, 0⟩ = .c := by
    by_cases hh : 1 < e.ac
    · simp [activeAC, hh]
    · simp [activeAC, hh, cDone, hn]
  cases o <;> simp [Ready, activeAB, activeBC, hab, hbc, hc]

end W19ClockTraps
