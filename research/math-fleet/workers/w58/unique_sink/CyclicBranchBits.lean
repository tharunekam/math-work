import EscapeTranscripts

/-! A cyclic assignment of affine-branch bits for any ordered word of real
weights. Pairwise agreement of input or output at every site forces equal words. -/

noncomputable section

namespace MathFleet.W58.CyclicBranchBits

open MathFleet.W58.FoldedTranscripts
open MathFleet.W58.WeightedFoldedWalk
open MathFleet.W58.EscapeTranscripts

def underlying (e : Event) : FoldedDrift.Letter := ⟨e.weight, e.input⟩

theorem decode_emit (as : List FoldedDrift.Letter) (z : ℝ) :
    (emit as z).map underlying = as := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih =>
    change a :: (emit as (FoldedDrift.step a z)).map underlying = a :: as
    rw [ih]

theorem emit_weights (as : List FoldedDrift.Letter) (z : ℝ) :
    (emit as z).map Event.weight = as.map FoldedDrift.Letter.weight := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih =>
    change a.weight :: (emit as (FoldedDrift.step a z)).map Event.weight = a.weight :: _
    rw [ih]

theorem decode_events (as : List FoldedDrift.Letter) (p : Bool) :
    (events as p).map underlying = as := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih =>
    change a :: (events as a.negative).map underlying = a :: as
    rw [ih]

theorem phase_closed (as : List FoldedDrift.Letter) :
    lastPhase as (lastPhase as false) = lastPhase as false := by
  cases as <;> rfl

private theorem compat_sym {es fs : List Event} (hc : List.Forall₂ Compatible es fs) :
    List.Forall₂ Compatible fs es := by
  induction hc with
  | nil => exact .nil
  | cons hh _ ih =>
    refine .cons ⟨hh.1.symm, ?_⟩ ih
    rcases hh.2 with h | h
    · exact Or.inl h.symm
    · exact Or.inr h.symm

def start (as : List FoldedDrift.Letter) (h : FoldedDrift.drift as ≤ 0) : ℝ :=
  Classical.choose ((FoldedDrift.fixed_iff_drift_nonpos as).2 h)

theorem start_fixed (as : List FoldedDrift.Letter) (h : FoldedDrift.drift as ≤ 0) :
    FoldedDrift.walk as (start as h) = start as h :=
  Classical.choose_spec ((FoldedDrift.fixed_iff_drift_nonpos as).2 h)

private theorem periodic_emit (as : List FoldedDrift.Letter) (h : FoldedDrift.drift as ≤ 0) :
    FiniteTrace (emit as (start as h)) (start as h) (start as h) := by
  have ht := emit_trace as (start as h)
  rw [start_fixed] at ht
  exact ht

def transcript (as : List FoldedDrift.Letter) : List Event :=
  if h : FoldedDrift.drift as ≤ 0 then emit as (start as h) else events as (lastPhase as false)

theorem decode (as : List FoldedDrift.Letter) : (transcript as).map underlying = as := by
  unfold transcript
  split <;> first | apply decode_emit | apply decode_events

/-- For two words with the same weights, equality of the output on all sites
where the inputs differ forces equality of the original words. -/
theorem separated (as bs : List FoldedDrift.Letter)
    (hn : ¬ SignedSum (as.map FoldedDrift.Letter.weight) 0)
    (hc : List.Forall₂ Compatible (transcript as) (transcript bs)) : as = bs := by
  by_cases ha : FoldedDrift.drift as ≤ 0
  · by_cases hb : FoldedDrift.drift bs ≤ 0
    · simp only [transcript, dif_pos ha, dif_pos hb] at hc
      have hz : ¬ SignedSum ((emit as (start as ha)).map Event.weight) 0 := by
        rw [emit_weights]
        exact hn
      have same := finite_separation hc hz (periodic_emit as ha) (periodic_emit bs hb)
      have eqWords := congrArg (List.map underlying) same
      simpa only [decode_emit] using eqWords
    · simp only [transcript, dif_pos ha, dif_neg hb] at hc
      exact (excludes_finite bs (lastPhase bs false) (phase_closed bs)
        (lt_of_not_ge hb) (periodic_emit as ha) hc).elim
  · by_cases hb : FoldedDrift.drift bs ≤ 0
    · simp only [transcript, dif_neg ha, dif_pos hb] at hc
      exact (excludes_finite as (lastPhase as false) (phase_closed as)
        (lt_of_not_ge ha) (periodic_emit bs hb) (compat_sym hc)).elim
    · simp only [transcript, dif_neg ha, dif_neg hb] at hc
      exact escaping_separation as bs (lastPhase as false) (lastPhase bs false)
        (phase_closed as) (phase_closed bs) (lt_of_not_ge ha) (lt_of_not_ge hb) hc

#print axioms decode
#print axioms separated

end MathFleet.W58.CyclicBranchBits
