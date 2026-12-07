prelude
import PulseCensus

namespace Rule30SparseRecordMask
open Rule30RecordSampling (Complements)
open Rule30RecordBlockFilter (per mass select wordMatch)
open Rule30PairSeparation (RuleLaw)

def step (bits : Nat → Nat → Bool) (r : Nat) (f : Nat → Bool) :
    Option Bool → Nat → Bool
  | none => f
  | some b => select f (wordMatch bits r (fun _ => b) 1)

def filter (bits : Nat → Nat → Bool) (r : Nat) (f : Nat → Bool) :
    List (Option Bool) → Nat → Bool
  | [] => f
  | slot :: rest => filter bits (r + 1) (step bits r f slot) rest

def holes : List (Option Bool) → Nat
  | [] => 0
  | none :: rest => holes rest + 1
  | some _ :: rest => holes rest

private theorem period_step (bits : Nat → Nat → Bool) (law : Complements bits)
    (r : Nat) (f : Nat → Bool) (old : per f r) (slot : Option Bool) :
    per (step bits r f slot) (r + 1) := by
  cases slot with
  | none => exact Rule30RecordBlockFilter.per_next f r old
  | some b =>
    intro t
    change (f (t + 2^(r+1)) && wordMatch bits r (fun _ => b) 1 (t + 2^(r+1))) =
      (f t && wordMatch bits r (fun _ => b) 1 t)
    rw [Rule30RecordBlockFilter.per_next f r old t,
      Rule30RecordBlockFilter.match_period bits law r (fun _ => b) 1 t]

/-- Exact number of rank choices after prescribing an arbitrary subset of the
bits in a rank interval. A none entry leaves that rank free. -/
theorem masked_mass (bits : Nat → Nat → Bool) (law : Complements bits)
    (slots : List (Option Bool)) (r : Nat) (f : Nat → Bool) (old : per f r) :
    mass (filter bits r f slots) (r + slots.length) = 2^(holes slots) * mass f r := by
  induction slots generalizing r f with
  | nil => simp [filter, holes]
  | cons slot rest ih =>
    change mass (filter bits (r+1) (step bits r f slot) rest) (r+(rest.length+1)) = _
    rw [show r+(rest.length+1)=(r+1)+rest.length by omega,
      ih (r+1) (step bits r f slot) (period_step bits law r f old slot)]
    cases slot with
    | none =>
      change 2^(holes rest) * mass f (r+1) = 2^(holes rest+1) * mass f r
      rw [Rule30RecordBlockFilter.mass_next f r old, Nat.pow_succ, Nat.mul_assoc]
    | some b =>
      change 2^(holes rest) * mass (select f (wordMatch bits r (fun _ => b) 1)) (r+1) = _
      simpa only [holes] using congrArg (fun n => 2^(holes rest) * n)
        (Rule30RecordBlockFilter.one_word bits law f r old (fun _ => b) 1)

/-- The masked count applies to the actual phase-shifted dyadic record bits
of the one-black Rule 30 orbit. -/
theorem singleton_masked_mass (x : Nat → Int → Bool) (ux : RuleLaw x)
    (seed : ∀ z : Int, x 0 z = decide (z=0)) (a d r : Nat)
    (slots : List (Option Bool)) (f : Nat → Bool) (old : per f r) :
    mass (filter (Rule30PulseCensus.observed x a d) r f slots) (r+slots.length) =
      2^(holes slots) * mass f r := by
  have law : Complements (Rule30PulseCensus.observed x a d) := by
    intro rank t
    dsimp only [Rule30PulseCensus.observed]
    rw [show a+(t+2^rank)+d+Rule30DyadicCoordinates.record x (2^rank)/2 =
        (a+t+d+Rule30DyadicCoordinates.record x (2^rank)/2)+2^rank by omega]
    exact Rule30DyadicCoordinates.record_flip x ux seed _ (Nat.two_pow_pos _) _
  exact masked_mass _ law slots r f old

end Rule30SparseRecordMask
#print axioms Rule30SparseRecordMask.masked_mass
#print axioms Rule30SparseRecordMask.singleton_masked_mass
