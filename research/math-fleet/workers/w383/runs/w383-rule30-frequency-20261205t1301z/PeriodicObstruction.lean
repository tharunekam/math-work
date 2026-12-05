import DiscrepancyCore

/-! Periodic configurations distinguishing strip constraints from seed-specific density. -/

namespace Rule30Frequency.RingSeven

def mask (phase : Nat) : Nat :=
  match phase % 4 with
  | 0 => 1
  | 1 => 67
  | 2 => 100
  | _ => 63

def cell (t i : Nat) : Bool := (mask t).testBit (i % 7)

theorem finite_update :
    ∀ t : Fin 4, ∀ i : Fin 7,
      cell (t.val + 1) i.val = xor (cell t.val (i.val + 6))
        (cell t.val i.val || cell t.val (i.val + 1)) := by decide

theorem period_four (t i : Nat) : cell (t + 4) i = cell t i := by
  unfold cell mask
  rw [Nat.add_mod_right]

def activity (t : Nat) : Int :=
  signed00 (cell t 6) (cell t 0) (cell t 1) -
    signed00 (cell t 5) (cell t 6) (cell t 0)

theorem cycle_bias :
    signedPrefix (fun t => sign (cell t 0)) 4 = 2 ∧
    signedPrefix (fun t => sign (cell t 5)) 4 = 0 ∧ signedPrefix activity 4 = 1 := by decide

theorem cycle_activity_repeats (t : Nat) : activity (t + 4) = activity t := by
  simp only [activity, period_four]

theorem activity_all_cycles (m : Nat) : signedPrefix activity (4 * m) = (m : Int) := by
  induction m with
  | zero => decide
  | succ m ih =>
    have ha (r : Nat) : activity (4 * m + r) = activity r := by
      clear ih
      induction m with
      | zero => simp
      | succ k hk =>
        rw [show 4 * (k + 1) + r = (4 * k + r) + 4 by omega, cycle_activity_repeats, hk]
    rw [show 4 * (m + 1) = (4 * m + 0) + 1 + 1 + 1 + 1 by omega]
    simp only [signedPrefix]
    rw [Nat.add_zero, ih]
    have h0 := ha 0
    have h1 := ha 1
    have h2 := ha 2
    have h3 := ha 3
    simp only [Nat.add_zero] at h0
    have v : activity 0 + activity 1 + activity 2 + activity 3 = 1 := by decide
    omega

end Rule30Frequency.RingSeven

#print axioms Rule30Frequency.RingSeven.finite_update
#print axioms Rule30Frequency.RingSeven.period_four
#print axioms Rule30Frequency.RingSeven.cycle_bias
#print axioms Rule30Frequency.RingSeven.activity_all_cycles
