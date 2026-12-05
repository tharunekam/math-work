import Rule30EasternFirstArrival
import Rule30FirstDiscrepancy

/-! Recognizing the singleton origin by a finite vertical record, starting
when the first black cell reaches the observation site. Rule30PrizeKit's
`Rule30ColumnSeparation` (revision `b388c9f`) proves finite separation for
columns observed from common global time zero, including opposite sites at
the same distance. Here each site's observation clock starts at its arrival.
-/

namespace W51.TraceRecognition

def firstArrival (z : ℤ) (r : ℕ) : Bool := Rule30.state (z.natAbs+r) z

/-- A finite observation deadline for each candidate coordinate. -/
def deadline : ℤ → ℕ
  | .ofNat d => 2*d
  | .negSucc _ => 18

/-- The exact first differing age for every site other than the origin. -/
noncomputable def firstDifference : (z : ℤ) → z ≠ 0 → ℕ
  | .ofNat 0, h => False.elim (h rfl)
  | .ofNat (d+1), _ => W51.EasternFirstArrival.firstMismatch (d+1) (by omega)
  | .negSucc n, _ => W51.FirstDiscrepancy.mismatchAge (n+1)

theorem agrees_before_first (z : ℤ) (hz : z ≠ 0) (r : ℕ)
    (hr : r ≤ firstDifference z hz) :
    (firstArrival z r = Rule30.centerColumn r ↔ r < firstDifference z hz) := by
  cases z with
  | ofNat d =>
    cases d with
    | zero => exact False.elim (hz rfl)
    | succ d =>
      let p := d+1
      have hp : 0 < p := by dsimp [p]; omega
      change r ≤ W51.EasternFirstArrival.firstMismatch p hp at hr
      change (W51.EasternFirstArrival.trace p r = Rule30.centerColumn r ↔
        r < W51.EasternFirstArrival.firstMismatch p hp)
      constructor
      · intro eq
        by_contra! late
        have atCut : r = W51.EasternFirstArrival.firstMismatch p hp := by omega
        subst r
        exact W51.EasternFirstArrival.firstMismatch_spec p hp
          (by simpa [W51.EasternFirstArrival.trace, Rule30.centerColumn] using eq.symm)
      · intro before
        simpa [W51.EasternFirstArrival.trace, Rule30.centerColumn] using
          (W51.EasternFirstArrival.firstMismatch_min p hp r before).symm
  | negSucc n =>
    exact W51.FirstDiscrepancy.western_first_discrepancy (n+1) r (by omega) hr

/-- The center is the only site whose first-arrival record matches that of
the origin through the specified finite deadline. -/
theorem origin_iff_window (z : ℤ) :
    (∀ r ≤ deadline z, firstArrival z r = Rule30.centerColumn r) ↔ z = 0 := by
  cases z with
  | ofNat d =>
    constructor
    · intro same
      by_contra other
      have hd : 0 < d := Nat.pos_of_ne_zero (fun h => other (by cases h; rfl))
      obtain ⟨r, hr, bad⟩ := W51.EasternFirstArrival.distinct_sites 0 d hd
      have atSite := same r hr
      change Rule30.state (d+r) (d : ℤ) = Rule30.centerColumn r at atSite
      exact bad (by simpa [W51.EasternFirstArrival.trace, Rule30.centerColumn] using atSite.symm)
    · intro zero
      have d0 : d = 0 := congrArg Int.toNat zero
      subst d
      intro r _
      simp [firstArrival, Rule30.centerColumn]
  | negSucc n =>
    constructor
    · intro same
      obtain ⟨r, hr, bad⟩ := W51.FirstDiscrepancy.every_western_trace_differs (n+1) (by omega)
      have atSite := same r (show r ≤ 18 by omega)
      exact False.elim (bad atSite)
    · intro impossible
      cases impossible

theorem origin_iff_trace (z : ℤ) :
    (∀ r, firstArrival z r = Rule30.centerColumn r) ↔ z = 0 := by
  constructor
  · intro same
    exact (origin_iff_window z).mp (fun r _ => same r)
  · rintro rfl r
    simp [firstArrival, Rule30.centerColumn]

end W51.TraceRecognition
