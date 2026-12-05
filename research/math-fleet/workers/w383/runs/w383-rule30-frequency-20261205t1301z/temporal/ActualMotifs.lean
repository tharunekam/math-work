import OMAReductions.R_Rule30_centerColumn_frequency_half_R1
import TemporalMotifs

namespace Rule30Motif

private theorem actual_signed (n : ℕ) :
    total (fun t => sign (Rule30.state t 0)) n =
      ∑ t ∈ Finset.range n, if Rule30.centerColumn t then (1 : ℤ) else -1 := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total, Finset.sum_range_succ, ih]
    congr 1
    change sign (Rule30.centerColumn n) = _
    cases Rule30.centerColumn n <;> decide

/-- The registered integral discrepancy bound is equivalent to sublinear excess
of the spatial pattern 01* over 000 and 101 along the genuine center column. -/
theorem registered_iff_motif : OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔
    Sublinear (total (fun t => motif (Rule30.state t (-1)) (Rule30.state t 0) (Rule30.state t 1))) := by
  let S := total (fun t => sign (Rule30.state t 0))
  have criterion : OMA.R_Rule30_centerColumn_frequency_half_R1.H2 ↔ Sublinear S := by
    have eq (k n : ℕ) :
        |(k:ℤ)*S n| = (k:ℤ)*|∑ t ∈ Finset.range n,
          if Rule30.centerColumn t then (1 : ℤ) else -1| := by
      dsimp [S]
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ)≤k), actual_signed]
    constructor
    · intro h k hk
      obtain ⟨m,hm⟩ := h k hk
      exact ⟨m,fun n hn => abs_le.mp (by rw [eq]; exact hm n hn)⟩
    · intro h k hk
      obtain ⟨m,hm⟩ := h k hk
      exact ⟨m,fun n hn => by rw [←eq]; exact abs_le.mpr (hm n hn)⟩
  apply criterion.trans
  simpa [S] using
    motif_iff Rule30.state (fun _ _ => rfl) 0

end Rule30Motif

#print axioms Rule30Motif.registered_iff_motif
