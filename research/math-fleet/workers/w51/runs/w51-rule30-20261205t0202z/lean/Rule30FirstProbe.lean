import Rule30PhysicalRewind

/-! One rewound snapshot records the least incorrect center-clock sample. -/

namespace W51.PhysicalRewind

open W51.ForcedEast W51.DyadicDetector W51.RootCriterion

private theorem outer_congr (w v a : ℕ → Bool) (s k : ℕ)
    (h : ∀ i, east w a s i = east v a s i) :
    ∀ i ≥ k, east w a (s+k) i = east v a (s+k) i := by
  induction k with
  | zero => exact fun i _ => h i
  | succ k ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ j =>
      rw [Nat.add_succ, east_succ, east_succ, ih j (by omega),
        ih (j+1) (by omega), ih (j+2) (by omega)]

theorem correct_prefix_white (N p d : ℕ) (hN : N ≤ d) (hd : 0 < d)
    (h : ∀ u ≤ d-N, guess N p u = Rule30.centerColumn (N+u)) :
    probe N p d = false := by
  let a := fun j => Rule30.state N ((j+1 : ℕ) : ℤ)
  let v := fun u => Rule30.centerColumn (N+u)
  have rows (i : ℕ) : east (guess N p) a (d-N) i = east v a (d-N) i := by
    cases i with
    | zero => simpa only [east_zero] using h (d-N) (by omega)
    | succ j => exact equal_interior (guess N p) v a (d-N) (fun u hu => h u (by omega)) j
  have eqs := outer_congr (guess N p) v a (d-N) (2^d-d) rows (2^d-d) (by omega)
  have bound := le_pow d
  have he : d-N+(2^d-d) = 2^d-N := by omega
  rw [he] at eqs
  change east (guess N p) a (2^d-N) (2^d-d) = false
  rw [eqs]
  change east (fun k => Rule30.centerColumn (N+k))
    (fun j => Rule30.state N ((j+1 : ℕ) : ℤ)) (2^d-N) (2^d-d) = false
  rw [canonical_restart, show N+(2^d-N) = 2^d by omega,
    show ((2^d-d : ℕ) : ℤ) = ((2^d : ℕ) : ℤ)-(d : ℤ) by omega,
    singleton_dyadic_white d hd]

private theorem backs_local (n : ℕ) (a b : W51.Rewind.Row) (d : ℕ)
    (h : ∀ j ≤ d, a j = b j) :
    (W51.Rewind.back^[n]) a d = (W51.Rewind.back^[n]) b d := by
  induction n generalizing a b d with
  | zero => exact h d (by omega)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact W51.Rewind.back_local _ _ d (fun j hj => ih a b j (fun i hi => h i (by omega)))

/-- One snapshot at any depth D can supply all earlier probes through D.
Only the prefix through d of the rewound snapshot enters the d-th test. -/
theorem snapshot_probes (N p D d : ℕ) (hN : N ≤ d) (hd : d ≤ D) :
    probe N p d = (W51.Rewind.back^[D]) (frame N (guess N p) (D-N)) d := by
  rw [probe_eq_rewind N p d hN]
  let a := frame N (guess N p) (d-N)
  let b := frame N (guess N p) (D-N)
  have eqs (j : ℕ) (hj : j ≤ d) : b j = (W51.Rewind.step^[D-d]) a j := by
    have h := frame_iterate N (guess N p) (d-N) (D-d) d (by omega) j hj
    simpa only [show d-N+(D-d) = D-N by omega] using h
  have inv : (W51.Rewind.back^[D-d]) ((W51.Rewind.step^[D-d]) a) = a :=
    (show Function.LeftInverse W51.Rewind.back W51.Rewind.step from W51.Rewind.back_step).iterate (D-d) a
  change (W51.Rewind.back^[d]) a d = (W51.Rewind.back^[D]) b d
  conv_rhs => rw [show D = d+(D-d) by omega, Function.iterate_add_apply]
  exact backs_local d a _ d (fun j hj => by
    have h := backs_local (D-d) b ((W51.Rewind.step^[D-d]) a) j (fun i hi => eqs i (by omega))
    rw [inv] at h
    exact h.symm)

/-- When the proposed clock first fails at s, exactly that age is the
least positive tested depth at which the common rewound snapshot is black. -/
theorem first_phantom (N p s D : ℕ) (hD : N+s ≤ D)
    (prev : ∀ u < s, guess N p u = Rule30.centerColumn (N+u))
    (bad : guess N p s ≠ Rule30.centerColumn (N+s)) :
    (W51.Rewind.back^[D]) (frame N (guess N p) (D-N)) (N+s) = true ∧
    ∀ d, N ≤ d → 0 < d → d < N+s →
      (W51.Rewind.back^[D]) (frame N (guess N p) (D-N)) d = false := by
  constructor
  · rw [← snapshot_probes N p D (N+s) (by omega) hD]
    exact first_error_black N p s prev bad
  · intro d hN hd hlt
    rw [← snapshot_probes N p D d hN (by omega)]
    exact correct_prefix_white N p d hN hd (fun u hu => prev u (by omega))

end W51.PhysicalRewind
