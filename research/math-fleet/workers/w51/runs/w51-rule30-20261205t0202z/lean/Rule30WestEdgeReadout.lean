import Rule30EvenClockLucas
import Rule30FiniteDeadline

/-! Reading a center bit backwards from the true left exterior. In a dyadic
time block, the same Boolean difference order tests both ages of a lag.
Only the final p ages of a block can need a left-edge correction. -/

namespace W51.WestEdgeReadout

open W51.EvenClockPair

def report (t h : ℕ) : Bool :=
  delta (rightTrace (t : ℤ)) (2^h) (t - 2^h)

def correction (t p h : ℕ) : Bool :=
  Rule30.state (t + p - 2^h) (-((2^h : ℕ) : ℤ))

/-- The order-2^h difference sees only the two endpoints. The last is
the center and the first has the fixed physical coordinate -2^h. -/
theorem endpoints (t h : ℕ) (fits : 2^h ≤ t) :
    report t h = xor (Rule30.state (t - 2^h) (-((2^h : ℕ) : ℤ)))
      (Rule30.centerColumn t) := by
  rw [report, delta_pow2, Nat.sub_add_cancel fits]
  have first : ((t - 2^h : ℕ) : ℤ) - (t : ℤ) = -((2^h : ℕ) : ℤ) := by omega
  simp only [rightTrace, first, sub_self, Rule30.centerColumn]

/-- The earlier endpoint is outside the true light cone whenever t belongs
to the dyadic block. This reads the center using at most t past updates. -/
theorem read_center (t h : ℕ) (lower : 2^h ≤ t) (upper : t < 2 * 2^h) :
    report t h = Rule30.centerColumn t := by
  have white := W51.Rule30Strip.left_exterior (t - 2^h) (-((2^h : ℕ) : ℤ)) (by omega)
  rw [endpoints t h lower, white]
  cases Rule30.centerColumn t <;> rfl

/-- The left-moving chart for the parity erasure whose physical right
diagonal has fixed depth d and whose initial age is s. -/
def erasure (d : ℤ) (s h : ℕ) : Bool :=
  W51.WestClockPivots.whiteParity
    (W51.WestClockPivots.singleton (2 * (s : ℤ) - d - 2) 0) s (2^h)

private theorem erasure_eq (d : ℤ) (s h : ℕ) (positive : 0 < h) :
    erasure d s h = delta (rightTrace d) (2^h - 1) s := by
  rw [erasure, singleton_dyadic_ray _ 0 s h positive, Nat.zero_add]
  rw [show ((0 : ℕ) : ℤ) - (2 * (s : ℤ) - d - 2) + 2 * (s : ℤ) - 2 = d by omega]

/-- Two neighboring actual erasure observations, both of duration 2^h,
give the report used in the center-lag test. -/
theorem report_erasures (t h : ℕ) (positive : 0 < h) :
    report t h = xor (erasure (t : ℤ) (t - 2^h) h)
      (erasure (t : ℤ) (t - 2^h + 1) h) := by
  rw [erasure_eq _ _ _ positive, erasure_eq _ _ _ positive]
  let ray := rightTrace (t : ℤ)
  let s := t - 2^h
  have nonzero : 0 < 2^h := by positivity
  have order : 2^h = (2^h - 1) + 1 := by omega
  change delta ray (2^h) s = xor (delta ray (2^h - 1) s) (delta ray (2^h - 1) (s + 1))
  exact (congrArg (fun n => delta ray n s) order).trans rfl

private theorem xor_test (a b e : Bool) :
    (b ≠ a) ↔ xor a (xor e b) ≠ e := by
  cases a <;> cases b <;> cases e <;> decide

/-- A true lag-p center mismatch is equivalent to a disagreement between
the two same-order reports and one initial left-edge bit. -/
theorem lag_iff (t p h : ℕ) (lower : 2^h ≤ t) (upper : t < 2 * 2^h) :
    (Rule30.centerColumn (t + p) ≠ Rule30.centerColumn t) ↔
      xor (report t h) (report (t + p) h) ≠ correction t p h := by
  rw [read_center t h lower upper, endpoints (t + p) h (by omega)]
  exact xor_test _ _ _

theorem correction_interior (t p h : ℕ) (inside : t + p < 2 * 2^h)
    (lower : 2^h ≤ t) : correction t p h = false :=
  W51.Rule30Strip.left_exterior _ _ (by omega)

/-- If the second age reaches the next dyadic block, the correction lies
among the first p genuine west-edge diagonals. -/
theorem correction_strip (t p h : ℕ) (upper : t < 2 * 2^h)
    (crossed : 2 * 2^h ≤ t + p) :
    t + p - 2 * 2^h < p ∧ correction t p h =
      W51.WestClockPivots.singleton 0 0 (t + p - 2^h) (t + p - 2 * 2^h) := by
  constructor
  · omega
  · unfold correction W51.WestClockPivots.singleton
    rw [Nat.zero_add]
    congr 1
    omega

/-- Exactly at the boundary of the two blocks, this is the black left edge. -/
theorem correction_boundary (t p h : ℕ) (edge : t + p = 2 * 2^h) :
    correction t p h = true := by
  rw [correction, show t + p - 2^h = 2^h by omega]
  exact W51.Rule30Strip.left_edge _

private theorem band (t : ℕ) (positive : 0 < t) :
    ∃ h : ℕ, 2^h ≤ t ∧ t < 2 * 2^h := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases z : t = 0
    · subst t
      exact ⟨0, by decide, by decide⟩
    obtain ⟨h, lo, hi⟩ := ih (by omega)
    by_cases keep : t + 1 < 2 * 2^h
    · exact ⟨h, by omega, keep⟩
    refine ⟨h + 1, ?_, ?_⟩ <;> rw [Nat.pow_succ] <;> omega

/-- The full arbitrary-onset, arbitrary-period root in terms of the
same-order tests. Each candidate t uses one dyadic block and one
left-edge correction regardless of the lag. -/
theorem root_iff_dyadic_lag :
    (type_of% @Rule30.centerColumn_not_eventually_periodic) ↔
      ∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ t h : ℕ, N ≤ t ∧ 2^h ≤ t ∧ t < 2 * 2^h ∧
        xor (report t h) (report (t + p) h) ≠ correction t p h := by
  constructor
  · intro root p hp N
    have mismatch : ∃ t : ℕ, max 1 N ≤ t ∧ Rule30.centerColumn (t + p) ≠
        Rule30.centerColumn t := by
      by_contra! absent
      exact root ⟨p, hp, max 1 N, absent⟩
    obtain ⟨t, late, bad⟩ := mismatch
    obtain ⟨h, lo, hi⟩ := band t (by omega)
    exact ⟨t, h, by omega, lo, hi, (lag_iff t p h lo hi).mp bad⟩
  · rintro witnesses ⟨p, hp, N, clock⟩
    obtain ⟨t, h, late, lo, hi, bad⟩ := witnesses p hp N
    exact (lag_iff t p h lo hi).mpr bad (clock t late)

end W51.WestEdgeReadout
