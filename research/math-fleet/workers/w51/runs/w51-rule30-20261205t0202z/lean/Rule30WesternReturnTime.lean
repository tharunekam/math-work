import Rule30WesternSeparation

/-!
# A bounded test for western first-arrival coincidences

A window of depth R that ever repeats after p updates already repeats at
time R*p. Consequently every achievable first-arrival prefix through age R
occurs by western distance R*(p-1).

The per-diagonal binary argument follows the period-doubling mechanism of
`Rule30Diagonals.transducer_periodic` in the sponsor's Rule30PrizeKit.
That result bounds the onset of the doubled period. Here a later return
at the original period can be pulled back along the doubled cycle.
-/

namespace W51.WesternReturnTime

open W51.WesternSeparation W51.FrozenCorrection

private theorem append {a b R : ℕ} (inner : Agree a b R)
    (edge : west (R+1) a = west (R+1) b) : Agree a b (R+1) := by
  intro j hj
  by_cases h : j ≤ R
  · exact inner j h
  · simpa only [show j=R+1 by omega] using edge

private theorem twice {v p R : ℕ} (h : Agree v (v+p) R) : Agree v (v+2*p) R := by
  have shifted := steps h p
  intro j hj
  rw [show v+2*p = v+p+p by omega]
  exact (h j hj).trans (shifted j hj)

/-- Once the smaller prefix repeats, one more p-step suffices to put its
binary extension on a 2p-cycle, whatever its three successive bits are. -/
theorem doubled_cycle {t p R : ℕ} (h : Agree t (t+p) R) :
    Agree (t+p) (t+p+2*p) (R+1) := by
  have next := steps h p
  let a := west (R+1) t
  let b := west (R+1) (t+p)
  let c := west (R+1) (t+p+p)
  by_cases ab : a=b
  · exact twice (steps (append h ab) p)
  by_cases bc : b=c
  · exact twice (append next bc)
  have alternating : ∀ u v w : Bool, u≠v → v≠w → u=w := by decide
  have ac : a=c := alternating a b c ab bc
  have jump : Agree t (t+2*p) (R+1) := by
    rw [show t+2*p=t+p+p by omega]
    exact append (fun j hj => (h j hj).trans (next j hj)) ac
  simpa only [show t+2*p+p=t+p+2*p by omega] using steps jump p

private theorem iterate {t q R : ℕ} (cycle : Agree t (t+q) R) (k : ℕ) :
    Agree t (t+k*q) R := by
  induction k with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using
      (show Agree t t R from fun _ _ => rfl)
  | succ k ih =>
    have jump := steps cycle (k*q)
    rw [Nat.succ_mul, ← Nat.add_assoc]
    intro j hj
    exact (ih j hj).trans (by simpa only [Nat.add_right_comm t q (k*q)] using jump j hj)

-- A periodic orbit repeats any eventual period starting with its first state.
private theorem recover {t p q R : ℕ} (positive : 0<q) (cycle : Agree t (t+q) R)
    {s : ℕ} (later : Agree s (s+p) R) : Agree t (t+p) R := by
  let n := s*q
  have enough : s ≤ n := Nat.le_mul_of_pos_right s positive
  have whole := iterate cycle s
  have endpt := steps whole p
  have middle := steps later (t+n-s)
  intro j hj
  calc
    west j t = west j (t+n) := whole j hj
    _ = west j ((t+n)+p) := by
      simpa only [show s+(t+n-s)=t+n by omega,
        show (s+p)+(t+n-s)=(t+n)+p by omega] using middle j hj
    _ = west j (t+p) := (endpt j hj).symm

/-- A complete decision for whether a finite western row ever returns after p
ticks needs only the two rows at times R*p and R*p+p. -/
theorem bounded_return (p R : ℕ) (positive : 0<p) :
    (∃ t, Agree t (t+p) R) ↔ Agree (R*p) (R*p+p) R := by
  refine ⟨?_, fun h => ⟨R*p,h⟩⟩
  induction R with
  | zero =>
    intro _ j hj
    obtain rfl : j=0 := by omega
    rw [west_zero,west_zero]
  | succ R ih =>
    rintro ⟨t,later⟩
    have low : Agree (R*p) (R*p+p) R :=
      ih ⟨t,fun j hj => later j (by omega)⟩
    simpa only [Nat.succ_mul] using
      recover (q:=2*p) (by omega) (doubled_cycle low) later

/-- The sharp eventual first-disagreement depth has a finite test that
uses time linear in the tested depth and the candidate spacing. -/
theorem cutoff_test (p R : ℕ) (positive : 0<p) :
    R < cutoff p positive ↔ Agree (R*p) (R*p+p) R :=
  (cutoff_gt_iff p R positive).trans (bounded_return p R positive)

/-- Every achievable western arrival prefix through age R already occurs
at distance R*(p-1). -/
theorem bounded_prefix (p R : ℕ) (positive : 0<p) :
    (∃ d, Prefix d (d+p) R) ↔ Prefix (R*(p-1)) (R*(p-1)+p) R := by
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  intro found r hr
  have small : ∃ d, Prefix d (d+p) r :=
    found.elim (fun d h => ⟨d,fun j hj => h j (by omega)⟩)
  have row := (bounded_return p r positive).mp ((matching_iff_return p r).mp small)
  let d := R*(p-1)
  have enough : r*p ≤ d+r := by
    have h := Nat.mul_le_mul_right (p-1) hr
    change r*p ≤ R*(p-1)+r
    have expand : r*p = r*(p-1)+r := calc
      r*p = r*((p-1)+1) := congrArg (fun n => r*n) (by omega)
      _ = r*(p-1)+r := Nat.mul_succ r (p-1)
    rw [expand]
    omega
  have moved := steps row (d+r-r*p) r (Nat.le_refl _)
  simpa only [chart,show r*p+(d+r-r*p)=d+r by omega,
    show r*p+p+(d+r-r*p)=d+p+r by omega] using moved

/-- The eventual first discrepancy occurs at its sharp age for every
starting distance at least (cutoff-1)*(p-1). -/
theorem exact_after (p : ℕ) (positive : 0<p) (d : ℕ)
    (late : (cutoff p positive-1)*(p-1) ≤ d) :
    ∀ r ≤ cutoff p positive, (trace d r = trace (d+p) r ↔ r<cutoff p positive) := by
  let c := cutoff p positive
  have nonzero : 0<c := by
    apply (cutoff_gt_iff p 0 positive).mpr
    refine ⟨0, ?_⟩
    intro j hj
    obtain rfl : j=0 := by omega
    rw [west_zero,west_zero]
  have returns := (cutoff_gt_iff p (c-1) positive).mp (by change c-1<c; omega)
  have beginAt := (bounded_prefix p (c-1) positive).mp
    ((matching_iff_return p (c-1)).mpr returns)
  let b := (c-1)*(p-1)
  change b ≤ d at late
  have shifted := farther beginAt (d-b)
  have before : Prefix d (d+p) (c-1) := by
    change Prefix (b+(d-b)) (b+p+(d-b)) (c-1) at shifted
    rwa [show b+(d-b)=d by omega,show b+p+(d-b)=d+p by omega] at shifted
  intro r hr
  change r ≤ c at hr
  change trace d r = trace (d+p) r ↔ r<c
  by_cases small : r<c
  · exact iff_of_true (before r (by omega)) small
  · obtain rfl : r=c := by omega
    refine ⟨fun equal => ?_,fun h => (Nat.lt_irrefl _ h).elim⟩
    apply (cutoff_gt_iff p c positive).mpr
    apply (matching_iff_return p c).mp
    exact ⟨d,fun j hj => by
      by_cases h : j<c
      · exact before j (by omega)
      · simpa only [show j=c by omega] using equal⟩

end W51.WesternReturnTime
