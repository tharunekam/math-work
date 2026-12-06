import W51InitialValuation
import W51ForcedWordReduction

/-! At a black phase of the prescribed driver, avoiding the R2 witness
determines its entire next black run. For initial western state n the
only possible length is 1+v₂(3n+2). This uses W51.InitialValuation's
constant-black stripe comparison up to the first white driving tick. -/
namespace W51.ForcedRunClock

open W51.ForcedPacked W51.InitialValuation W51.ForcedWordReduction

def Exact (y d : Nat) : Prop := 2^d ∣ y ∧ ¬2^(d+1) ∣ y

def Run (w : Nat → Bool) (A d : Nat) : Prop :=
  (∀ j, j≤d → w (A+j)=true) ∧ w (A+d+1)=false

def Hit (w : Nat → Bool) (seed t : Nat) : Prop :=
  w t=true ∧ cells w seed t 0=w (t+1)

theorem exact_order_exists (y : Nat) (positive : 0<y) : ∃ d, Exact y d := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases even : 2∣y
    · obtain ⟨v,eq⟩ := even
      obtain ⟨d,low,high⟩ := ih v (by omega) (by omega)
      refine ⟨d+1,?_,?_⟩
      · rw [Nat.pow_succ',eq,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
        exact low
      · rw [Nat.pow_succ' 2 (d+1),eq,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
        exact high
    · exact ⟨0,Nat.one_dvd _,by simpa using even⟩

theorem follows_black (w : Nat → Bool) (seed A j : Nat)
    (black : ∀ i, i<j → w (A+i)=true) :
    rows w seed (A+j)=rows (fun _ => true) (rows w seed A) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change tick (w (A+j)) (rows w seed (A+j))=tick true (rows (fun _ => true) (rows w seed A) j)
    rw [black j (by omega),ih (fun i hi => black i (by omega))]

private theorem white_before (w : Nat → Bool) (seed A d j : Nat)
    (valuation : Exact (3*rows w seed A+2) d) (small : j<d)
    (black : ∀ i, i<j → w (A+i)=true) : cells w seed (A+j) 0=false := by
  have first := first_change false (rows w seed A) d valuation.1 valuation.2
  change (rows w seed (A+j)).testBit 0=false
  rw [follows_black w seed A j black]
  exact first.1 j small

private theorem black_at (w : Nat → Bool) (seed A d : Nat)
    (valuation : Exact (3*rows w seed A+2) d)
    (black : ∀ i, i<d → w (A+i)=true) : cells w seed (A+d) 0=true := by
  have first := first_change false (rows w seed A) d valuation.1 valuation.2
  change (rows w seed (A+d)).testBit 0=true
  rw [follows_black w seed A d black]
  cases value : (rows (fun _ => true) (rows w seed A) d).testBit 0 with
  | false => exact False.elim (first.2 value)
  | true => rfl

/-- At a black run of length k+1 followed by white, the first witness
is exactly min(d,k) if d≠k. When d=k the complete run avoids witnesses. -/
theorem first_in_run (w : Nat → Bool) (seed A k d : Nat) (shape : Run w A k)
    (valuation : Exact (3*rows w seed A+2) d) :
    (∀ j, j<min d k → ¬Hit w seed (A+j)) ∧
      (d≠k → Hit w seed (A+min d k)) ∧ (d=k → ∀ j, j≤k → ¬Hit w seed (A+j)) := by
  have before (j : Nat) (lt : j<d) (early : j<k) : ¬Hit w seed (A+j) := by
    intro hit
    have west := white_before w seed A d j valuation lt (fun i hi => shape.1 i (by omega))
    have following := shape.1 (j+1) (by omega)
    have clash := hit.2
    rw [west,show A+j+1=A+(j+1) by omega,following] at clash
    cases clash
  refine ⟨fun j small => before j (by omega) (by omega),?_,?_⟩
  · intro diff
    by_cases early : d<k
    · rw [Nat.min_eq_left (by omega)]
      have west := black_at w seed A d valuation (fun i hi => shape.1 i (by omega))
      refine ⟨shape.1 d (by omega),?_⟩
      rw [west,show A+d+1=A+(d+1) by omega,shape.1 (d+1) (by omega)]
    · rw [Nat.min_eq_right (by omega)]
      have west := white_before w seed A d k valuation (by omega) (fun i hi => shape.1 i (by omega))
      exact ⟨shape.1 k (Nat.le_refl _),west.trans shape.2.symm⟩
  · intro same
    subst k
    intro j inside
    by_cases earlier : j<d
    · exact before j earlier earlier
    · have eq : j=d := by omega
      subst j
      have west := black_at w seed A d valuation (fun i hi => shape.1 i (by omega))
      intro hit
      have clash := hit.2
      rw [west,shape.2] at clash
      cases clash

/-- On a trajectory with no physical R2 witness all black-run lengths
are determined by the western integer at their start, even for a driver
with arbitrary, nonperiodic white gaps. -/
theorem forced_duration (w : Nat → Bool) (seed A d : Nat) (on : w A=true)
    (valuation : Exact (3*rows w seed A+2) d) (safe : ∀ t, ¬Hit w seed t) :
    Run w A d := by
  have black (j : Nat) (inside : j≤d) : w (A+j)=true := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      cases j with
      | zero => simpa using on
      | succ j =>
        have old := ih j (by omega) (by omega)
        have west := white_before w seed A d j valuation (by omega)
          (fun i hi => ih i (by omega) (by omega))
        cases next : w (A+(j+1)) with
        | true => rfl
        | false =>
          have same : cells w seed (A+j) 0=w (A+j+1) := by
            rw [west,show A+j+1=A+(j+1) by omega,next]
          exact False.elim (safe (A+j) ⟨old,same⟩)
  refine ⟨black,?_⟩
  have west := black_at w seed A d valuation (fun i hi => black i (by omega))
  cases last : w (A+d+1) with
  | false => rfl
  | true => exact False.elim (safe (A+d) ⟨black d (Nat.le_refl _),west.trans last.symm⟩)

theorem no_hit_iff (w : Nat → Bool) (seed : Nat) :
    (∀ t, ¬Hit w seed t) ↔ ∀ A d, w A=true → Exact (3*rows w seed A+2) d → Run w A d := by
  constructor
  · intro safe A d on exactOrder
    exact forced_duration w seed A d on exactOrder safe
  · intro durations A hit
    obtain ⟨d,valuation⟩ := exact_order_exists (3*rows w seed A+2) (by omega)
    have run := durations A d hit.1 valuation
    have impossible := (first_in_run w seed A d d run valuation).2.2 rfl 0 (Nat.zero_le _)
    exact impossible (by simpa using hit)

/-- The complete conjunction of both upstream R2 hypotheses is
equivalent to finding a black phase with an incorrect predicted duration,
for every positive period, nonzero encoded word, and finite western seed. -/
theorem both_iff_duration_failure : H1 ∧ W51.IsolatedDriver.H2 ↔
    ∀ p z seed : Nat, 0<p → 0<z → z<2^p →
      ∃ A d, digit p z A=true ∧ Exact (3*rows (digit p z) seed A+2) d ∧ ¬Run (digit p z) A d := by
  classical
  rw [both_iff_arithmetic]
  constructor
  · intro all p z seed hp hz fit
    obtain ⟨t,on,read⟩ := (W51.ForcedCompanion.separation_iff _ _).mp (all p z seed hp hz fit)
    apply Classical.byContradiction
    intro no
    have safe := (no_hit_iff (digit p z) seed).mpr (by
      intro A d active valuation
      exact Classical.byContradiction (fun wrong => no ⟨A,d,active,valuation,wrong⟩))
    exact safe t ⟨on,read⟩
  · intro all p z seed hp hz fit
    apply (W51.ForcedCompanion.separation_iff _ _).mpr
    apply Classical.byContradiction
    intro no
    obtain ⟨A,d,on,valuation,bad⟩ := all p z seed hp hz fit
    have safe : ∀ t, ¬Hit (digit p z) seed t := fun t hit => no ⟨t,hit⟩
    exact bad ((no_hit_iff _ _).mp safe A d on valuation)

#print axioms follows_black
#print axioms exact_order_exists
#print axioms first_in_run
#print axioms forced_duration
#print axioms no_hit_iff
#print axioms both_iff_duration_failure
end W51.ForcedRunClock
