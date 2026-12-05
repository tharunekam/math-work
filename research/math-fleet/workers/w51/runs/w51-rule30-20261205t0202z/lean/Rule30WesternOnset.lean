import Rule30WesternOrbit

/-!
# How the western transient changes when another arrival age is observed

If the least record period doubles, its first cyclic observer stays at the
same distance. If the period stays fixed, the first cyclic observer can
move outward by at most one less than the period.
-/

namespace W51.WesternOnset

open W51.WesternSeparation W51.WesternReturnTime W51.WesternOrbit

private theorem at_onset (R : ℕ) : Prefix (onset R) (onset R+period R) R := by
  apply (collisions _ _ _).mpr
  exact Or.inr ⟨Nat.le_refl _,by omega,Nat.left_modEq_add_iff.mpr dvd_rfl⟩

private theorem lower {R d p : ℕ} (positive : 0<p) (h : Prefix d (d+p) R) :
    onset R ≤ d := by
  rcases (collisions _ _ _).mp h with equal | both
  · omega
  · exact both.1

private theorem append {d e R : ℕ} (low : Prefix d e R)
    (last : trace d (R+1)=trace e (R+1)) : Prefix d e (R+1) := by
  intro r hr
  by_cases earlier : r≤R
  · exact low r earlier
  · simpa only [show r=R+1 by omega] using last

/-- Extending a finite record never decreases its transient, and moves the
first cyclic observer by at most one less than its preceding period. -/
theorem step_bounds (R : ℕ) :
    onset R ≤ onset (R+1) ∧ onset (R+1) ≤ onset R+(period R-1) := by
  let D := onset R
  let p := period R
  have hp : 0<p := (bounds R).1
  have small : Prefix D (D+p) R := at_onset R
  constructor
  · exact lower (bounds (R+1)).1 (fun r hr => at_onset (R+1) r (by omega))
  · let e := D+(p-1)
    apply lower (d:=e) (p:=2*p) (by omega)
    have onceMore := farther small p
    have twice : Prefix D (D+2*p) R := by
      intro r hr
      rw [show D+2*p=D+p+p by omega]
      exact (small r hr).trans (onceMore r hr)
    have shifted := farther twice (p-1)
    have earlierWindow : Prefix e (e+2*p) R := by
      rwa [show D+2*p+(p-1)=e+2*p by dsimp [e]; omega] at shifted
    have fixed := triangle D (D+p) R small
    have cycle : Agree (D+R) ((D+R)+p) R := by
      rwa [show D+p+R=D+R+p by omega] at fixed
    have top := doubled_cycle cycle (R+1) (Nat.le_refl _)
    apply append earlierWindow
    rw [chart,chart]
    rw [show e+(R+1)=D+R+p by dsimp [e]; omega,
      show e+2*p+(R+1)=D+R+p+2*p by dsimp [e]; omega]
    exact top

/-- At a period doubling the first cyclic observer never moves. -/
theorem stable_at_doubling (R : ℕ) (doubles : period (R+1)=2*period R) :
    onset (R+1)=onset R := by
  let D := onset R
  let p := period R
  have hp : 0<p := (bounds R).1
  have noShort (d : ℕ) (h : Prefix d (d+p) (R+1)) : False := by
    have smaller : R+1<cutoff p hp :=
      (cutoff_gt_iff _ _ hp).mpr ((matching_iff_return _ _).mp ⟨d,h⟩)
    have divides := (cutoff_iff_dvd (R+1) p hp).mp smaller
    have bound := Nat.le_of_dvd hp divides
    change period (R+1)=2*p at doubles
    omega
  have low : Prefix D (D+p) R := at_onset R
  have next := farther low p
  let a := trace D (R+1)
  let b := trace (D+p) (R+1)
  let c := trace (D+p+p) (R+1)
  have ne_ab : a≠b := fun h => noShort D (append low h)
  have ne_bc : b≠c := fun h => noShort (D+p) (append next h)
  have alternating : ∀ u v w : Bool, u≠v → v≠w → u=w := by decide
  have ac : a=c := alternating a b c ne_ab ne_bc
  have jump : Prefix D (D+2*p) (R+1) := by
    rw [show D+2*p=D+p+p by omega]
    exact append (fun r hr => (low r hr).trans (next r hr)) ac
  exact Nat.le_antisymm (lower (by omega : 0<2*p) jump) (step_bounds R).1

/-- Once the shorter record is cyclic, testing the single new age is enough
to tell whether its old period survives at this observer. -/
theorem new_reading (R d : ℕ) (past : onset R≤d) :
    trace d (R+1)=trace (d+period R) (R+1) ↔
      period (R+1)=period R ∧ onset (R+1)≤d := by
  let D := onset R
  let p := period R
  have hp : 0<p := (bounds R).1
  have old : Prefix d (d+p) R := by
    apply (collisions _ _ _).mpr
    exact Or.inr ⟨past,by change D≤d at past; omega,Nat.left_modEq_add_iff.mpr dvd_rfl⟩
  constructor
  · intro same
    have both : Prefix d (d+p) (R+1) := append old same
    have cyclic := lower hp both
    have divides := (cutoff_iff_dvd (R+1) p hp).mp
      ((cutoff_gt_iff p (R+1) hp).mpr ((matching_iff_return p (R+1)).mp ⟨d,both⟩))
    rcases next_period R with fixed | doubled
    · exact ⟨fixed,cyclic⟩
    · have le := Nat.le_of_dvd hp divides
      change period (R+1)=2*p at doubled
      omega
  · rintro ⟨fixed,late⟩
    have dvd : period (R+1) ∣ p := by rw [fixed]; exact dvd_rfl
    have both := (collisions (R+1) d (d+p)).mpr
      (Or.inr ⟨late,by omega,Nat.left_modEq_add_iff.mpr dvd⟩)
    exact both (R+1) (Nat.le_refl _)

/-- Whether the least period doubles is decided by two physical observations
at the new age, with their distances specified entirely by the shorter record. -/
theorem doubling_test (R : ℕ) :
    let d := onset R+(period R-1)
    period (R+1)=2*period R ↔ trace d (R+1)≠trace (d+period R) (R+1) := by
  let d := onset R+(period R-1)
  have hp := (bounds R).1
  have old : onset R≤d := by dsimp [d]; omega
  have new : onset (R+1)≤d := (step_bounds R).2
  have test := new_reading R d old
  change period (R+1)=2*period R ↔ trace d (R+1)≠trace (d+period R) (R+1)
  constructor
  · intro doubled equal
    have same := (test.mp equal).1
    omega
  · intro different
    rcases next_period R with same | doubled
    · exact (different (test.mpr ⟨same,new⟩)).elim
    · exact doubled

end W51.WesternOnset
