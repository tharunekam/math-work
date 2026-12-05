import Rule30WesternReturnTime
import Rule30WesternRecordStructure

/-!
# The exact orbit of each finite western arrival record

Each width has a least returning spacing and a unique first cyclic observer.
The prefix records before it are distinct. On and after it, two records
agree exactly when their observer distances are congruent modulo the least
spacing. The sharp mismatch depths determine all the admissible spacings.
-/

namespace W51.WesternOrbit

open W51.WesternSeparation W51.WesternReturnTime W51.WesternRecordStructure

private def returns (R p : ℕ) : Prop := 0<p ∧ ∃ d, Prefix d (d+p) R

private theorem dyadic_return (R : ℕ) : returns R (2^R) := by
  have deeper (k : ℕ) : k < cutoff (2^k) (Nat.two_pow_pos k) := by
    induction k with
    | zero =>
      apply (cutoff_gt_iff (2^0) 0 (Nat.two_pow_pos 0)).mpr
      refine ⟨0, ?_⟩
      intro j hj
      obtain rfl : j=0 := by omega
      rw [W51.FrozenCorrection.west_zero,W51.FrozenCorrection.west_zero]
    | succ k ih =>
      have next := cutoff_double_strict (2^k) (Nat.two_pow_pos k)
      have transport {a b : ℕ} (ha : 0<a) (hb : 0<b) (e : a=b) : cutoff a ha=cutoff b hb := by
        subst b
        rfl
      have h := transport (show 0<2*2^k by positivity) (Nat.two_pow_pos (k+1))
        (show 2*2^k=2^(k+1) by rw [Nat.pow_succ,Nat.mul_comm])
      omega
  exact ⟨Nat.two_pow_pos _, (matching_iff_return _ _).mpr
    ((cutoff_gt_iff _ _ (Nat.two_pow_pos _)).mp (deeper R))⟩

private theorem some_period (R : ℕ) : ∃ p, returns R p := ⟨2^R,dyadic_return R⟩

/-- Least positive spacing at which the width-R arrival record ever repeats. -/
noncomputable def period (R : ℕ) : ℕ := by
  classical
  exact Nat.find (some_period R)

private theorem returned (R : ℕ) : returns R (period R) := by
  classical
  exact Nat.find_spec (some_period R)

/-- First western distance at which the width-R word lies on its final cycle. -/
noncomputable def onset (R : ℕ) : ℕ := by
  classical
  exact Nat.find (returned R).2

private theorem on_cycle (R : ℕ) : Prefix (onset R) (onset R+period R) R := by
  classical
  exact Nat.find_spec (returned R).2

private theorem start_iff (R d : ℕ) : Prefix d (d+period R) R ↔ onset R≤d := by
  classical
  constructor
  · intro h
    exact Nat.find_min' (returned R).2 h
  · intro h
    have moved := farther (on_cycle R) (d-onset R)
    rwa [show onset R+(d-onset R)=d by omega,
      show onset R+period R+(d-onset R)=d+period R by omega] at moved

/-- Both the transient and the least positive period are bounded explicitly. -/
theorem bounds (R : ℕ) : 0<period R ∧ period R≤2^R ∧ onset R≤R*(period R-1) := by
  classical
  exact ⟨(returned R).1, Nat.find_min' (some_period R) (dyadic_return R),
    (start_iff R _).mp ((bounded_prefix _ R (returned R).1).mp (returned R).2)⟩

/-- This describes equality of finite arrival records for every pair of western sites,
including all transient records and all pairs straddling the onset of the cycle. -/
theorem collisions (R d e : ℕ) :
    Prefix d e R ↔ d=e ∨ onset R≤d ∧ onset R≤e ∧ d ≡ e [MOD period R] := by
  classical
  let D := onset R
  let P := period R
  have apart (i j : Fin P) (same : Prefix (D+i.val) (D+j.val) R) : i=j := by
    have forbid {a b : Fin P} (lower : a.val<b.val) (h : Prefix (D+a.val) (D+b.val) R) : False := by
      let q := b.val-a.val
      have qpos : 0<q := by dsimp [q]; omega
      have qret : returns R q := by
        refine ⟨qpos,D+a.val, ?_⟩
        rwa [show D+a.val+q=D+b.val by dsimp [q]; omega]
      have min : P≤q := Nat.find_min' (some_period R) qret
      have limit := b.isLt
      dsimp [q] at min
      omega
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt | eq | gt
    · exact (forbid lt same).elim
    · exact eq
    · exact (forbid gt (fun r hr => (same r hr).symm)).elim
  have orbit_shape := structure_of_onset D P R (returned R).1 (start_iff R) apart d e
  change Prefix d e R ↔ d=e ∨ D≤d ∧ D≤e ∧ d ≡ e [MOD P]
  rw [orbit_shape]
  constructor
  · rintro (eq | ⟨hd,he,congr⟩)
    · exact Or.inl eq
    · have mod : d-D ≡ e-D [MOD P] := congr
      have extended := Nat.ModEq.add_left D mod
      exact Or.inr ⟨hd,he,by simpa only [show D+(d-D)=d by omega,show D+(e-D)=e by omega] using extended⟩
  · rintro (eq | ⟨hd,he,congr⟩)
    · exact Or.inl eq
    · have restored : D+(d-D) ≡ D+(e-D) [MOD P] := by
        simpa only [show D+(d-D)=d by omega,show D+(e-D)=e by omega] using congr
      exact Or.inr ⟨hd,he,Nat.ModEq.add_left_cancel' D restored⟩

/-- Testing whether a positive spacing returns is the same as testing
divisibility by the exact least record period. -/
theorem cutoff_iff_dvd (R p : ℕ) (positive : 0<p) :
    R < cutoff p positive ↔ period R ∣ p := by
  rw [cutoff_gt_iff,← matching_iff_return]
  constructor
  · rintro ⟨d,h⟩
    rcases (collisions R d (d+p)).mp h with equal | ⟨_,_,mod⟩
    · omega
    · exact Nat.left_modEq_add_iff.mp mod
  · intro dvd
    refine ⟨onset R,(collisions _ _ _).mpr (Or.inr ⟨Nat.le_refl _,by omega,?_⟩)⟩
    exact Nat.left_modEq_add_iff.mpr dvd

/-- The eventual least period of each finite western arrival record divides 2^R. -/
theorem period_dvd_dyadic (R : ℕ) : period R ∣ 2^R := by
  apply (cutoff_iff_dvd R (2^R) (Nat.two_pow_pos R)).mp
  exact (cutoff_gt_iff _ _ (Nat.two_pow_pos _)).mpr
    ((matching_iff_return _ _).mp (dyadic_return R).2)

/-- One new observed age either preserves or doubles the exact least period. -/
theorem next_period (R : ℕ) :
    period (R+1)=period R ∨ period (R+1)=2*period R := by
  let p := period R
  let q := period (R+1)
  have hp : 0<p := (returned R).1
  have hq : 0<q := (returned (R+1)).1
  have below : p ∣ q := by
    apply (cutoff_iff_dvd R q hq).mp
    apply (cutoff_gt_iff q R hq).mpr
    obtain ⟨t,h⟩ := (matching_iff_return q (R+1)).mp (returned (R+1)).2
    exact ⟨t, fun j hj => h j (by omega)⟩
  have above : q ∣ 2*p := by
    apply (cutoff_iff_dvd (R+1) (2*p) (by omega)).mp
    apply (cutoff_gt_iff (2*p) (R+1) (by omega)).mpr
    obtain ⟨t,h⟩ := (matching_iff_return p R).mp (returned R).2
    exact extend_return h
  have upper : q ≤ 2*p := Nat.le_of_dvd (by omega) above
  obtain ⟨k,h⟩ := below
  change q=p ∨ q=2*p
  by_cases one : k=1
  · exact Or.inl (by simpa only [one,Nat.mul_one] using h)
  by_cases two : k=2
  · exact Or.inr (by simpa only [two,Nat.mul_comm p 2] using h)
  have kpos : 0<k := by
    by_contra! nonpos
    have zero : k=0 := by omega
    simp [zero] at h
    omega
  have large := Nat.mul_le_mul_left p (show 3≤k by omega)
  rw [← h] at large
  omega

/-- A new observed age doubles the period exactly when that age is the
first unreachable return depth for the preceding period. -/
theorem doubling_frontier (R : ℕ) :
    period (R+1)=2*period R ↔ R+1=cutoff (period R) (bounds R).1 := by
  let p := period R
  have hp : 0<p := (returned R).1
  have prior : R<cutoff p hp := (cutoff_iff_dvd R p hp).mpr dvd_rfl
  change period (R+1)=2*p ↔ R+1=cutoff p hp
  constructor
  · intro double
    by_contra different
    have still : R+1<cutoff p hp := by omega
    have divides := (cutoff_iff_dvd (R+1) p hp).mp still
    have lower := Nat.le_of_dvd hp divides
    omega
  · intro frontier
    rcases next_period R with equal | double
    · have divides : period (R+1) ∣ p := by rw [equal]
      have still := (cutoff_iff_dvd (R+1) p hp).mpr divides
      omega
    · exact double

/-- The first onset+period observers represent every possible width-R
record exactly once. -/
theorem exact_representatives (R d : ℕ) :
    ∃! i : Fin (onset R+period R), Prefix i.val d R := by
  let D := onset R
  let P := period R
  have hp : 0<P := (bounds R).1
  have distinct {a b : Fin (D+P)} (h : Prefix a.val b.val R) : a=b := by
    apply Fin.ext
    rcases (collisions R a.val b.val).mp h with eq | ⟨ha,hb,congr⟩
    · exact eq
    · have shifted : D+(a.val-D) ≡ D+(b.val-D) [MOD P] := by
        simpa only [show D+(a.val-D)=a.val by change D≤a.val at ha; omega,
          show D+(b.val-D)=b.val by change D≤b.val at hb; omega] using congr
      have same := (Nat.ModEq.add_left_cancel' D shifted).eq_of_lt_of_lt
        (show a.val-D<P by have := a.isLt; omega) (show b.val-D<P by have := b.isLt; omega)
      change D≤a.val at ha
      change D≤b.val at hb
      omega
  obtain ⟨i,hi⟩ : ∃ i : Fin (D+P), Prefix i.val d R := by
    by_cases early : d<D
    · exact ⟨⟨d,by omega⟩, fun _ _ => rfl⟩
    · have ge : D≤d := by omega
      have less := Nat.mod_lt (d-D) hp
      let i : Fin (D+P) := ⟨D+(d-D)%P, by omega⟩
      have same := Nat.ModEq.add_left D (Nat.mod_modEq (d-D) P)
      refine ⟨i,(collisions _ _ _).mpr (Or.inr ⟨?_,ge,?_⟩)⟩
      · change D≤D+(d-D)%P
        omega
      · simpa only [show D+(d-D)=d by omega] using same
  refine ⟨i,hi,?_⟩
  intro j hj
  exact distinct (fun r hr => (hj r hr).trans (hi r hr).symm)

end W51.WesternOrbit
