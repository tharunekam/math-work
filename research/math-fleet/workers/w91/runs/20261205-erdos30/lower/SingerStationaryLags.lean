import SingerUniformFourier
import SingerWeightedGram

/-! The ten-phase Gram inequality for the actual centered, smoothed cyclic lag laws. -/

open MeasureTheory
open scoped BigOperators

namespace W91.SingerStationaryLags

open W91.SingerCyclicLags W91.SingerSmoothedLags W91.SingerUniformFourier
open W91.SingerWeightedGram

variable {k M : ℕ} [NeZero k] [NeZero M]

/-- Forward distances concatenate as integers as long as the two legs span less
than a full turn around the ordered labels. -/
theorem distance_add {p : ZMod k → ZMod M} (hp : ordered p) (i : ZMod k)
    (a b : ℕ) (hab : a+b < k) :
    distance p i (a+b)=distance p i a+distance p (i+(a:ZMod k)) b := by
  rw [distance_eq_sum_gaps hp i (a+b) hab, Finset.sum_range_add,
    distance_eq_sum_gaps hp i a (by omega),
    distance_eq_sum_gaps hp (i+(a:ZMod k)) b (by omega)]
  simp only [Nat.cast_add, add_assoc]

private noncomputable def angle (p : ZMod k → ZMod M) (t : ℝ) (i : ZMod k)
    (j : ℕ) : ℝ := t*((k:ℝ)/M)*(distance p i j:ℝ)-t*(j:ℝ)

/-- The cosine coefficient centered at the mean j, before adding uniform noise. -/
noncomputable def rawCentered (p : ZMod k → ZMod M) (t : ℝ) (j : ℕ) : ℝ :=
  (1/(k:ℝ))*∑ i : ZMod k, Real.cos (angle p t i j)

private theorem angle_sub {p : ZMod k → ZMod M} (hp : ordered p) (t : ℝ)
    (i : ZMod k) {a b : ℕ} (hle : a ≤ b) (hb : b < k) :
    angle p t i b-angle p t i a=angle p t (i+(a:ZMod k)) (b-a) := by
  have hab : a+(b-a)=b := by omega
  have hd := distance_add hp i a (b-a) (by omega)
  rw [hab] at hd
  have hR : (distance p i b:ℝ)=(distance p i a:ℝ)+(distance p (i+(a:ZMod k)) (b-a):ℝ) := by
    exact_mod_cast hd
  unfold angle
  rw [hR,Nat.cast_sub hle]
  ring

private theorem stationary_ge {p : ZMod k → ZMod M} (hp : ordered p) (t : ℝ)
    {a b : ℕ} (hle : a ≤ b) (hb : b < k) :
    rawCentered p t (b-a)=
      ∑ i : ZMod k, (1/(k:ℝ))*Real.cos (angle p t i b-angle p t i a) := by
  simp_rw [fun i => angle_sub hp t i hle hb]
  rw [← Finset.mul_sum]
  exact congrArg (fun z : ℝ => (1/(k:ℝ))*z)
    ((Equiv.sum_comp (Equiv.addRight (a:ZMod k)) (fun i => Real.cos (angle p t i (b-a)))).symm)

/-- Finite stationarity comes from translating the uniformly chosen start mark.
The reverse orientation has the same cosine by evenness. -/
theorem raw_tenScore_nonneg {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (t : ℝ) : 0 ≤ tenScore (rawCentered p t) := by
  have hk0 : (k:ℝ)≠0 := by exact_mod_cast (NeZero.ne k)
  apply ten_stationary_lags (fun _ : ZMod k => 1/(k:ℝ)) (fun _ => by positivity)
    (fun a (h : Fin 10) => angle p t a h.val) (rawCentered p t)
  · simp [rawCentered,angle,distance,ZMod.card,hk0]
  · intro i j
    have hk' : 10 ≤ k := by omega
    have hi : i.val < k := lt_of_lt_of_le i.isLt hk'
    have hj : j.val < k := lt_of_lt_of_le j.isLt hk'
    rcases le_total j.val i.val with h | h
    · simpa only [Nat.sub_eq_zero_of_le h, Nat.add_zero] using stationary_ge hp t h hi
    · simp only [Nat.sub_eq_zero_of_le h, Nat.zero_add]
      calc
        _ = ∑ a : ZMod k, (1/(k:ℝ))*Real.cos (angle p t a j.val-angle p t a i.val) :=
          stationary_ge hp t h hj
        _ = _ := by
          apply Finset.sum_congr rfl
          intro a _
          have he := Real.cos_neg (angle p t a i.val-angle p t a j.val)
          rw [neg_sub] at he
          exact congrArg (fun z : ℝ => (1/(k:ℝ))*z) he

/-- Nonnegative score for the Fourier coefficients of the actual densities.
Smoothing damps every positive lag by one common sinc factor. -/
theorem smoothed_tenScore_nonneg {p : ZMod k → ZMod M} (hp : ordered p) (hk : 9 < k)
    (t : ℝ) (ht : 0 ≤ t*((k:ℝ)/M)/2) (hπ : t*((k:ℝ)/M)/2 ≤ Real.pi) :
    0 ≤ tenScore (fun j => ∫ x, Real.cos (t*x-t*(j:ℝ))*lagDensity p j x) := by
  have hcoeff (j : ℕ) : (∫ x, Real.cos (t*x-t*(j:ℝ))*lagDensity p j x)=
      Real.sinc (t*((k:ℝ)/M)/2)*rawCentered p t j := by
    simp only [sub_eq_add_neg]
    rw [lag_cosine p j t (-(t*(j:ℝ)))]
    unfold rawCentered angle
    simp only [sub_eq_add_neg, div_eq_mul_inv, one_mul, mul_assoc]
  simp_rw [hcoeff]
  have hB := sinc_damping ht hπ
  exact ten_damped (rawCentered p t) _ hB.1 hB.2 (raw_tenScore_nonneg hp hk t)

end W91.SingerStationaryLags
