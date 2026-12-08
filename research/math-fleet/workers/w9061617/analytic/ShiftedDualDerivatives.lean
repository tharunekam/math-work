import ShiftedLogDual

/-!
All derivatives of the explicit shifted-log B-dual have a fixed sign and
uniform two-sided magnitude on its dyadic frequency interval. Positive
weights encode differentiation of v^(-p) (4+a v)^(-q) without expanding
higher derivatives into separate rational formulas.
-/

namespace Fleet687.ClassicalPairs
open Filter Set Topology

noncomputable def dualWeight : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, p, q, a, v => v^(-p) * (4+a*v)^(-q)
  | m+1, p, q, a, v => p*dualWeight m (p+1) q a v + a*q*dualWeight m p (q+1) a v

private theorem dualWeight_hasDerivAt (m : ℕ) (p q : ℝ) {a v : ℝ} (ha : 0 ≤ a) (hv : 0<v) :
    HasDerivAt (dualWeight m p q a) (-dualWeight (m+1) p q a v) v := by
  induction m generalizing p q with
  | zero =>
    have hs : 0 < 4+a*v := by positivity
    have pow1 := Real.hasDerivAt_rpow_const (p := -p) (Or.inl hv.ne')
    have linear : HasDerivAt (fun w : ℝ ↦ 4+a*w) a v := by
      simpa using ((hasDerivAt_id v).const_mul a).const_add 4
    have pow2 := linear.rpow_const (p := -q) (Or.inl hs.ne')
    convert pow1.mul pow2 using 1 <;>
      simp only [dualWeight, show -(p+1) = -p-1 by ring, show -(q+1) = -q-1 by ring] <;> ring
  | succ m ih =>
    have d := ((ih (p+1) q).const_mul p).add ((ih p (q+1)).const_mul (a*q))
    convert d using 1 <;> simp only [dualWeight] <;> ring

private theorem curvature_weight {h v : ℝ} (hv : 0<v) :
    1/(v^2*Real.sqrt (h^2+4/v)) = dualWeight 0 (3/2) (1/2) (h^2) v := by
  have hs : 0 < 4+h^2*v := by positivity
  have root := Real.sqrt_pos.2 hv
  have three : v^((3:ℝ)/2) = v*Real.sqrt v := by
    rw [show (3:ℝ)/2=1+1/2 by norm_num, Real.rpow_add hv, Real.rpow_one, ←Real.sqrt_eq_rpow]
  have arg : h^2+4/v=(4+h^2*v)/v := by field_simp [hv.ne'] <;> ring
  have denom : v^2*Real.sqrt (h^2+4/v) = v*Real.sqrt v*Real.sqrt (4+h^2*v) := by
    rw [arg, Real.sqrt_div hs.le v]
    calc
      _ = (v*(Real.sqrt v)^2)*(Real.sqrt (4+h^2*v)/Real.sqrt v) := by rw [Real.sq_sqrt hv.le]; ring
      _ = _ := by field_simp [root.ne'] <;> ring
  rw [denom]
  simp only [dualWeight, Real.rpow_neg hv.le, Real.rpow_neg hs.le, three, ← Real.sqrt_eq_rpow]
  field_simp [hv.ne',root.ne',(Real.sqrt_pos.2 hs).ne'] <;> ring

theorem shiftedLegendre_iteratedDeriv (m : ℕ) {h v : ℝ} (hh : 0<h) (hv : 0<v) :
    iteratedDeriv (m+2) (shiftedLegendre h) v =
      (-1:ℝ)^m * dualWeight m (3/2) (1/2) (h^2) v := by
  induction m generalizing v with
  | zero =>
    rw [show 0+2=1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    simpa using (shiftedLegendre_curvature hh hv).deriv.trans (curvature_weight (h:=h) hv)
  | succ m ih =>
    rw [show m+1+2=(m+2)+1 by omega, iteratedDeriv_succ]
    have localEq : iteratedDeriv (m+2) (shiftedLegendre h) =ᶠ[nhds v]
        (fun w ↦ (-1:ℝ)^m * dualWeight m (3/2) (1/2) (h^2) w) := by
      filter_upwards [Ioi_mem_nhds hv] with w hw
      exact ih hw
    have d := ((dualWeight_hasDerivAt m (3/2) (1/2) (sq_nonneg h) hv).const_mul
      ((-1:ℝ)^m)).congr_of_eventuallyEq localEq
    rw [d.deriv, pow_succ]
    ring

private theorem dualWeight_bounds (m : ℕ) {p q : ℝ} (hp : 0<p) (hq : 0<q) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ a v : ℝ, 0 ≤ a → a ≤ 1 → 1/6 ≤ v → v ≤ 1 →
      c ≤ dualWeight m p q a v ∧ dualWeight m p q a v ≤ C := by
  induction m generalizing p q with
  | zero =>
    refine ⟨(5:ℝ)^(-q), (1/6:ℝ)^(-p), by positivity, by positivity, ?_⟩
    intro a v ha ha1 hv hv1
    have vp : 0<v := by linarith
    have sp : 0<4+a*v := by positivity
    have sv : 4+a*v ≤ 5 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) vp.le]
    have vlow := Real.one_le_rpow_of_pos_of_le_one_of_nonpos vp hv1 (neg_nonpos.mpr hp.le)
    have slow := Real.rpow_le_rpow_of_nonpos sp sv (neg_nonpos.mpr hq.le)
    have vhigh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1/6) hv (neg_nonpos.mpr hp.le)
    have shigh := Real.rpow_le_one_of_one_le_of_nonpos (show 1 ≤ 4+a*v by linarith [mul_nonneg ha vp.le]) (neg_nonpos.mpr hq.le)
    constructor
    · simpa only [dualWeight,one_mul] using mul_le_mul vlow slow (by positivity) (by positivity)
    · simpa only [dualWeight,mul_one] using mul_le_mul vhigh shigh (by positivity) (by positivity)
  | succ m ih =>
    obtain ⟨c,C,hc,hC,left⟩ := ih (p:=p+1) (q:=q) (by linarith) hq
    obtain ⟨d,D,hd,hD,right⟩ := ih (p:=p) (q:=q+1) hp (by linarith)
    refine ⟨p*c,p*C+q*D,by positivity,by positivity,?_⟩
    intro a v ha ha1 hv hv1
    have l := left a v ha ha1 hv hv1
    have r := right a v ha ha1 hv hv1
    have pos := (hd.trans_le r.1).le
    have aq : a*q ≤ q := by nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hq.le]
    constructor
    · exact (mul_le_mul_of_nonneg_left l.1 hp.le).trans
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hq.le) pos))
    · exact add_le_add (mul_le_mul_of_nonneg_left l.2 hp.le) (mul_le_mul aq r.2 pos hq.le)

theorem shiftedLegendre_dyadic_bounds (m : ℕ) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ h v : ℝ, 0<h → h ≤ 1 → 1/6 ≤ v → v ≤ 1 →
      c ≤ |iteratedDeriv (m+2) (shiftedLegendre h) v| ∧
      |iteratedDeriv (m+2) (shiftedLegendre h) v| ≤ C := by
  obtain ⟨c,C,hc,hC,bounds⟩ := dualWeight_bounds m (by norm_num : (0:ℝ)<3/2)
    (by norm_num : (0:ℝ)<1/2)
  refine ⟨c,C,hc,hC,?_⟩
  intro h v hh hh1 hv hv1
  have h2 : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh1)]
  have b := bounds (h^2) v (sq_nonneg h) h2 hv hv1
  rw [shiftedLegendre_iteratedDeriv m hh (by linarith), abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (hc.trans_le b.1).le]
  exact b

#print axioms shiftedLegendre_dyadic_bounds
end Fleet687.ClassicalPairs
