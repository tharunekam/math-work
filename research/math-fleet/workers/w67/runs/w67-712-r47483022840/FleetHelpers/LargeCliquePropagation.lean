import FleetHelpers.LargeCliqueLimit

namespace FleetHelpers.LargeCliqueLimit

open Filter FleetHelpers.Erdos712 FleetHelpers.DeficitLimit
open scoped Topology

noncomputable def sidorenkoValue (r k : ℕ) : ℝ :=
  1-(((r-1 : ℕ) : ℝ)/((k-1 : ℕ) : ℝ))^(r-1)

def scaleTop (r : ℕ) : ℝ := ((r-1 : ℕ) : ℝ)^(r-1)

theorem scale_identity {r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) :
    ((k-1 : ℕ) : ℝ)^(r-1)*(1-sidorenkoValue r k) = scaleTop r := by
  have nz : ((k-1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < k-1)).ne'
  unfold sidorenkoValue scaleTop
  rw [sub_sub_cancel,div_pow]
  field_simp

theorem scale_le_top {r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) :
    normalizedDeficit r (density r) k ≤ scaleTop r := by
  rw [← scale_identity hr hk]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact sub_le_sub_left (FleetHelpers.SidorenkoDensity.sidorenko_density hr hk (hasDensity r k)) 1

theorem constant_le_point {r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k) :
    normalizedConstant r (density r) ≤ normalizedDeficit r (density r) k := by
  let S := (normalizedDeficit r (density r)) '' Set.Ici (max 2 r)
  change sInf S ≤ normalizedDeficit r (density r) k
  have point : normalizedDeficit r (density r) k ∈ S := ⟨k,max_le (hr.trans hk) hk,rfl⟩
  apply csInf_le _ point
  refine ⟨0,?_⟩
  rintro x ⟨j,hj,rfl⟩
  have hj' : r ≤ j := (le_max_right 2 r).trans hj
  have bd := FleetHelpers.DeCaenBound.density_upper (by omega : 0 < r) hj' (hasDensity r j)
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (bd.trans (sub_le_self 1 (by positivity))))

/-- Equality with Sidorenko for all clique orders is equivalent to saturation of the single
fixed-uniformity limiting coefficient. For uniformity three the threshold is four. -/
theorem constant_eq_top_iff (r : ℕ) (hr : 2 ≤ r) :
    normalizedConstant r (density r) = scaleTop r ↔
      ∀ k, r ≤ k → density r k = sidorenkoValue r k := by
  constructor
  · intro h k hk
    have eq := (scale_le_top hr hk).antisymm (h ▸ constant_le_point hr hk)
    have pos : (0 : ℝ) < ((k-1 : ℕ) : ℝ)^(r-1) := pow_pos (Nat.cast_pos.mpr (by omega)) _
    change _*(1-density r k) = _ at eq
    rw [← scale_identity hr hk] at eq
    have e := (mul_right_inj' pos.ne').mp eq
    linarith
  · intro h
    apply le_antisymm (constant_le_point hr (le_refl r) |>.trans (scale_le_top hr (le_refl r)))
    let S := (normalizedDeficit r (density r)) '' Set.Ici (max 2 r)
    change scaleTop r ≤ sInf S
    have point : normalizedDeficit r (density r) r ∈ S := ⟨r,max_le hr le_rfl,rfl⟩
    apply le_csInf (show S.Nonempty from ⟨_,point⟩)
    rintro x ⟨k,hk,rfl⟩
    have hkr := (le_max_right 2 r).trans hk
    change scaleTop r ≤ _*(1-density r k)
    rw [h k hkr,scale_identity hr hkr]

/-- Any strict finite-order improvement over the cyclic-density formula propagates
to every sufficiently large clique order at that fixed uniformity. -/
theorem strict_propagation {r k : ℕ} (hr : 2 ≤ r) (hk : r ≤ k)
    (improved : sidorenkoValue r k < density r k) :
    ∀ᶠ j : ℕ in atTop, sidorenkoValue r j < density r j := by
  have mult (j : ℕ) (hj : r ≤ j) : (0 : ℝ) < ((j-1 : ℕ) : ℝ)^(r-1) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  have cmp : normalizedDeficit r (density r) k < scaleTop r := by
    rw [← scale_identity hr hk]
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left improved 1) (mult k hk)
  have tail := (tendsto_order.mp (normalized_limit r hr)).2 _ ((constant_le_point hr hk).trans_lt cmp)
  filter_upwards [tail,eventually_ge_atTop r] with j hj hsize
  rw [← scale_identity hr hsize] at hj
  exact (sub_lt_sub_iff_left 1).mp ((mul_lt_mul_iff_right₀ (mult j hsize)).mp hj)

end FleetHelpers.LargeCliqueLimit
