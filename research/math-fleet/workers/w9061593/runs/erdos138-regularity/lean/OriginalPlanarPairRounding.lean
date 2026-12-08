import Mathlib

namespace E138Regularity.PhysicalProbeSampling

private theorem pair_floor_bounds {x : ℝ} (large : 2≤x) :
    x/2≤(⌊x⌋₊:ℝ) ∧ (⌊x⌋₊:ℝ)≤x := by
  exact ⟨by linarith only [Nat.lt_floor_add_one x,large],Nat.floor_le (by linarith)⟩

/-- Quantify the true height-pair extraction uniformly in the size of
the parent. Its original loss is at most a quarter of the target mass,
its second-prime density is at least δ³/196608, and the true number of
alternatives costs at most 8192/δ³. -/
theorem rounded_original_planar_pair_parameters {δ : ℝ} {W H P : ℕ}
    (dp : 0<δ) (wp : 0<W) (hp : 0<H) (host : P≤24*W)
    (heightRoom : 16≤δ*(H:ℝ)) (areaRoom : 16≤δ*(W:ℝ)*H)
    (pairRoom : 8192≤δ^3*(W:ℝ)*H) :
    let h := ⌊δ*(H:ℝ)/8⌋₊+1
    let T := ⌊δ*(W:ℝ)*H/8⌋₊
    let u := ⌊δ^3*(W:ℝ)*H/4096⌋₊
    0<u ∧ H*H*u≤h*(h-1)*T ∧
      ((W*(h-1)+T:ℕ):ℝ)≤δ*(W:ℝ)*H/4 ∧
      (δ^3/196608)*(P:ℝ)*H≤(u:ℝ) ∧
      ∀ J : ℕ, J*u≤W*H → (J:ℝ)*δ^3≤8192 := by
  intro h T u
  have wpos : 0<(W:ℝ) := by exact_mod_cast wp
  have hpos : 0<(H:ℝ) := by exact_mod_cast hp
  have hval : h-1=⌊δ*(H:ℝ)/8⌋₊ := by dsimp only [h]; omega
  have tBounds := pair_floor_bounds (by linarith only [areaRoom] : 2≤δ*(W:ℝ)*H/8)
  have hBounds := pair_floor_bounds (by linarith only [heightRoom] : 2≤δ*(H:ℝ)/8)
  have uBounds := pair_floor_bounds (by linarith only [pairRoom] : 2≤δ^3*(W:ℝ)*H/4096)
  have hl : δ*(H:ℝ)/16≤((h-1:ℕ):ℝ) := by rw [hval]; linarith only [hBounds.1]
  have hh : δ*(H:ℝ)/16≤(h:ℝ) := hl.trans (by exact_mod_cast Nat.sub_le h 1)
  have tl : δ*(W:ℝ)*H/16≤(T:ℝ) := by dsimp only [T]; linarith only [tBounds.1]
  have ul : δ^3*(W:ℝ)*H/8192≤(u:ℝ) := by dsimp only [u]; linarith only [uBounds.1]
  have high : (u:ℝ)≤δ^3*(W:ℝ)*H/4096 := uBounds.2
  have host' : (P:ℝ)≤24*(W:ℝ) := by exact_mod_cast host
  refine ⟨Nat.floor_pos.mpr (by linarith only [pairRoom]),?_,?_,?_,?_⟩
  · have ample : (H:ℝ)*H*u≤(h:ℝ)*((h-1:ℕ):ℝ)*T := calc
      _ ≤ (H:ℝ)*H*(δ^3*(W:ℝ)*H/4096) := mul_le_mul_of_nonneg_left high (by positivity)
      _ = (δ*(H:ℝ)/16)*(δ*(H:ℝ)/16)*(δ*(W:ℝ)*H/16) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul hh hl (by positivity) (by positivity)) tl (by positivity) (by positivity)
    exact_mod_cast ample
  · push_cast
    rw [hval]
    have lower := mul_le_mul_of_nonneg_left hBounds.2 wpos.le
    dsimp only [T]
    nlinarith only [lower,tBounds.2]
  · calc
      _ ≤ (δ^3/196608)*(24*(W:ℝ))*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left host' (by positivity)) hpos.le
      _ = δ^3*(W:ℝ)*H/8192 := by ring
      _ ≤ _ := ul
  · intro J bound
    have jr : (J:ℝ)*u≤(W:ℝ)*H := by exact_mod_cast bound
    have low := (mul_le_mul_of_nonneg_left ul (by positivity : 0≤(J:ℝ))).trans jr
    by_contra! bad
    have strict := mul_lt_mul_of_pos_right bad (mul_pos wpos hpos)
    nlinarith only [strict,low]

end E138Regularity.PhysicalProbeSampling
