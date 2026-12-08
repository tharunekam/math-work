import FleetHelpers.RankEightMarkedBound

namespace FleetHelpers.RankEightCleanExtension
noncomputable section
open FleetHelpers.RankEightMarkedBound

/-- Eliminate the two clean-extension levels and the five-singleton error inside a rank-eight
eleven-set. The hypotheses are the limiting marked/simplex probabilities. -/
theorem eliminate (p x y δ m s U : ℝ) (hx : x=1-m) (hy : 74/100<y)
    (ss : 0≤s) (hp : 873/1000≤p) (cap : p≤7/8)
    (parity : 5*δ≤55*s) (direct : 16*m+9*s≤U)
    (first : let K := 1+(8-9*p)^2/(81*p*(1-p))
             let D := 2*(8-9*p)/(81*p*(1-p))
             1-9+9*K*x-9*D*s ≤ y/x)
    (second : y/x≤1-2/10+2*δ/(10*y)) :
    16*cleanFloor p≤U := by
  let K : ℝ := 1+(8-9*p)^2/(81*p*(1-p))
  let D : ℝ := 2*(8-9*p)/(81*p*(1-p))
  have positive : 0<81*p*(1-p) := by
    have p0 : 0<p := by linarith
    have q0 : 0<1-p := by linarith
    positivity
  have k1 : 1≤K := by dsimp [K]; linarith only [div_nonneg (sq_nonneg (8-9*p)) positive.le]
  have dcap : D≤1/25 := by
    dsimp [D]
    apply (div_le_iff₀ positive).mpr
    have pq := mul_le_mul hp (show 1/8≤1-p by linarith) (by norm_num : (0:ℝ)≤1/8) (by linarith : 0≤p)
    nlinarith only [hp,pq]
  have dy : δ/(5*y) ≤ 3*s := by
    apply (div_le_iff₀ (by linarith : 0<5*y)).mpr
    nlinarith only [parity,mul_nonneg (show 0≤y-74/100 by linarith) ss]
  have one : -8+9*K*x-9*D*s≤y/x := by simpa [K,D] using first
  have two : y/x≤4/5+δ/(5*y) := by
    have t : 2*δ/(10*y)=δ/(5*y) := by field_simp [show y≠0 by linarith] <;> ring
    rw [t] at second
    linarith only [second]
  have kx : K*x≤44/45+(9/16)*K*s := by
    have dcost := mul_le_mul_of_nonneg_right dcap ss
    have kcost := mul_le_mul_of_nonneg_right k1 ss
    linarith only [one,two,dy,dcost,kcost]
  have exactK : K*(81*p*(1-p))=64-63*p := by
    dsimp [K]
    field_simp [positive.ne'] <;> ring
  have posD : 0<5*(64-63*p) := by linarith
  have c : (1-cleanFloor p)*(5*(64-63*p))=396*p*(1-p) := by
    dsimp [cleanFloor]
    field_simp [posD.ne'] <;> ring
  have proj : K*(1-cleanFloor p)=44/45 := by
    have h : (K*(1-cleanFloor p))*(81*p*(1-p))=(44/45)*(81*p*(1-p)) := by
      calc
        _ = (1-cleanFloor p)*(64-63*p) := by rw [← exactK]; ring
        _ = _ := by nlinarith only [c]
    by_contra ne
    have zz : (K*(1-cleanFloor p)-44/45)*(81*p*(1-p))=0 := by nlinarith only [h]
    exact (mul_ne_zero (sub_ne_zero.mpr ne) positive.ne') zz
  have bound : cleanFloor p≤m+(9/16)*s := by
    by_contra! failure
    have kk := mul_lt_mul_of_pos_left failure (show 0<K by linarith)
    rw [hx] at kx
    nlinarith only [kx,kk,proj]
  linarith only [bound,direct]

theorem polynomial (p U : ℝ) (pos : 0<p) (cap : p≤7/8)
    (lo : 16*cleanFloor p≤U) (hi : U≤16+45*p-72*p^2) :
    0≤840*p^2-1613*p+768 := by
  have den : 0<5*(64-63*p) := by linarith
  have c : cleanFloor p*(5*(64-63*p))=5*(64-63*p)-396*p*(1-p) := by
    dsimp [cleanFloor]
    field_simp [den.ne'] <;> ring
  have b := mul_le_mul_of_nonneg_right (lo.trans hi) den.le
  by_contra! bad
  have lower := mul_neg_of_pos_of_neg pos bad
  nlinarith only [c,b,lower]

theorem rank_eight (p : ℝ) (cap : p≤7/8) (ineq : 0≤840*p^2-1613*p+768) :
    p≤(1613-Real.sqrt 21289)/1680 := by
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ)≤21289)
  have s := Real.sqrt_nonneg (21289:ℝ)
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<1680)).mpr
  by_contra! high
  have d1 : 0 < Real.sqrt 21289-(1613-1680*p) := by linarith only [high]
  have d2 : 0 < Real.sqrt 21289+(1613-1680*p) := by linarith only [s,cap]
  nlinarith only [mul_pos d1 d2,sq,ineq]

end
end FleetHelpers.RankEightCleanExtension
