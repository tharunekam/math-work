import W9061584.OrderedTail

namespace W9061584.Search

open scoped BigOperators

/-- The m complementary products arise by dropping exactly one prime power. -/
theorem TailFactors.complement_values {lo m r z : ℕ} (h : TailFactors lo m r z) :
    ∃ f : Fin m → ℕ, (∑ i, f i) + r ≤ z ∧ r * (∏ i, f i) = r^m := by
  induction h with
  | nil lo => exact ⟨Fin.elim0, by simp, by simp⟩
  | @cons lo p e m r z hp ho hl he tail ih =>
    obtain ⟨f,hs,hp'⟩ := ih
    let P := p^e
    have hunit : TailFactors lo 1 (p^e) (geomSum p e) := by
      simpa using TailFactors.cons hp ho hl he (TailFactors.nil (p+1))
    have hg : P+1 ≤ geomSum p e := hunit.bounds.2.2.2.2 (by decide)
    have hr := tail.bounds.2.2.2.1
    refine ⟨Fin.cons r (fun i => P*f i), ?_, ?_⟩
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ←Finset.mul_sum]
      have hx := Nat.mul_le_mul_left P hs
      have hy := Nat.mul_le_mul_right z hg
      change r + P*(∑ i, f i) + P*r ≤ geomSum p e*z
      nlinarith
    · simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change (P*r)*(r*(P^m*(∏ i, f i))) = (P*r)^(m+1)
      rw [pow_succ,mul_pow,←hp']
      ring

private theorem nat_finite_amgm {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) :
    m^m*(∏ i, f i) ≤ (∑ i, f i)^m := by
  let F : Fin m → ℝ := fun i => f i
  have mh : (0 : ℝ) < m := by exact_mod_cast hm
  have hw : (0 : ℝ) < ∑ _ : Fin m, (1 : ℝ) := by simpa using mh
  have a := Real.geom_mean_le_arith_mean Finset.univ (fun _ : Fin m => (1:ℝ)) F
    (fun _ _ => by positivity) hw (fun i _ => by dsimp [F]; positivity)
  have ar : (∏ i, F i)^((m:ℝ)⁻¹) ≤ (∑ i, F i)/(m:ℝ) := by simpa using a
  have xpos : 0 ≤ ∏ i, F i := Finset.prod_nonneg (fun i _ => by dsimp [F]; positivity)
  have raised : (∏ i, F i) ≤ ((∑ i, F i)/(m:ℝ))^m := by
    calc
      (∏ i, F i) = ((∏ i, F i)^((m:ℝ)⁻¹))^m := by
        rw [←Real.rpow_natCast, ←Real.rpow_mul xpos, inv_mul_cancel₀ mh.ne', Real.rpow_one]
      _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg xpos _) ar _
  rw [div_pow] at raised
  have cross := (le_div_iff₀ (pow_pos mh m)).mp raised
  dsimp [F] at cross
  rw [mul_comm] at cross
  exact_mod_cast cross

theorem TailFactors.mean_bound {lo m r z : ℕ} (h : TailFactors lo m r z) (hm : 0 < m) :
    m^m*r^(m-1) ≤ (z-r)^m := by
  obtain ⟨f,hs,hp⟩ := h.complement_values
  have hr := h.bounds.2.1
  have hp' : (∏ i, f i) = r^(m-1) := by
    apply Nat.eq_of_mul_eq_mul_left hr
    rw [hp, ←pow_succ', show m-1+1 = m by omega]
  have am := nat_finite_amgm hm f
  rw [hp'] at am
  exact am.trans (Nat.pow_le_pow_left (by omega) _)

end W9061584.Search
