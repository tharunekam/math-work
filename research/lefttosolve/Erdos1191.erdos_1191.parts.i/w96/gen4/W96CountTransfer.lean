import W69RankConverse

/-! Quantitative transfer of the critical Sidon counting profile under an
integer dilation of four, an additive displacement, and a fixed loss of marks. -/

namespace W96CountTransfer

open Filter Set

/-- The real expression inside `ENNReal.ofReal` in Erdős 1191(i). -/
noncomputable def critical (F : ℕ → ℕ) (n : ℕ) : ℝ :=
  (F n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ) * Real.log (n : ℝ) ^ (1 / 2 : ℝ)

private theorem compare {A B : ℕ → ℕ} {n x : ℕ} {s r : ℝ}
    (hn : 0 < n) (hnx : n ≤ x) (hs : 0 ≤ s) (hr : 0 < r)
    (hc : (A n : ℝ) ≤ s * B x) (hx : (x : ℝ) ≤ r ^ 2 * n) :
    critical A n ≤ (s * r) * critical B x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnxR : (n : ℝ) ≤ x := by exact_mod_cast hnx
  have hxr := hnR.trans_le hnxR
  have root : Real.sqrt (x : ℝ) ≤ r * Real.sqrt n := by
    calc
      _ ≤ Real.sqrt (r ^ 2 * n) := Real.sqrt_le_sqrt hx
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le]
  have weight : 1 / Real.sqrt (n : ℝ) ≤ r / Real.sqrt x :=
    (div_le_div_iff₀ (Real.sqrt_pos.mpr hnR) (Real.sqrt_pos.mpr hxr)).mpr (by simpa using root)
  have hlog := Real.sqrt_le_sqrt (Real.log_le_log hnR hnxR)
  simp only [critical, ← Real.sqrt_eq_rpow]
  calc
    _ = (A n : ℝ) * (1 / Real.sqrt n) * Real.sqrt (Real.log n) := by ring
    _ ≤ (s * B x) * (r / Real.sqrt x) * Real.sqrt (Real.log x) :=
      mul_le_mul (mul_le_mul hc weight (by positivity) (by positivity)) hlog
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Every real lower threshold strictly below half the original lower
threshold transfers to the new count. The comparison is required only
eventually and must hold only at the indicated integer cutoffs. -/
theorem eventual_threshold {A B : ℕ → ℕ} (mono : Monotone B)
    (grows : Tendsto B atTop atTop) {C q : ℕ}
    (count : ∀ᶠ n : ℕ in atTop, A n ≤ B (4*n+C) + q)
    {e d : ℝ} (he : 0 < e) (hed : 2*e < d)
    (hA : ∀ᶠ n : ℕ in atTop, d ≤ critical A n) :
    ∀ᶠ x : ℕ in atTop, e ≤ critical B x := by
  obtain ⟨r, hr, hrd⟩ := exists_between ((lt_div_iff₀ he).mpr hed)
  have hrpos : 0 < r := by linarith
  let s := d / (r * e)
  have hs : 1 < s := by
    apply (lt_div_iff₀ (mul_pos hrpos he)).mpr
    simpa using (lt_div_iff₀ he).mp hrd
  have factors : (s * r) * e = d := by
    dsimp [s]
    field_simp [hrpos.ne', he.ne']
  have sq : 0 < r ^ 2 - 4 := by nlinarith [sq_nonneg (r-2)]
  obtain ⟨N, hN⟩ := exists_nat_ge (((C : ℝ) + 4) / (r^2 - 4))
  obtain ⟨M, hM⟩ := exists_nat_ge ((q : ℝ) / (s-1))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (count.and hA)
  have bigB := (Filter.tendsto_atTop.mp grows) M
  filter_upwards [Filter.eventually_ge_atTop (4*(1+N+K)+C), bigB] with x hx hBx
  let n := (x-C)/4
  have idx : 1+N+K ≤ n := by dsimp [n]; omega
  have first : 4*n+C ≤ x := by dsimp [n]; omega
  have last : x ≤ 4*n+C+3 := by dsimp [n]; omega
  have hnx : n ≤ x := by omega
  obtain ⟨acount, aprofile⟩ := hK n (by omega)
  have cnt : (A n : ℝ) ≤ (B x : ℝ) + q := by
    exact_mod_cast acount.trans (Nat.add_le_add_right (mono first) _)
  have qsmall : (q : ℝ) ≤ (B x : ℝ) * (s-1) :=
    ((div_le_iff₀ (sub_pos.mpr hs)).mp hM).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hBx) (sub_nonneg.mpr hs.le))
  have ns : (N : ℝ) ≤ n := by exact_mod_cast (show N ≤ n by omega)
  have offset : (C : ℝ) + 4 ≤ (n : ℝ) * (r^2-4) :=
    ((div_le_iff₀ sq).mp hN).trans (mul_le_mul_of_nonneg_right ns sq.le)
  have lastR : (x : ℝ) ≤ 4*(n : ℝ)+C+3 := by exact_mod_cast last
  have point := compare (A := A) (B := B) (n := n) (x := x)
    (by omega) hnx (by linarith : 0 ≤ s) hrpos (by nlinarith) (by nlinarith)
  by_contra! hbad
  have hlt := mul_lt_mul_of_pos_left hbad (mul_pos (show 0 < s by linarith) hrpos)
  rw [factors] at hlt
  exact (not_lt_of_ge (aprofile.trans point)) hlt

/-- Multiplying the location by four costs at most a factor two in the
critical lower limit, including when the lower limit is infinite. -/
theorem half_liminf_le {A B : ℕ → ℕ} (mono : Monotone B)
    (grows : Tendsto B atTop atTop) {C q : ℕ}
    (count : ∀ᶠ n : ℕ in atTop, A n ≤ B (4*n+C) + q) :
    liminf (fun n => ENNReal.ofReal (critical A n)) atTop / 2 ≤
      liminf (fun n => ENNReal.ofReal (critical B n)) atTop := by
  apply ENNReal.le_of_forall_pos_nnreal_lt
  intro e he heL
  have mulLt := (ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num : (2 : ENNReal) ≠ 0))
    (Or.inl (by norm_num : (2 : ENNReal) ≠ ⊤))).mp heL
  obtain ⟨z, hez, hz⟩ := exists_between mulLt
  have hzt : z ≠ ⊤ := (lt_of_lt_of_le hz le_top).ne
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  have hed : 2 * (e : ℝ) < z.toReal := by
    have h := (ENNReal.toReal_lt_toReal (by finiteness) hzt).mpr hez
    simpa [ENNReal.toReal_mul, mul_comm] using h
  have lower : ∀ᶠ n : ℕ in atTop, z.toReal ≤ critical A n := by
    filter_upwards [Filter.eventually_lt_of_lt_liminf hz] with n hn
    have hz₀ : (0 : ENNReal) ≤ z := bot_le
    have hpos := ENNReal.ofReal_pos.mp (hz₀.trans_lt hn)
    exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mp (by
      rwa [ENNReal.ofReal_toReal hzt])).le
  apply Filter.le_liminf_of_le (by isBoundedDefault)
  filter_upwards [eventual_threshold mono grows count he' hed lower] with n hn
  simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal hn

/-- Natural counts of a strictly increasing sequence eventually dominate
each fixed integer, even when the mark zero is ignored. -/
theorem range_count_tendsto {a : ℕ → ℕ} (ha : StrictMono a) :
    Tendsto (fun n : ℕ => (range a ∩ Icc 1 n).ncard) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro m
  filter_upwards [Filter.eventually_ge_atTop (a m)] with n hn
  exact W69RankConverse.rank_le_prefix_count a ha hn

theorem count_monotone (A : Set ℕ) : Monotone (fun n : ℕ => (A ∩ Icc 1 n).ncard) := by
  intro n m hnm
  apply Set.ncard_le_ncard _ ((Set.finite_Icc 1 m).subset inter_subset_right)
  exact fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.trans hnm⟩

end W96CountTransfer
