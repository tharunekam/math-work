import Mathlib


namespace MathFleet.W28

private theorem step_factor_not_dvd {n p : ℕ} (hn : 0 < n) (hp : p = 3 * n + 2) :
    ¬ p ∣ n := by
  intro h
  have hle := Nat.le_of_dvd hn h
  omega

/-- An actual defect-one solution carrying the square-power prime has a unique
    defect-one parent. Conversely every such parent and prime give that child. -/
theorem defect_one_square_descent_iff (m p : ℕ) (hp : p.Prime) :
    (4 * Nat.totient m = 3 * m + 1 ∧ p ∣ m ∧ 3 * m + 1 = (p - 1) ^ 2) ↔
    ∃! n : ℕ, 4 * Nat.totient n = 3 * n + 1 ∧ p = 3 * n + 2 ∧ m = n * p := by
  constructor
  · rintro ⟨hphi, hdiv, hsq⟩
    obtain ⟨n, hn⟩ := hdiv
    have hpstep : p = 3 * n + 2 := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      have hpge := hp.two_le
      obtain ⟨t, ht⟩ : ∃ t : ℕ, p = t + 2 := ⟨p - 2, by omega⟩
      rw [hn, ht, show t + 2 - 1 = t + 1 by omega] at hsq
      rw [ht]
      nlinarith only [hsq]
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hn, hnz] at hphi
    have hnot := step_factor_not_dvd hnpos hpstep
    have hcancel : 4 * Nat.totient n = p - 1 := by
      apply Nat.eq_of_mul_eq_mul_left (n := p - 1) (by omega)
      calc
        (p - 1) * (4 * Nat.totient n) = 4 * Nat.totient m := by
          rw [hn, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
          ring
        _ = (p - 1) ^ 2 := hphi.trans hsq
        _ = (p - 1) * (p - 1) := by ring
    refine ⟨n, ⟨by omega, hpstep, hn.trans (Nat.mul_comm p n)⟩, ?_⟩
    rintro n' ⟨_, hp', _⟩
    omega
  · rintro ⟨n, ⟨hparent, hpstep, hm⟩, _⟩
    have hnpos : 0 < n := by
      by_contra hz
      have hnz : n = 0 := by omega
      simp [hnz] at hparent
    have hnot := step_factor_not_dvd hnpos hpstep
    have hsub : p - 1 = 3 * n + 1 := by omega
    have hsq : 3 * m + 1 = (p - 1) ^ 2 := by
      rw [hm, hsub, hpstep]
      ring
    refine ⟨?_, ⟨n, hm.trans (Nat.mul_comm n p)⟩, hsq⟩
    calc
      4 * Nat.totient m = (p - 1) * (4 * Nat.totient n) := by
        rw [hm, Nat.mul_comm n p, Nat.totient_mul_of_prime_of_not_dvd hp hnot]
        ring
      _ = (p - 1) ^ 2 := by rw [hparent, hsub]; ring
      _ = 3 * m + 1 := hsq.symm

end MathFleet.W28


namespace MathFleet.W28

/-- Squaring a parameter at least four contracts its defect-one weight. -/
theorem squared_parameter_weight_le (X : ℝ) (hX : 4 ≤ X) :
    1 / (Real.log (2 * X ^ 2)) ^ 2 ≤
      (9 / 25 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  have hpos : 0 < X := by linarith
  have htwo : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hfour : (2 : ℝ) ^ 2 ≤ X := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using hX
  have hlogs : 2 * Real.log (2 : ℝ) ≤ Real.log X := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      (Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 2) hfour)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero 2 hpos.ne'),
    Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpos.ne']
  try simp only [Nat.cast_ofNat]
  have hden : 0 < Real.log 2 + Real.log X := by linarith
  have hden' : 0 < Real.log 2 + 2 * Real.log X := by linarith
  calc
    1 / (Real.log 2 + 2 * Real.log X) ^ 2
        ≤ (9 / 25 : ℝ) / (Real.log 2 + Real.log X) ^ 2 := by
          apply (div_le_div_iff₀ (sq_pos_of_pos hden') (sq_pos_of_pos hden)).2
          nlinarith [mul_nonneg (sub_nonneg.mpr hlogs)
            (show 0 ≤ 8 * Real.log 2 + 11 * Real.log X by linarith)]
    _ = _ := by ring

/-- The full real series of weights along iterated squaring is summable. -/
theorem dyadic_chain_weight_bound_sharp (X : ℝ) (hX : 4 ≤ X) :
    Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
      (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
        (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  let f : ℕ → ℝ := fun j => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2
  have hparam (j : ℕ) : 4 ≤ X ^ (2 ^ j : ℕ) := by
    induction j with
    | zero => simpa using hX
    | succ j ih =>
      rw [pow_succ (2 : ℕ) j, pow_mul]
      nlinarith [sq_nonneg (X ^ (2 ^ j : ℕ) - 2)]
  have hstep (j : ℕ) : f (j + 1) ≤ (9 / 25 : ℝ) * f j := by
    dsimp only [f]
    rw [pow_succ (2 : ℕ) j, pow_mul]
    exact squared_parameter_weight_le _ (hparam j)
  have hmajor (j : ℕ) : f j ≤ f 0 * (9 / 25 : ℝ) ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        f (j + 1) ≤ (9 / 25 : ℝ) * f j := hstep j
        _ ≤ (9 / 25 : ℝ) * (f 0 * (9 / 25 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = f 0 * (9 / 25 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring
  have hg : Summable (fun j : ℕ => (9 / 25 : ℝ) ^ j) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcomparison : Summable (fun j : ℕ => f 0 * (9 / 25 : ℝ) ^ j) :=
    hg.mul_left (f 0)
  have hs : Summable f := Summable.of_nonneg_of_le
    (fun j => by dsimp only [f]; positivity) hmajor hcomparison
  refine ⟨hs, ?_⟩
  calc
    (∑' j : ℕ, f j) ≤ ∑' j : ℕ, f 0 * (9 / 25 : ℝ) ^ j :=
      Summable.tsum_le_tsum hmajor hs hcomparison
    _ = f 0 * (∑' j : ℕ, (9 / 25 : ℝ) ^ j) := hg.tsum_mul_left (f 0)
    _ = (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 9 / 25) (by norm_num)]
      simp only [f, pow_zero, pow_one]
      ring

/-- In particular the chain obeys the paper's seven-quarters bound. -/
theorem dyadic_chain_weight_bound (X : ℝ) (hX : 4 ≤ X) :
    Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
      (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
        (7 / 4 : ℝ) * (1 / (Real.log (2 * X)) ^ 2) := by
  obtain ⟨hs, hb⟩ := dyadic_chain_weight_bound_sharp X hX
  exact ⟨hs, hb.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩

end MathFleet.W28

namespace MathFleet.W28

/-- The true square-prime descent and the uniform full chain weight bound. -/
theorem square_descent_and_weight :
  (
    ∀ (child factor : ℕ), Nat.Prime factor → (
        (4 * Nat.totient child = 3 * child + 1 ∧ factor ∣ child ∧
          3 * child + 1 = (factor - 1) ^ 2) ↔
        ∃! parent : ℕ, 4 * Nat.totient parent = 3 * parent + 1 ∧
          factor = 3 * parent + 2 ∧ child = parent * factor)
  ) ∧
  (
    ∀ X : ℝ, 4 ≤ X →
        Summable (fun j : ℕ => 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ∧
          (∑' j : ℕ, 1 / (Real.log (2 * X ^ (2 ^ j : ℕ))) ^ 2) ≤
            (25 / 16 : ℝ) * (1 / (Real.log (2 * X)) ^ 2)
  ) :=
  ⟨@defect_one_square_descent_iff, @dyadic_chain_weight_bound_sharp⟩

end MathFleet.W28


namespace MathFleet.W28

open scoped ENNReal

private theorem primitive_cutoff_bound
    (w : ℕ → ℝ) (B : ℕ → Prop) [DecidablePred B] (parent : ℕ → ℕ)
    (hw : ∀ m, 0 ≤ w m)
    (hlt : ∀ m, B m → parent m < m)
    (hinj : Set.InjOn parent {m | B m})
    (hdec : ∀ m, B m → w m ≤ (9 / 25 : ℝ) * w (parent m)) (N : ℕ) :
    (∑ m ∈ Finset.range N, w m) ≤
      (25 / 16 : ℝ) * ∑ m ∈ Finset.range N, (if B m then 0 else w m) := by
  classical
  let s := Finset.range N
  let t := s.filter B
  have hB {m : ℕ} (hm : m ∈ t) : B m := (Finset.mem_filter.mp hm).2
  have hi : Set.InjOn parent (↑t : Set ℕ) := by
    intro a ha b hb hab
    exact hinj (hB ha) (hB hb) hab
  have hsub : t.image parent ⊆ s := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr
      ((hlt m (hB hm)).trans (Finset.mem_range.mp (Finset.mem_filter.mp hm).1))
  have hparents : (∑ m ∈ t, w (parent m)) ≤ ∑ n ∈ s, w n := by
    calc
      (∑ m ∈ t, w (parent m)) = ∑ n ∈ t.image parent, w n :=
        (Finset.sum_image hi).symm
      _ ≤ ∑ n ∈ s, w n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => hw n)
  have hchildren : (∑ m ∈ t, w m) ≤ (9 / 25 : ℝ) * ∑ n ∈ s, w n := by
    calc
      (∑ m ∈ t, w m) ≤ ∑ m ∈ t, (9 / 25 : ℝ) * w (parent m) :=
        Finset.sum_le_sum (fun m hm => hdec m (hB hm))
      _ = (9 / 25 : ℝ) * ∑ m ∈ t, w (parent m) := by rw [Finset.mul_sum]
      _ ≤ (9 / 25 : ℝ) * ∑ n ∈ s, w n :=
        mul_le_mul_of_nonneg_left hparents (by norm_num)
  have hsplit := Finset.sum_filter_add_sum_filter_not s B w
  have hremaining : (∑ m ∈ s with ¬B m, w m) =
      ∑ m ∈ s, (if B m then 0 else w m) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    by_cases h : B m <;> simp [h]
  change (∑ m ∈ t, w m) + (∑ m ∈ s with ¬B m, w m) = ∑ m ∈ s, w m at hsplit
  rw [hremaining] at hsplit
  change (∑ n ∈ s, w n) ≤ (25 / 16 : ℝ) * ∑ m ∈ s, (if B m then 0 else w m)
  linarith only [hsplit, hchildren]

private theorem primitive_tsum_bound
    (w : ℕ → ℝ) (B : ℕ → Prop) [DecidablePred B] (parent : ℕ → ℕ)
    (hw : ∀ m, 0 ≤ w m)
    (hlt : ∀ m, B m → parent m < m)
    (hinj : Set.InjOn parent {m | B m})
    (hdec : ∀ m, B m → w m ≤ (9 / 25 : ℝ) * w (parent m)) :
    (∑' m : ℕ, ENNReal.ofReal (w m)) ≤
      ENNReal.ofReal (25 / 16 : ℝ) * ∑' m : ℕ, ENNReal.ofReal (if B m then 0 else w m) := by
  classical
  let v := fun m => if B m then (0 : ℝ) else w m
  have hv (m : ℕ) : 0 ≤ v m := by
    dsimp [v]
    split_ifs <;> first | rfl | exact hw m
  change (∑' m : ℕ, ENNReal.ofReal (w m)) ≤
    ENNReal.ofReal (25 / 16 : ℝ) * ∑' m : ℕ, ENNReal.ofReal (v m)
  rw [ENNReal.tsum_eq_iSup_nat (f := fun m => ENNReal.ofReal (w m))]
  apply iSup_le
  intro N
  calc
    (∑ m ∈ Finset.range N, ENNReal.ofReal (w m)) =
        ENNReal.ofReal (∑ m ∈ Finset.range N, w m) :=
      (ENNReal.ofReal_sum_of_nonneg (fun m _ => hw m)).symm
    _ ≤ ENNReal.ofReal ((25 / 16 : ℝ) * ∑ m ∈ Finset.range N, v m) :=
      ENNReal.ofReal_le_ofReal (primitive_cutoff_bound w B parent hw hlt hinj hdec N)
    _ = ENNReal.ofReal (25 / 16 : ℝ) * ∑ m ∈ Finset.range N, ENNReal.ofReal (v m) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 25 / 16),
        ENNReal.ofReal_sum_of_nonneg (fun m _ => hv m)]
    _ ≤ ENNReal.ofReal (25 / 16 : ℝ) * ∑' m : ℕ, ENNReal.ofReal (v m) :=
      mul_le_mul_of_nonneg_left (ENNReal.sum_le_tsum (Finset.range N)) (zero_le _)

private def hasSquareParent (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 3 * m + 1 = (p - 1) ^ 2

noncomputable def defectOneRawTerm (m : ℕ) : ℝ := by
  classical
  exact if 4 * Nat.totient m = 3 * m + 1 then
    1 / (Real.log (2 * (3 * (m : ℝ) + 1))) ^ 2 else 0

noncomputable def defectOnePrimitiveTerm (m : ℕ) : ℝ := by
  classical
  exact if 4 * Nat.totient m = 3 * m + 1 ∧ ¬ hasSquareParent m then
    1 / (Real.log (2 * (3 * (m : ℝ) + 1))) ^ 2 else 0

/-- Global mass of actual defect-one solutions, bounded by the mass on parentless solutions. -/
theorem defect_one_primitive_tsum_le :
    (∑' m : ℕ, ENNReal.ofReal (defectOneRawTerm m)) ≤
      ENNReal.ofReal (25 / 16 : ℝ) * ∑' m : ℕ, ENNReal.ofReal (defectOnePrimitiveTerm m) := by
  classical
  let B := fun m : ℕ => 4 * Nat.totient m = 3 * m + 1 ∧ hasSquareParent m
  let child := fun n : ℕ => n * (3 * n + 2)
  have hw (m : ℕ) : 0 ≤ defectOneRawTerm m := by
    unfold defectOneRawTerm
    split_ifs <;> positivity
  have hex (m : ℕ) (hm : B m) : ∃ n : ℕ, m = child n ∧ n < m ∧
      defectOneRawTerm m ≤ (9 / 25 : ℝ) * defectOneRawTerm n := by
    obtain ⟨hd, p, hp, hdvd, hsq⟩ := hm
    obtain ⟨n, ⟨hn, hpn, hmn⟩, _⟩ :=
      (defect_one_square_descent_iff m p hp).mp ⟨hd, hdvd, hsq⟩
    have hnpos : 0 < n := by
      by_contra! h
      have hz : n = 0 := by omega
      subst n
      norm_num at hn
    have hnNat : 1 ≤ n := hnpos
    have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hnNat
    have hX : (4 : ℝ) ≤ 3 * (n : ℝ) + 1 := by linarith
    have hparam : 3 * (m : ℝ) + 1 = (3 * (n : ℝ) + 1) ^ 2 := by
      rw [hmn, hpn]
      push_cast
      ring
    have hc : m = child n := by simpa only [child, hpn] using hmn
    refine ⟨n, hc, ?_, ?_⟩
    · rw [hc]
      change n < n * (3 * n + 2)
      simpa only [Nat.mul_one] using
        (Nat.mul_lt_mul_of_pos_left (by omega : 1 < 3 * n + 2) hnpos)
    · have hwstep := squared_parameter_weight_le (3 * (n : ℝ) + 1) hX
      rw [← hparam] at hwstep
      simpa only [defectOneRawTerm, if_pos hd, if_pos hn] using hwstep
  let parent := fun m : ℕ => if h : B m then (hex m h).choose else 0
  have hs (m : ℕ) (h : B m) : m = child (parent m) ∧ parent m < m ∧
      defectOneRawTerm m ≤ (9 / 25 : ℝ) * defectOneRawTerm (parent m) := by
    simpa only [parent, dif_pos h] using (hex m h).choose_spec
  have hinj : Set.InjOn parent {m | B m} := by
    intro i hi j hj hij
    exact (hs i hi).1.trans ((congrArg child hij).trans (hs j hj).1.symm)
  have heq (m : ℕ) : (if B m then (0 : ℝ) else defectOneRawTerm m) =
      defectOnePrimitiveTerm m := by
    by_cases h : 4 * Nat.totient m = 3 * m + 1 <;> by_cases h' : hasSquareParent m <;>
      simp [B, h, h', defectOnePrimitiveTerm, defectOneRawTerm]
  have hb := primitive_tsum_bound defectOneRawTerm B parent hw
    (fun m h => (hs m h).2.1) hinj (fun m h => (hs m h).2.2)
  simpa only [heq] using hb

/-- The parentless subseries controls both the total mass and its finiteness. -/
theorem defect_one_primitive_series_comparison :
    let total := ∑' m : ℕ, ENNReal.ofReal (defectOneRawTerm m)
    let primitive := ∑' m : ℕ, ENNReal.ofReal (defectOnePrimitiveTerm m)
    primitive ≤ total ∧ total ≤ ENNReal.ofReal (25 / 16 : ℝ) * primitive ∧
      (total < ⊤ ↔ primitive < ⊤) := by
  classical
  let total := ∑' m : ℕ, ENNReal.ofReal (defectOneRawTerm m)
  let primitive := ∑' m : ℕ, ENNReal.ofReal (defectOnePrimitiveTerm m)
  change primitive ≤ total ∧ total ≤ ENNReal.ofReal (25 / 16 : ℝ) * primitive ∧
    (total < ⊤ ↔ primitive < ⊤)
  have hlo : primitive ≤ total := by
    apply ENNReal.tsum_le_tsum
    intro m
    apply ENNReal.ofReal_le_ofReal
    by_cases h : 4 * Nat.totient m = 3 * m + 1 <;> by_cases hp : hasSquareParent m <;>
      simp [defectOnePrimitiveTerm, defectOneRawTerm, h, hp]
    all_goals positivity
  have hup : total ≤ ENNReal.ofReal (25 / 16 : ℝ) * primitive :=
    defect_one_primitive_tsum_le
  refine ⟨hlo, hup, fun ht => lt_of_le_of_lt hlo ht, fun hp => ?_⟩
  exact lt_of_le_of_lt hup (ENNReal.mul_lt_top (by simp) hp)

end MathFleet.W28

namespace MathFleet.W28

/-- All three exact comparison statements, including the global finiteness equivalence. -/
theorem primitive_series_full_packet :
    (type_of% @MathFleet.W28.square_descent_and_weight) ∧
    (type_of% @MathFleet.W28.defect_one_primitive_series_comparison) :=
  ⟨@MathFleet.W28.square_descent_and_weight, MathFleet.W28.defect_one_primitive_series_comparison⟩

end MathFleet.W28
