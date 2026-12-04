import Mathlib
import DefectOneSquareDescent
import DefectOneChainWeights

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
