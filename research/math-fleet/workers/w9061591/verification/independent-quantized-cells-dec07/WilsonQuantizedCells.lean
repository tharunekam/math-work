import WilsonNormalization
import Mathlib.MeasureTheory.Measure.Real

namespace W9061591.WilsonQuantization
open OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills
open MeasureTheory Set
open scoped BigOperators Matrix.Norms.Frobenius

noncomputable def bucket (M : ℕ) (x : ℝ) : Fin (2*M+1) :=
  ⟨min ⌊(M:ℝ)*(x+1)⌋₊ (2*M),Nat.lt_succ_of_le (min_le_right _ _)⟩

private theorem bucket_value (M : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    (bucket M x).val = ⌊(M:ℝ)*(x+1)⌋₊ := by
  obtain ⟨lo,hi⟩ := abs_le.mp hx
  have pos : 0 ≤ (M:ℝ)*(x+1) := mul_nonneg (by positivity) (by linarith)
  have upper : ((⌊(M:ℝ)*(x+1)⌋₊ : ℕ) : ℝ) ≤ 2*(M:ℝ) :=
    (Nat.floor_le pos).trans (by nlinarith [mul_nonneg (Nat.cast_nonneg M : 0 ≤ (M:ℝ)) (sub_nonneg.mpr hi)])
  exact min_eq_left (by exact_mod_cast upper)

theorem bucket_distance {M : ℕ} (hm : 0 < M) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1)
    (same : bucket M x = bucket M y) : |x-y| ≤ 1/(M:ℝ) := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have ax : 0 ≤ (M:ℝ)*(x+1) := mul_nonneg hM.le (by linarith [(abs_le.mp hx).1])
  have ay : 0 ≤ (M:ℝ)*(y+1) := mul_nonneg hM.le (by linarith [(abs_le.mp hy).1])
  have e := congrArg Fin.val same
  rw [bucket_value M hx,bucket_value M hy] at e
  have lx := Nat.floor_le ax
  have ly := Nat.floor_le ay
  have ux := Nat.lt_floor_add_one ((M:ℝ)*(x+1))
  have uy := Nat.lt_floor_add_one ((M:ℝ)*(y+1))
  rw [← e] at ly uy
  apply (le_div_iff₀ hM).mpr
  rw [← abs_of_pos hM,← abs_mul]
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

abbrev Code (g : GaugeGroup) (M : ℕ) :=
  Fin (g.n+1) → Fin (g.n+1) → Fin (2*M+1) × Fin (2*M+1)

noncomputable def code {g : GaugeGroup} (M : ℕ) (u : g.image) : Code g M :=
  fun i j => (bucket M (u.val.val i j).re,bucket M (u.val.val i j).im)

theorem code_card (g : GaugeGroup) (M : ℕ) : Fintype.card (Code g M) = (2*M+1)^(2*(g.n+1)^2) := by
  simp only [Code,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [← pow_two,← pow_mul,← pow_mul]
  congr 1
  ring

theorem code_measurable (g : GaugeGroup) (M : ℕ) : Measurable (code (g := g) M) := by
  have bm : Measurable (bucket M) := by
    let cap : ℕ → Fin (2*M+1) := fun k => ⟨min k (2*M), Nat.lt_succ_of_le (min_le_right _ _)⟩
    change Measurable (cap ∘ fun x : ℝ => ⌊(M:ℝ)*(x+1)⌋₊)
    apply (measurable_of_countable cap).comp
    fun_prop
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  have mat : Continuous (fun u : g.image =>
      (u.val.val : Matrix (Fin (g.n+1)) (Fin (g.n+1)) ℂ)) := by
    exact continuous_subtype_val.comp continuous_subtype_val
  have ev : Continuous (fun u : g.image => u.val.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp mat)
  exact (bm.comp (Complex.continuous_re.comp ev).measurable).prodMk
    (bm.comp (Complex.continuous_im.comp ev).measurable)

theorem entries_close {g : GaugeGroup} {M : ℕ} (hM : 0 < M) {a b : g.image} (h : code M a = code M b)
    (i j : Fin (g.n+1)) : ‖a.val.val i j-b.val.val i j‖ ≤ 2/(M:ℝ) := by
  let z := a.val.val i j
  let w := b.val.val i j
  have za : ‖z‖ ≤ 1 := entry_norm_bound_of_unitary a.val.property i j
  have wb : ‖w‖ ≤ 1 := entry_norm_bound_of_unitary b.val.property i j
  have sq := congrFun (congrFun h i) j
  have hr := bucket_distance hM ((Complex.abs_re_le_norm z).trans za)
    ((Complex.abs_re_le_norm w).trans wb) (congrArg Prod.fst sq)
  have hi := bucket_distance hM ((Complex.abs_im_le_norm z).trans za)
    ((Complex.abs_im_le_norm w).trans wb) (congrArg Prod.snd sq)
  calc
    ‖z-w‖ = ‖(((z-w).re : ℝ) : ℂ) + (((z-w).im : ℝ) : ℂ)*Complex.I‖ :=
      congrArg norm (Complex.re_add_im (z-w)).symm
    _ ≤ _ := (norm_add_le _ _).trans (by
      simp only [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,Complex.sub_re,Complex.sub_im]
      simpa only [← add_div, one_add_one_eq_two] using add_le_add hr hi)

theorem heavy_cell {X I : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    [Fintype I] [Nonempty I] (f : X → I) : ∃ i, 1/(Fintype.card I : ℝ) ≤ μ.real (f ⁻¹' {i}) := by
  classical
  have cover : (⋃ i, f ⁻¹' {i}) = univ := by ext x; simp
  have full := measureReal_iUnion_fintype_le (μ := μ) (fun i => f ⁻¹' {i})
  rw [cover] at full
  by_contra! small
  have lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => small i)
  have hpos : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have one : (∑ _i : I, (1:ℝ)/(Fintype.card I : ℝ)) = 1 := by
    simp [nsmul_eq_mul,hpos.ne']
  rw [one] at lt
  exact (not_le_of_gt lt) (by simpa using full)

end W9061591.WilsonQuantization
