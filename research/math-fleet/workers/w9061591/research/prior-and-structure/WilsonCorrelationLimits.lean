import Mathlib

namespace W9061591.WilsonCorrelations
open Filter Set MeasureTheory
open scoped Topology BigOperators

abbrev Cube (I : Type*) := I × I → Icc (-1:ℝ) 1

def entry {I : Type*} (z : Cube I) (i j : I) : ℝ := z (i,j)

def pairing {I : Type*} {m n : ℕ} (K : I → I → ℝ) (x : Fin m → I) (a : Fin m → ℝ)
    (y : Fin n → I) (b : Fin n → ℝ) : ℝ := ∑ i, ∑ j, a i*b j*K (x i) (y j)

structure Correlation {I : Type*} (K : I → I → ℝ) : Prop where
  unit : ∀ i, K i i = 1
  symm : ∀ i j, K i j = K j i
  psd : ∀ {n : ℕ} (x : Fin n → I) (a : Fin n → ℝ), 0 ≤ pairing K x a x a

theorem integral_gram {X I : Type*} [MeasurableSpace X] (μ : Measure X) (z : I → X → ℝ)
    (prodInt : ∀ i j, Integrable (fun u => z i u*z j u) μ) {m n : ℕ}
    (x : Fin m → I) (a : Fin m → ℝ) (y : Fin n → I) (b : Fin n → ℝ) :
    pairing (fun i j => ∫ u, z i u*z j u ∂μ) x a y b =
      ∫ u, (∑ i, a i*z (x i) u)*(∑ j, b j*z (y j) u) ∂μ := by
  let f := fun (i : Fin m) (j : Fin n) (u : X) => (a i*b j)*(z (x i) u*z (y j) u)
  have hi (i : Fin m) (j : Fin n) : Integrable (f i j) μ := (prodInt _ _).const_mul _
  calc
    _ = ∑ i, ∑ j, ∫ u, f i j u ∂μ := by simp only [pairing,f,integral_const_mul]
    _ = ∫ u, ∑ i, ∑ j, f i j u ∂μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => hi i j)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with u
      simp only [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      dsimp [f]
      ring

theorem gram_bound {X : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → ℝ)
    (pi : Integrable (fun u => f u*h u) μ)
    (fu : ∫ u, f u^2 ∂μ = 1) (hu : ∫ u, h u^2 ∂μ = 1) :
    |∫ u, f u*h u ∂μ| ≤ 1 := by
  have fi : Integrable (fun u => f u^2) μ := Integrable.of_integral_ne_zero (by rw [fu]; norm_num)
  have hi : Integrable (fun u => h u^2) μ := Integrable.of_integral_ne_zero (by rw [hu]; norm_num)
  have plus : (∫ u, 2*(f u*h u) ∂μ) ≤ ∫ u, f u^2+h u^2 ∂μ :=
    integral_mono (pi.const_mul _) (fi.add hi) fun u => by nlinarith [sq_nonneg (f u-h u)]
  have minus : (∫ u, -(f u^2+h u^2) ∂μ) ≤ ∫ u, 2*(f u*h u) ∂μ :=
    integral_mono (fi.add hi).neg (pi.const_mul _) fun u => by nlinarith [sq_nonneg (f u+h u)]
  rw [integral_const_mul,integral_add fi hi,fu,hu] at plus
  rw [integral_neg,integral_add fi hi,fu,hu,integral_const_mul] at minus
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem corr_gram {X I : Type*} [MeasurableSpace X] (μ : Measure X) (z : I → X → ℝ)
    (prodInt : ∀ i j, Integrable (fun u => z i u*z j u) μ)
    (unit : ∀ i, ∫ u, (z i u)^2 ∂μ = 1) :
    Correlation (fun i j => ∫ u, z i u*z j u ∂μ) where
  unit i := by simpa only [pow_two] using unit i
  symm i j := by simp only [mul_comm (z i _) (z j _)]
  psd x a := by
    rw [integral_gram μ z prodInt]
    apply integral_nonneg
    exact fun u => mul_self_nonneg _

theorem pairing_tendsto {I : Type*} {F : Filter ℕ} (K : ℕ → I → I → ℝ) (L : I → I → ℝ)
    (h : ∀ i j, Tendsto (fun n => K n i j) F (𝓝 (L i j))) {m n : ℕ}
    (x : Fin m → I) (a : Fin m → ℝ) (y : Fin n → I) (b : Fin n → ℝ) :
    Tendsto (fun t => pairing (K t) x a y b) F (𝓝 (pairing L x a y b)) := by
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  exact tendsto_const_nhds.mul (h (x i) (y j))

theorem correlation_limit {I : Type*} (K : ℕ → I → I → ℝ) (cK : ∀ n, Correlation (K n))
    (φ : ℕ → ℕ) (L : I → I → ℝ)
    (conv : ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (𝓝 (L i j))) : Correlation L where
  unit i := by
    apply tendsto_nhds_unique (conv i i)
    rw [show (fun n => K (φ n) i i) = fun _ => (1:ℝ) from funext fun n => (cK _).unit i]
    exact tendsto_const_nhds
  symm i j := by
    apply tendsto_nhds_unique (conv i j)
    rw [show (fun n => K (φ n) i j) = fun n => K (φ n) j i from funext fun n => (cK _).symm i j]
    exact conv j i
  psd x a := by
    have h := pairing_tendsto (fun n => K (φ n)) L conv x a x a
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds h (fun n => (cK _).psd x a)

theorem selected_limit {I : Type*} [Countable I] (K : ℕ → I → I → ℝ)
    (hK : ∀ n i j, |K n i j| ≤ 1) (cK : ∀ n, Correlation (K n)) (S : Set (Cube I))
    (closed : IsClosed S)
    (visits : ∃ᶠ n : ℕ in atTop, (fun ij : I×I => (⟨K n ij.1 ij.2,abs_le.mp (hK n _ _)⟩ : Icc (-1:ℝ) 1)) ∈ S) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ z ∈ S ∧ Correlation (entry z) ∧
      ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (𝓝 (entry z i j)) := by
  let v := fun (n : ℕ) (ij : I×I) => (⟨K n ij.1 ij.2,abs_le.mp (hK n _ _)⟩ : Icc (-1:ℝ) 1)
  obtain ⟨z,hz,φ,strict,cv⟩ := closed.isCompact.tendsto_subseq' (x := v) visits
  have each (i j : I) : Tendsto (fun n => K (φ n) i j) atTop (𝓝 (entry z i j)) :=
    (continuous_subtype_val.comp (continuous_apply (i,j))).continuousAt.tendsto.comp cv
  exact ⟨φ,z,strict,hz,correlation_limit K cK φ (entry z) each,each⟩

theorem joint_limit {I : Type*} [Countable I] (K : ℕ → I → I → ℝ)
    (hK : ∀ n i j, |K n i j| ≤ 1) (cK : ∀ n, Correlation (K n)) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (𝓝 (entry z i j)) := by
  obtain ⟨φ,z,h,_,g,e⟩ := selected_limit K hK cK univ isClosed_univ (Eventually.of_forall (fun _ => mem_univ _)).frequently
  exact ⟨φ,z,h,g,e⟩

end W9061591.WilsonCorrelations
