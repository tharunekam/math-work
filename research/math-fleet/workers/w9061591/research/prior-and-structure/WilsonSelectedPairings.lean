import WilsonCorrelationLimits

namespace W9061591.WilsonCorrelations
open Filter Set MeasureTheory
open scoped Topology BigOperators

theorem selected_pairing {I : Type*} [Countable I] (K : ℕ → I → I → ℝ)
    (hK : ∀ n i j, |K n i j| ≤ 1) (cK : ∀ n, Correlation (K n))
    {m n : ℕ} (x : Fin m → I) (a : Fin m → ℝ) (y : Fin n → I) (b : Fin n → ℝ)
    {ε : ℝ} (visits : ∃ᶠ k : ℕ in atTop, ε ≤ |pairing (K k) x a y b|) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      ε ≤ |pairing (entry z) x a y b| ∧
      ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (𝓝 (entry z i j)) := by
  let S : Set (Cube I) := {z | ε ≤ |pairing (entry z) x a y b|}
  have hS : IsClosed S := by
    apply isClosed_le continuous_const
    apply Continuous.abs
    unfold pairing entry
    fun_prop
  obtain ⟨φ,z,hφ,hz,g,e⟩ := selected_limit K hK cK S hS visits
  exact ⟨φ,z,hφ,g,hz,e⟩

theorem nonzero_pairing_iff {I : Type*} [Countable I] (K : ℕ → I → I → ℝ)
    (hK : ∀ n i j, |K n i j| ≤ 1) (cK : ∀ n, Correlation (K n))
    {m n : ℕ} (x : Fin m → I) (a : Fin m → ℝ) (y : Fin n → I) (b : Fin n → ℝ) :
    (∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      pairing (entry z) x a y b ≠ 0 ∧
      ∀ i j, Tendsto (fun n => K (φ n) i j) atTop (𝓝 (entry z i j))) ↔
    ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ k : ℕ in atTop, ε ≤ |pairing (K k) x a y b| := by
  constructor
  · rintro ⟨φ,z,hφ,_,hne,each⟩
    let A := |pairing (entry z) x a y b|
    have ha : 0 < A := abs_pos.mpr hne
    have h := (pairing_tendsto (fun n => K (φ n)) (entry z) each x a y b).abs
    obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (Ioi_mem_nhds (half_lt_self ha)))
    refine ⟨A/2,half_pos ha,frequently_atTop.mpr ?_⟩
    intro t
    exact ⟨φ (max N t),(le_max_right N t).trans (hφ.id_le _),(hN _ (le_max_left N t)).le⟩
  · rintro ⟨ε,pos,visits⟩
    obtain ⟨φ,z,hφ,all,sep,cv⟩ := selected_pairing K hK cK x a y b visits
    exact ⟨φ,z,hφ,all,abs_pos.mp (pos.trans_le sep),cv⟩

theorem selected_positive {I : Type*} [Countable I] (K : ℕ → I → I → ℝ)
    (hK : ∀ n i j, |K n i j| ≤ 1) (cK : ∀ n, Correlation (K n)) (i j : I)
    {ε : ℝ} (visits : ∃ᶠ k : ℕ in atTop, ε ≤ K k i j) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧
      ε ≤ entry z i j ∧ ∀ a b, Tendsto (fun n => K (φ n) a b) atTop (𝓝 (entry z a b)) := by
  let S : Set (Cube I) := {z | ε ≤ entry z i j}
  have hS : IsClosed S := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_apply (i,j)))
  obtain ⟨φ,z,hφ,hz,g,e⟩ := selected_limit K hK cK S hS visits
  exact ⟨φ,z,hφ,g,hz,e⟩

theorem squared_increment {X : Type*} [MeasurableSpace X] (μ : Measure X) (f h : X → ℝ)
    (fi : Integrable (fun u => f u^2) μ) (hi : Integrable (fun u => h u^2) μ)
    (pi : Integrable (fun u => f u*h u) μ) (fu : ∫ u, f u^2 ∂μ = 1)
    (hu : ∫ u, h u^2 ∂μ = 1) :
    ∫ u, (f u-h u)^2 ∂μ = 2-2*∫ u, f u*h u ∂μ := by
  calc
    _ = ∫ u, (f u^2+h u^2)-2*(f u*h u) ∂μ := integral_congr_ae
      (Eventually.of_forall fun u => by ring)
    _ = _ := by rw [integral_sub (fi.add hi) (pi.const_mul _),integral_add fi hi,integral_const_mul,fu,hu]; ring

theorem selected_from_increment {I : Type*} [Countable I] (X : ℕ → Type*)
    [∀ k, MeasurableSpace (X k)] (μ : (k : ℕ) → Measure (X k)) (Z : (k : ℕ) → I → X k → ℝ)
    (int : ∀ k i j, Integrable (fun u => Z k i u * Z k j u) (μ k))
    (unit : ∀ k i, ∫ u, Z k i u ^ 2 ∂μ k = 1)
    (bound : ∀ k i j, |∫ u, Z k i u * Z k j u ∂μ k| ≤ 1)
    (i j : I) {ε : ℝ} (visits : ∃ᶠ k : ℕ in atTop, (∫ u, (Z k i u-Z k j u)^2 ∂μ k) ≤ 2-2*ε) :
    ∃ (φ : ℕ → ℕ) (z : Cube I), StrictMono φ ∧ Correlation (entry z) ∧ ε ≤ entry z i j ∧
      ∀ a b, Tendsto (fun n => ∫ u, Z (φ n) a u * Z (φ n) b u ∂μ (φ n)) atTop (𝓝 (entry z a b)) := by
  apply selected_positive _ bound (fun k => corr_gram (μ k) (Z k) (int k) (unit k)) i j
  apply visits.mono
  intro k hk
  rw [squared_increment (μ k) (Z k i) (Z k j) (by simpa only [pow_two] using int k i i)
    (by simpa only [pow_two] using int k j j) (int k i j) (unit k i) (unit k j)] at hk
  linarith

end W9061591.WilsonCorrelations
