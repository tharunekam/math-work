import W863JetGraph
import W863LowerDimensionalImage

/-! Staged integration, not native verified. A single global coefficient
vector avoids every singular jet in a countable atlas, even with
chart-dependent coefficient orderings. -/
namespace W863JetGraph

theorem exists_global_nonsingular_jet_w863 {d m : ℕ}
    {ι : Type*} [Countable ι]
    (U : ι → Set (Fin d → ℂ))
    (f : ι → (Fin d → ℂ) → Fin m → ℂ)
    (D : ι → (Fin d → ℂ) → Fin d → Fin m → ℂ)
    (toGlobal toLocal : ι → Coeff d m → Coeff d m)
    (hU : ∀ a, IsOpen (U a))
    (hf : ∀ a, DifferentiableOn ℝ (f a) (U a))
    (hD : ∀ a l i, DifferentiableOn ℝ (fun z => D a z l i) (U a))
    (hGlobal : ∀ a, Differentiable ℝ (toGlobal a))
    (hInv : ∀ a y, toGlobal a (toLocal a y) = y) :
    ∃ y : Coeff d m, ∀ a z, z ∈ U a →
      ¬ SingularJet z (f a z) (D a z) (toLocal a y) := by
  let V : ι → Set ((Fin d → ℂ) × (Fin m → ℂ)) :=
    fun a => Prod.fst ⁻¹' U a
  let G : ι → ((Fin d → ℂ) × (Fin m → ℂ)) → Coeff d m :=
    fun a x => toGlobal a (jetParam x.1 (f a x.1) (D a x.1) x.2)
  have hV : ∀ a, IsOpen (V a) := by
    intro a
    exact (hU a).preimage continuous_fst
  have hG : ∀ a, DifferentiableOn ℝ (G a) (V a) := by
    intro a
    have hj := jetParam_differentiableOn (U a) (f a) (D a) (hf a) (hD a)
    have ht : DifferentiableOn ℝ (toGlobal a) Set.univ :=
      (hGlobal a).differentiableOn
    exact ht.comp hj (fun _ _ => Set.mem_univ _)
  obtain ⟨y, hy⟩ :=
    OMA.R_wp_hodge_conjecture_R2.exists_outside_product_charts_w863 V G hV hG
  refine ⟨y, ?_⟩
  intro a z hz hs
  obtain ⟨b, hb⟩ := (singularJet_iff_exists z (f a z) (D a z) (toLocal a y)).mp hs
  apply hy a
  refine ⟨(z, b), ?_, ?_⟩
  · exact hz
  · change toGlobal a (jetParam z (f a z) (D a z) b) = y
    rw [hb, hInv]

end W863JetGraph
