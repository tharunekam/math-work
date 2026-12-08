import RegisteredChartFromActualRectangle
import AffinePhysicalModelCoordinates

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- The higher-dimensional local geometry may return a coefficient list
in its ordinary index variables. This yields the exact registered
physical certificate with precisely the original list length. -/
theorem registered_chart_of_original_index_models {p n K B J : ℕ} [Fact p.Prime]
    (A : Finset (Fin n → ZMod p)) (ξ : (Fin n → ZMod p) → ZMod p)
    (base : Fin n → ZMod p) (q : ZMod p) (nz : q ≠ 0) (kp : 0 < K) (width : B ≤ K)
    (large : (n+1)*(2*K) ≤ p) (small : 8*((n+1)*(2*K))*q.val ≤ p)
    (len : Fin n → ℕ) (lo : ∀ i, K ≤ len i) (hi : ∀ i, len i ≤ 2*K)
    (marked : Finset ((i : Fin n) → Fin (len i))) {d : ℝ} (nonneg : 0 ≤ d)
    (density : d*(Fintype.card ((i : Fin n) → Fin (len i)) : ℝ) ≤ marked.card)
    (jp : 0 < J) (c : Fin J → Finset (Fin n) → ZMod p)
    (original : ∀ x ∈ marked, (fun i => base i+q*((x i).val : ZMod p)) ∈ A)
    (modeled : ∀ x ∈ marked, ∃ a, OMA.OriginalMultiaffine.evaluate (c a)
      (fun i => ((x i).val : ZMod p)) = ξ (fun i => base i+q*((x i).val : ZMod p))) :
    ∃ C : OriginalChartCertificate p n B A ξ (d/(2:ℝ)^n),
      C.cellCount=1 ∧ C.alternatives=J := by
  classical
  choose C transport using fun a : Fin J =>
    OMA.OriginalMultiaffine.index_model_on_physical_coordinates (c a) base
      (fun _ => q) (fun _ => nz)
  apply registered_chart_of_actual_rectangle A ξ base q nz kp width large small
    len lo hi marked nonneg density jp C original
  intro x hx
  obtain ⟨a, agree⟩ := modeled x hx
  refine ⟨a, ?_⟩
  exact (transport a (fun i => ((x i).val : ZMod p))).trans agree

end E138Regularity.Higher
