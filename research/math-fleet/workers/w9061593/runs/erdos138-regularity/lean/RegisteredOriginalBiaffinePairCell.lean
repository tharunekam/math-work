import AffinePhysicalModelCoordinates
import RegisteredChartFromOriginalIndexModels

open Finset E138Regularity.Higher OMA.OriginalMultiaffine

namespace E138Regularity.PhysicalProbeSampling

/-- Reparametrize the vertical coordinate by any affine progression and
write the resulting original-field biaffine formula as the registered
four-mask coefficient table. No choices depend on a marked site. -/
theorem original_biaffine_mask_table {K : Type*} [CommRing K]
    (a b c d height stride : K) :
    ∃ C : Finset (Fin 2) → K, ∀ x : Fin 2 → K,
      evaluate C x=a+x 0*b+(height+stride*x 1)*c+(x 0*(height+stride*x 1))*d := by
  classical
  let mask : Fin 4 → Finset (Fin 2) := ![∅,{0},{1},{0,1}]
  let weight : Fin 4 → K := ![a+height*c,b+height*d,stride*c,stride*d]
  obtain ⟨C,all⟩ := collect_masks mask weight
  refine ⟨C,fun x => ?_⟩
  rw [all]
  have distinct : (0 : Fin 2)≠1 := by decide
  simp [Fin.sum_univ_succ,mask,weight,distinct] <;> ring

/-- Turn every original paired-height cell into the actual registered
planar chart. All alternatives use its single physical step, and every
component is evaluated at the same marked site. The vertical start and
stride record the last inherited residue-class refinement. -/
theorem registered_chart_from_original_biaffine_pair_cells {p K B J : ℕ} [Fact p.Prime]
    (A : Finset (Fin 2 → ZMod p)) (ξ : (Fin 2 → ZMod p) → ZMod p)
    (base : Fin 2 → ZMod p) (q : ZMod p) (nz : q≠0) (kp : 0<K) (width : B≤K)
    (large : (2+1)*(2*K)≤p) (small : 8*((2+1)*(2*K))*q.val≤p)
    (len : Fin 2 → ℕ) (lo : ∀ i, K≤len i) (hi : ∀ i, len i≤2*K)
    (marked : Finset ((i : Fin 2) → Fin (len i))) {δ : ℝ} (nonneg : 0≤δ)
    (mass : δ*(Fintype.card ((i : Fin 2) → Fin (len i)):ℝ)≤marked.card)
    (jp : 0<J) (a b c d : Fin J → ZMod p) (height stride : ZMod p)
    (original : ∀ x ∈ marked, (fun i => base i+q*((x i).val:ZMod p)) ∈ A)
    (agrees : ∀ x ∈ marked, ∃ j : Fin J,
      ξ (fun i => base i+q*((x i).val:ZMod p))=
        a j+((x 0).val:ZMod p)*b j+(height+stride*((x 1).val:ZMod p))*c j+
        (((x 0).val:ZMod p)*(height+stride*((x 1).val:ZMod p)))*d j) :
    ∃ C : OriginalChartCertificate p 2 B A ξ (δ/(2:ℝ)^2),
      C.cellCount=1 ∧ C.alternatives=J := by
  choose tables formula using fun j => original_biaffine_mask_table (a j) (b j) (c j) (d j) height stride
  apply registered_chart_of_original_index_models A ξ base q nz kp width large small len lo hi
    marked nonneg mass jp tables original
  intro x hx
  obtain ⟨j,hj⟩ := agrees x hx
  exact ⟨j,(formula j (fun i => ((x i).val:ZMod p))).trans hj.symm⟩

end E138Regularity.PhysicalProbeSampling
