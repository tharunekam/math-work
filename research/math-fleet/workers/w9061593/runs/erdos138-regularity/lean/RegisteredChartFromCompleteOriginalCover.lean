import RegisteredChartFromOriginalIndexModels
import ExactOriginalBoxMass

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Convert a full disjoint cover of the original torus, with at most
half the input marks missed, into the registered single physical
certificate. Steps and side lengths may vary by cell. All successful
local model assignments are allowed to vary from point to point. -/
theorem registered_chart_of_complete_original_cover {p n B J : ℕ} [Fact p.Prime]
    {I : Type*} [Fintype I] [Nonempty I]
    (A exception : Finset (Fin n → ZMod p)) (sub : exception ⊆ A)
    (half : 2*exception.card ≤ A.card) (ξ : (Fin n → ZMod p) → ZMod p)
    {d : ℝ} (nonnegative : 0 ≤ d) (mass : d*(Fintype.card (Fin n → ZMod p) : ℝ) ≤ A.card)
    (K : I → ℕ) (len : I → Fin n → ℕ) (base : I → Fin n → ZMod p) (q : I → ZMod p)
    (positive : ∀ b, 0 < K b) (width : ∀ b, B ≤ K b)
    (lo : ∀ b i, K b ≤ len b i) (hi : ∀ b i, len b i ≤ 2*K b)
    (nz : ∀ b, q b ≠ 0) (fits : ∀ b, (n+1)*(2*K b) ≤ p)
    (drift : ∀ b, 8*((n+1)*(2*K b))*(q b).val ≤ p) (jp : 0 < J)
    (c : I → Fin J → Finset (Fin n) → ZMod p)
    (bij : Function.Bijective (fun z : (b : I) × ((i : Fin n) → Fin (len b i)) =>
      fun i => base z.1 i+q z.1*((z.2 i).val : ZMod p)))
    (models : ∀ b (j : (i : Fin n) → Fin (len b i)),
      (fun i => base b i+q b*((j i).val : ZMod p)) ∈ A \ exception →
      ∃ t, OMA.OriginalMultiaffine.evaluate (c b t) (fun i => ((j i).val : ZMod p)) =
        ξ (fun i => base b i+q b*((j i).val : ZMod p))) :
    ∃ C : OriginalChartCertificate p n B A ξ (d/(2:ℝ)^(n+1)),
      C.cellCount=1 ∧ C.alternatives=J := by
  classical
  let Cell (b : I) := (i : Fin n) → Fin (len b i)
  let place (z : (b : I) × Cell b) (i : Fin n) := base z.1 i+q z.1*((z.2 i).val : ZMod p)
  let kept (b : I) := univ.filter (fun j : Cell b => place ⟨b,j⟩ ∈ A \ exception)
  have totalVol : (∑ b, (Fintype.card (Cell b) : ℝ)) = (Fintype.card (Fin n → ZMod p) : ℝ) := by
    simpa using sum_over_actual_dependent_cells place bij (fun _ => (1 : ℝ))
  have totalMarks : (∑ b, ((kept b).card : ℝ)) = ((A \ exception).card : ℝ) := by
    simpa [kept,Finset.sum_boole] using sum_over_actual_dependent_cells place bij
      (fun x => if x ∈ A \ exception then (1:ℝ) else 0)
  have retained : (A.card : ℝ)/2 ≤ ((A \ exception).card : ℝ) := by
    rw [card_sdiff_of_subset sub, Nat.cast_sub (card_le_card sub)]
    have realLoss : 2*(exception.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast half
    linarith
  have total : (d/2)*(∑ b, (Fintype.card (Cell b) : ℝ)) ≤ ∑ b, ((kept b).card : ℝ) := by
    rw [totalVol, totalMarks, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right mass (by norm_num : (0:ℝ) ≤ 2)).trans retained
  have existsBox : ∃ b, (d/2)*(Fintype.card (Cell b) : ℝ) ≤ ((kept b).card : ℝ) := by
    by_contra! bad
    have e := Finset.sum_lt_sum (s := univ) (fun i _ => (bad i).le)
      ⟨Classical.choice (inferInstance : Nonempty I), mem_univ _, bad _⟩
    rw [← Finset.mul_sum] at e
    exact (not_lt_of_ge total) e
  obtain ⟨b, local⟩ := existsBox
  have pulled := registered_chart_of_original_index_models A ξ (base b) (q b) (nz b)
    (positive b) (width b) (fits b) (drift b) (len b) (lo b) (hi b) (kept b)
    (div_nonneg nonnegative (by norm_num)) local jp (c b)
    (fun j hj => (mem_sdiff.mp (mem_filter.mp hj).2).1)
    (fun j hj => models b j (mem_filter.mp hj).2)
  simpa only [div_div, pow_succ, mul_comm (2:ℝ)] using pulled

end E138Regularity.Higher
