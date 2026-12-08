import ObservedOriginalSmallDifference
import ObservedProjectionGrowth
import WeightedVerticalDefectCount

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

open OMA.AP4Counting

/-- A polynomial bound on the *actual* six-sum vertical defect set of one
common-probe row. The finite-output dimension and smallest atom never enter.
All retained vertices still carry the original observed right subweight. -/
theorem actual_observed_vertical_defects {Z V : Type*} [Fintype Z] [Fintype V]
    [AddCommGroup Z] [AddCommGroup V] [DecidableEq Z] [DecidableEq V]
    (μ : Z × V → ℝ) (s : Fin 4096 → Z × V) {e : ℝ} (ep : 0 < e) (ecap : e ≤ 1)
    (np : ∀ i, 0 ≤ μ i) (cp : ∀ i, μ i ≤ 1) (tot : (∑ i, μ i) ≤ Fintype.card Z)
    (marg : ∀ z, (∑ v, μ (z,v)) ≤ 1) (good : goodRawProbe μ e s)
    (leftMass : (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, probeLeft μ (e/16) i)
    (rightMass : (e^2/32)*(Fintype.card Z:ℝ) ≤ ∑ i, (μ i)^2) :
    let p := (Fintype.card Z:ℝ)
    let δ := e^2/32
    let ε := δ^4194304
    let τ := δ^4096*δ
    let N := ⌈16384/τ^8⌉₊
    let Y := observedOriginalWeight μ s
    let b := ∑ x, Y x
    ∃ C : Finset (Z × V), (∀ x ∈ C, 0 < Y x) ∧
      (∑ x : Z × V, if x ∈ C then 0 else Y x) ≤ ε*b ∧
      τ*p/4 ≤ ((C.image Prod.fst).card:ℝ) ∧
      (C-C).card ≤ N*C.card ∧ C.card ≤ N*(C.image Prod.fst).card ∧
      (horizontalFiber (6 • C-6 • C) 0).card ≤ N^14 := by
  classical
  intro p δ ε τ N Y b
  have pp : 0 < p := by exact_mod_cast Fintype.card_pos
  have dp : 0 < δ := div_pos (pow_pos ep _) (by norm_num)
  have ds : δ ≤ 1/32 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa using pow_le_pow_left₀ ep.le ecap 2
  have tp : 0 < τ := mul_pos (pow_pos dp _) dp
  have es : ε ≤ 1/2 := by
    have h := pow_le_pow_of_le_one dp.le (by linarith : δ ≤ 1) (show (1:ℕ) ≤ 4194304 by decide)
    rw [pow_one] at h
    dsimp only [ε]
    linarith
  obtain ⟨mass,ycap,C,live,loss,paths⟩ := weighted_core_on_shared_probe μ s ep ecap np cp tot good leftMass rightMass
  have mass' : τ*p/2 ≤ b := by
    apply le_trans _ mass
    dsimp only [τ]; ring_nf
  have bp : 0 < b := (by positivity : 0 < τ*p/2).trans_le mass'
  have keep := retained_weight_after_cut Y C (b := b) rfl loss
  have projection := retained_weight_le_physical_projection μ Y C np (fun x => (ycap x).2) marg
  have proj : b/2 ≤ ((C.image Prod.fst).card:ℝ) := by
    apply le_trans _ (keep.trans projection)
    nlinarith [mul_nonneg (show 0 ≤ 1/2-ε by linarith) bp.le]
  have cpos : 0 < (C.card:ℝ) := by
    have adj : ((C.image Prod.fst).card:ℝ) ≤ (C.card:ℝ) := by exact_mod_cast card_image_le
    linarith
  have ne : C.Nonempty := card_pos.mp (by exact_mod_cast cpos)
  obtain ⟨a,ha⟩ := ne
  have size : C.card ≤ (C-C).card := by
    apply card_le_card_of_injOn (fun x => x-a)
    · intro x hx
      exact sub_mem_sub hx ha
    · intro x _ y _ h
      simpa only [sub_add_cancel] using congrArg (fun u => u+a) h
  have ratios := normalized_core_ratios pp tp mass' proj
    (by exact_mod_cast (card_image_le : (C.image Prod.fst).card ≤ C.card))
    (by exact_mod_cast size) paths (Nat.cast_nonneg _)
  have ceiling : 16384/τ^8 ≤ (N:ℝ) := Nat.le_ceil _
  have small : (C-C).card ≤ N*C.card := by exact_mod_cast
    ratios.1.trans (mul_le_mul_of_nonneg_right ceiling (Nat.cast_nonneg _))
  have count : C.card ≤ N*(C.image Prod.fst).card := by exact_mod_cast
    ratios.2.trans (mul_le_mul_of_nonneg_right ceiling (Nat.cast_nonneg _))
  refine ⟨C,live,loss,by linarith,small,count,?_⟩
  exact_mod_cast multivalued_vertical_defect_bound C ne (N:ℚ≥0)
    (by exact_mod_cast small) (by exact_mod_cast count) 6

end E138Regularity.PhysicalProbeSampling
