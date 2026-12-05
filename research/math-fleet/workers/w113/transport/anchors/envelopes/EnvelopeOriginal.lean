import EnvelopeNumbers
import EnvelopeNormalization
import EnvelopeTransfer
import H1Bridge

open scoped BigOperators
open Finset N3Anchor

namespace N3Envelope
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem sparse_half_near_enlarged_anchor {g : List Anchor} (hg : g ∈ N3Anchor.groups)
    {a : Anchor} (ha : a ∈ g) (v : Fin 13 → ℝ) (hv : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1)
    (hr : (∑ i, |vector a.denominator a.center i-v i|) ≤ 4/105) :
    ∃ t : Fin 13 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ v i) ∧ (∑ i, t i) = 1/2 ∧
      VegaTransport.form G t t ≤ 1/25 := by
  obtain ⟨e, he⟩ := witness_of_mem hg ha
  have old := N3Anchor.valid_of_mem hg ha
  simp only [N3Anchor.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at old
  obtain ⟨⟨⟨⟨⟨⟨hd, _⟩, _⟩, hmassw⟩, _⟩, _⟩, _⟩ := old
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he
  obtain ⟨⟨⟨hk, hcap⟩, hmass⟩, hcost⟩ := he
  have hd' : 0 < (a.denominator:ℝ) := by exact_mod_cast hd
  have hk' : 0 < (e.scale:ℝ) := by exact_mod_cast hk
  have hD : 0 < (e.scale:ℝ)*a.denominator := mul_pos hk' hd'
  let w := vector a.denominator a.center
  let u := vector (e.scale*a.denominator) e.numerator
  have hu : ∀ i, 0 ≤ u i := by intro i; dsimp [u, vector]; positivity
  have huw : ∀ i, u i ≤ w i := by
    intro i
    have raw := hcap i.val (List.mem_range.mpr i.isLt)
    have hi : (coord e.numerator i.val : ℝ) ≤ (e.scale:ℝ) * coord a.center i.val := by exact_mod_cast raw
    change (coord e.numerator i.val : ℝ) / ((e.scale*a.denominator : Nat):ℝ) ≤
      (coord a.center i.val : ℝ) / (a.denominator:ℝ)
    rw [Nat.cast_mul, div_le_div_iff₀ hD hd']
    nlinarith only [mul_le_mul_of_nonneg_right hi hd'.le]
  have hw : (∑ i, w i)=1 := by
    change (∑ i, vector a.denominator a.center i)=1
    rw [real_mass, hmassw, div_self hd'.ne']
  have hm : (109:ℝ)/210 ≤ ∑ i, u i := by
    change (109:ℝ)/210 ≤ ∑ i, vector (e.scale*a.denominator) e.numerator i
    rw [real_mass, Nat.cast_mul, le_div_iff₀ hD]
    have h : (109:ℝ)*((e.scale:ℝ)*a.denominator) ≤ 210*(mass e.numerator:ℝ) := by exact_mod_cast hmass
    linarith
  have hq : VegaTransport.form G u u ≤ 1/25 := by
    change VegaTransport.form G (vector (e.scale*a.denominator) e.numerator)
      (vector (e.scale*a.denominator) e.numerator) ≤ 1/25
    rw [real_cost, Nat.cast_mul, div_le_iff₀ (sq_pos_of_pos hD)]
    have h : (25:ℝ)*(orderedCost e.numerator:ℝ) ≤ ((e.scale:ℝ)*a.denominator)^2 := by exact_mod_cast hcost
    linarith
  have hrad : (∑ i, |w i-v i|) ≤ 2*(∑ i, u i)-1 := by
    change (∑ i, |w i-v i|) ≤ 4/105 at hr
    linarith
  obtain ⟨t, ht, ht1, htq⟩ := VegaTransport.sparse_half_of_envelope G w u v hu huw hv hw hv1 hrad
  exact ⟨t, ht, ht1, htq.trans hq⟩

set_option maxRecDepth 100000 in
private theorem graph_agrees : ∀ i j : Fin 13, G i j ↔ W113Vega13.FlatVega.graph i j := by
  decide +kernel

theorem original_sparse_half_near_enlarged_anchor {g : List Anchor} (hg : g ∈ N3Anchor.groups)
    {a : Anchor} (ha : a ∈ g) (w : W113Vega13.Vertex → ℝ) (hw : W113Vega13.Admissible w)
    (hr : (∑ i, |vector a.denominator a.center i-W113Vega13.FlatVega.weights w i|) ≤ 4/105) :
    W113Vega13.SparseHalf w := by
  apply W113Vega13.FlatVega.sparse_half_of_flat
  obtain ⟨t,hc,ht,hq⟩ := sparse_half_near_enlarged_anchor hg ha (W113Vega13.FlatVega.weights w)
    (fun i => hw.nonneg (W113Vega13.FlatVega.flatten.symm i))
    (W113Vega13.FlatVega.weights_mass w hw) hr
  refine ⟨t,hc,ht,?_⟩
  have he : VegaTransport.form G t t = W113Vega13.AffineSelectors.energy W113Vega13.FlatVega.graph t := by
    unfold VegaTransport.form W113Vega13.AffineSelectors.energy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [graph_agrees i j]
  rw [← he]
  linarith

end N3Envelope
#check @N3Envelope.original_sparse_half_near_enlarged_anchor
#print axioms N3Envelope.sparse_half_near_enlarged_anchor
#print axioms N3Envelope.original_sparse_half_near_enlarged_anchor
