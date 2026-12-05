import TubeCurve
import TubeWitnessReal

open scoped BigOperators
namespace VegaCycleTubes
open W113Vega13
noncomputable section

def originalCurve (k : Fin 66) (t : ℝ) (v : W113Vega13.Vertex) : ℝ :=
  curve (schedule k).1 t (FlatVega.flatten v)

private theorem matches_energy {k l r : Nat} {f g : Nat → Nat}
    (h : VegaCycleTubes.matches k l r (sparseMixed f g) = true) :
    VegaTransport.form FlatVega.graph (RealBridge.slotVector l f) (RealBridge.slotVector r g)/2 =
      polarizedTarget k (slotValue l) (slotValue r) := by
  unfold RealBridge.slotVector
  rw [RealBridge.form_scaled]
  have eq := matches_polarizedTarget h
  simp only [RealBridge.units, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ = (sparseMixed f g : ℝ) /
        (2*(130*(denominator l : ℝ))*(130*(denominator r : ℝ))) := by
          field_simp [(real_denominator_positive l).ne',(real_denominator_positive r).ne'] <;> ring
    _ = _ := eq

private theorem slot_center (m s : Nat) (hs : s ≤ 4) :
    RealBridge.slotVector s (cap m s) = curve m (slotValue s) := by
  funext i
  simpa only [RealBridge.slotVector,RealBridge.scaled,RealBridge.units,Nat.cast_mul,Nat.cast_ofNat]
    using cap_coordinate m s hs i

/-- On each original induced-five-cycle direction, the closed L1 neighborhood
with radius four times the exact certified energy slack has a sparse half. -/
theorem all_original_tubes (k : Fin 66) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (w : W113Vega13.Vertex → ℝ) (w0 : ∀ v, 0 ≤ w v) (w1 : (∑ v,w v) = 1)
    (hdist : (∑ v, |originalCurve k t v - w v|) ≤ 4*(1/50-directionalCost k t)) :
    W113Vega13.SparseHalf w := by
  obtain ⟨x,_,hv,hl,hr,ht⟩ := select_original_span k t h0 h1
  obtain ⟨lo,hi,fl,fr,ll,lr,rr⟩ := valid_data hv
  have hab := slotValue_lt lo hi
  have par := VegaTube.interval_parameter hab hl hr
  obtain ⟨cm₀,hm₀,box₀⟩ := RealBridge.fits_real fl
  obtain ⟨cm₁,hm₁,box₁⟩ := RealBridge.fits_real fr
  let v := FlatVega.weights w
  have vm : (∑ i, v i) = 1 := (FlatVega.flatten.symm.sum_comp w).trans w1
  have vd : (∑ i, |curve (schedule k).1 t i - v i|) ≤ 4*(1/50-directionalCost k t) := by
    have d := (FlatVega.flatten.symm.sum_comp (fun z => |originalCurve k t z - w z|)).le.trans hdist
    simpa only [originalCurve,Equiv.apply_symm_apply,v,FlatVega.weights] using d
  have symm : Symmetric FlatVega.graph := by
    change ∀ i j : Fin 13, FlatVega.graph i j → FlatVega.graph j i
    decide +kernel
  apply FlatVega.sparse_half_of_flat
  obtain ⟨s,hs,hm,hq⟩ := VegaTube.sparse_half_in_tube FlatVega.graph symm _ _ _ _ v
    _ _ _ _ par.1 par.2 cm₀ cm₁ box₀ box₁ hm₀ hm₁
    (matches_energy ll) (matches_energy lr) (matches_energy rr)
    (fun i => w0 _) vm (by
      rw [slot_center _ _ (Nat.le_trans (Nat.le_of_lt lo) hi),slot_center _ _ hi,
        curve_subsegment _ _ _ _ hab,polarized_subsegment _ _ _ _ hab,ht]
      exact vd)
  refine ⟨s,hs,hm,?_⟩
  change 25 * VegaTransport.form FlatVega.graph s s ≤ 1
  linarith only [hq]

end
end VegaCycleTubes
#print axioms VegaCycleTubes.all_original_tubes
