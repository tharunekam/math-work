import TriangleHalfTransfer
import CycleRayBalls
import Batteries.Tactic.OpenPrivate

open scoped BigOperators
namespace VegaCycleBalls
open W113Vega13
open private scaled_mass scaled_energy from CycleRayBalls
set_option maxRecDepth 120000
set_option maxHeartbeats 0

noncomputable def triangleRadius (e : Entry) : ℝ :=
  match e.family with
  | .two => 32/993
  | .one => 121/6079
  | .three => 31/669

private theorem new_budget (e : Entry) :
    triangleRadius e ≤ 1/2 ∧ triangleRadius e/4-(triangleRadius e)^2/4 ≤ radius e/4 := by
  cases e with
  | mk m f full pivot residual =>
    cases f <;> norm_num [triangleRadius,radius,cfg,constants]

private theorem original_symmetric : ∀ i j : V, FlatVega.graph i j ↔ FlatVega.graph j i := by
  decide +kernel
private theorem original_triangle_free : ∀ i j k : V,
    FlatVega.graph i j → FlatVega.graph i k → ¬FlatVega.graph j k := by decide +kernel

/-- All original 66 five-cycle centers with the larger closed radii certified
by independence of every neighborhood in the registered Vega graph. -/
theorem all_triangle_enlarged_balls (k : Fin 66) (w : W113Vega13.Vertex → ℝ)
    (w0 : ∀ v, 0 ≤ w v) (w1 : (∑ v,w v) = 1)
    (hdist : (∑ v, |originalCenter k v - w v|) ≤ triangleRadius (entry k)) :
    W113Vega13.SparseHalf w := by
  let e := entry k
  obtain ⟨hd,hr,hcap,hcm,hhm,_hexact,hmargin⟩ := entries_valid k
  have D : (0:ℝ) < (cfg e).denom := by exact_mod_cast hd
  have R : (0:ℝ) < (cfg e).rd := by exact_mod_cast hr
  have cMass : (∑ i, center e i) = 1 := by
    change (∑ i, scaled (cfg e).denom (capN e) i) = 1
    rw [scaled_mass, show (∑ i, capN e i) = (cfg e).denom from hcm, div_self D.ne']
  have hMass : (∑ i, half e i) = 1/2 := by
    have eq : (2:ℝ) * ((∑ i, halfN e i : ℕ) : ℝ) = ((cfg e).denom : ℝ) := by exact_mod_cast hhm
    change (∑ i, scaled (cfg e).denom (halfN e) i) = 1/2
    rw [scaled_mass, div_eq_iff D.ne']
    linarith
  have feasible (i : V) : 0 ≤ half e i ∧ half e i ≤ center e i := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) D.le,div_le_div_of_nonneg_right ?_ D.le⟩
    exact_mod_cast hcap i
  have gap : VegaTransport.form FlatVega.graph (half e) (half e) + radius e / 2 = 1/25 := by
    have hm : (50:ℝ)*(cfg e).rd*(natEnergy (halfN e):ℝ) +
        25*(cfg e).rn*((cfg e).denom:ℝ)^2 = 2*(cfg e).rd*((cfg e).denom:ℝ)^2 := by
      exact_mod_cast hmargin
    unfold half radius
    rw [scaled_energy]
    field_simp [D.ne', R.ne'] <;> nlinarith only [hm]
  let v := FlatVega.weights w
  have vm : (∑ i, v i) = 1 := (FlatVega.flatten.symm.sum_comp w).trans w1
  have vd : (∑ i, |center e i - v i|) ≤ triangleRadius e := by
    have dist := (FlatVega.flatten.symm.sum_comp (fun z => |originalCenter k z - w z|)).le.trans hdist
    simpa only [originalCenter,Equiv.apply_symm_apply,v,FlatVega.weights,e] using dist
  have bounds := new_budget e
  obtain ⟨s,hfit,hsum,hq⟩ := VegaTransport.triangle_half_transfer FlatVega.graph
    original_symmetric original_triangle_free (center e) (half e) v
    (fun i => (feasible i).1) (fun i => (feasible i).2) (fun i => w0 _)
    cMass vm hMass (triangleRadius e) vd bounds.1
  apply FlatVega.sparse_half_of_flat
  refine ⟨s,hfit,hsum,?_⟩
  change 25 * VegaTransport.form FlatVega.graph s s ≤ 1
  linarith only [hq,bounds.2,gap]

end VegaCycleBalls
#print axioms VegaCycleBalls.all_triangle_enlarged_balls
