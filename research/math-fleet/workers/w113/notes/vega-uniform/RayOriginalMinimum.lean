import RayAllOriginalPolicies
import RayMaskTraversal
import RayGraphInsert
import RayLeafLower
import RayUpper

open scoped BigOperators
namespace VegaRayPolicies.ExactPath
open W113Vega13
open W113Vega13.AffineSelectors (energy)
open VegaC00Sharp (ray)
open GraphCounts (V statistics)
noncomputable section

private theorem initial_counts (p : V) : maskCounts 0 p = empty := by
  have hf : (fun i : V => VegaC00Primitive.bit 0 i.val) = (fun _ => false) := by
    funext i
    exact (MaskBits.primitive_bit 0 i.val).trans (Nat.zero_testBit i.val)
  simp [maskCounts,hf,VegaRayEndpoint.highFull,VegaRayEndpoint.lowFull,statistics,GraphCounts.upperNat,empty]

theorem every_physical_policy (p : V) (b : V → Bool) (hp : b p=false) :
    leaf (statistics (VegaRayEndpoint.highFull b) (VegaRayEndpoint.lowFull b) p) p.val=true := by
  let full := MaskBits.extendFlags b
  let endMask := MaskTraversal.ending p.val full 13 0
  have step (i m : Nat) (hi : i<13) (_ : i≠p.val) (h : 2^(i+1) ∣ m) :
      maskCounts (m+2^i) p = insert (maskCounts m p) p.val i m :=
    maskCounts_insert m p ⟨i,hi⟩ h
  have visited := MaskTraversal.follow_statistics p.val full 13 (fun m => maskCounts m p)
    step 13 0 (Nat.le_refl _) (Nat.dvd_zero _)
  have flags : (fun i : V => VegaC00Primitive.bit endMask i.val) = b :=
    funext (MaskTraversal.original_flags p b hp)
  have same : maskCounts endMask p =
      statistics (VegaRayEndpoint.highFull b) (VegaRayEndpoint.lowFull b) p := by
    unfold maskCounts
    rw [flags]
  rw [initial_counts] at visited
  have pass := all_original_policy_checks p full
  rw [visited] at pass
  exact same ▸ pass

private theorem capacity_cases : ∀ i : V,
    VegaC00Primitive.capacity0 i.val=0 ∨ VegaC00Primitive.capacity0 i.val=1 := by decide +kernel

private theorem pivot_scaled (p : V) (t : ℝ) :
    130*ray t p = Semantics.pivotCap p.val t := by
  rcases capacity_cases p with h | h <;>
    simp [VegaRayEndpoint.ray_scaled,Semantics.pivotCap,h] <;> ring

theorem flat_lower (t : ℝ) (h0 : 0≤t) (h1 : t≤1)
    (s : V → ℝ) (hs : ∀ i,0≤s i ∧ s i≤ray t i) (hm : (∑ i,s i)=1/2) :
    Semantics.minimumCost t ≤ energy FlatVega.graph s/2 := by
  obtain ⟨p,b,hp,he⟩ := VegaRayEndpoint.flat_half_to_policy t s hs hm
  let counts := statistics (VegaRayEndpoint.highFull b) (VegaRayEndpoint.lowFull b) p
  have scale : 130*VegaRayEndpoint.residual t b = Semantics.residual counts t :=
    VegaRayEndpoint.residual_scaled t p b
  have r0 : 0≤Semantics.residual counts t := by
    rw [← scale]
    exact mul_nonneg (by norm_num) hp.residual_nonneg
  have rc : Semantics.residual counts t ≤ Semantics.pivotCap p.val t := by
    rw [← scale,← pivot_scaled]
    exact mul_le_mul_of_nonneg_left hp.residual_le (by norm_num)
  have lower := Semantics.leaf_unordered_lower counts p.val t
    (every_physical_policy p b hp.pivot_false) h0 h1 r0 rc
  have value : energy FlatVega.graph (VegaRayEndpoint.selector t p b)/2 =
      Semantics.unorderedCost counts t := by
    change VegaTransport.form FlatVega.graph (VegaRayEndpoint.selector t p b)
      (VegaRayEndpoint.selector t p b)/2 = _
    rw [VegaRayEndpoint.selector_as_count_half _ _ _ hp.pivot_false,
      GraphCounts.original_half_energy,scale]
    rfl
  rw [← value] at lower
  exact lower.trans (div_le_div_of_nonneg_right he (by norm_num))

theorem original_lower (t : ℝ) (h0 : 0≤t) (h1 : t≤1)
    (s : Vertex → ℝ) (hs : ∀ v,0≤s v ∧ s v≤ray t (FlatVega.flatten v)) (hm : (∑ v,s v)=1/2) :
    Semantics.minimumCost t ≤ energy Adj s/2 := by
  let x := fun i : V => s (FlatVega.flatten.symm i)
  have fit (i : V) : 0≤x i ∧ x i≤ray t i := by
    simpa only [x,Equiv.apply_symm_apply] using hs (FlatVega.flatten.symm i)
  have xm : (∑ i,x i)=1/2 := (FlatVega.flatten.symm.sum_comp s).trans hm
  have bound := flat_lower t h0 h1 x fit xm
  have transport := FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees x
  have pull : (fun v => x (FlatVega.flatten v))=s := by
    funext v
    simp only [x,Equiv.symm_apply_apply]
  rw [pull] at transport
  rw [transport]
  exact bound

/-- The actual least energy of every weighted half on the whole closed mask-481 ray. -/
theorem original_exact_minimum (t : ℝ) (h0 : 0≤t) (h1 : t≤1) :
    IsLeast {c : ℝ | ∃ s : Vertex → ℝ,
      (∀ v,0≤s v ∧ s v≤ray t (FlatVega.flatten v)) ∧ (∑ v,s v)=1/2 ∧ energy Adj s/2=c}
      (Semantics.minimumCost t) := by
  constructor
  · exact VegaRayUpper.original_ray_attains t h0 h1
  · rintro c ⟨s,hs,hm,eq⟩
    rw [← eq]
    exact original_lower t h0 h1 s hs hm

end
end VegaRayPolicies.ExactPath
#print axioms VegaRayPolicies.ExactPath.every_physical_policy
#print axioms VegaRayPolicies.ExactPath.original_lower
#print axioms VegaRayPolicies.ExactPath.original_exact_minimum
