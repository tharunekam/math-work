import InvariantLeafCoordinates

open scoped BigOperators
namespace VegaInvariantSubdivision.Leaf
open VegaInvariantSubdivision VegaInvariantSubdivision.Real VegaInvariantInterpolation
open VegaC00Primitive VegaInvariantPolicies W113Vega13

noncomputable section

private def masked (u : Mass) (m v : Nat) : Nat := choose (bit m v) (weight u v)

private theorem masked_total (u : Mass) (m : Nat) :
    (∑ v : V, masked u m v.val) = VegaInvariantSubdivision.mass u m :=
  tabulated_sum 13 _

private theorem disjoint_edge {m : Nat} (indep : independent m = true)
    (a b : V) (edge : FlatVega.graph a b) (ha : bit m a.val = true) :
    bit m b.val = false := by
  have pair := every_value (every_value indep a.val a.isLt) b.val b.isLt
  have adj := (registered_row a b).mpr edge
  cases hb : bit m b.val
  · rfl
  · simp [ha,hb,adj,no,both] at pair

private theorem masked_cross (u v : Mass) (m : Nat) (indep : independent m = true) :
    bilinear (masked u m) (masked v m) = 0 := by
  rw [← integer_form]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  by_cases adj : FlatVega.graph a b
  · cases hm : bit m a.val with
    | false => simp [adj,masked,hm,choose]
    | true => simp [adj,masked,disjoint_edge indep a b adj hm,choose]
  · simp [adj]

/-- On a heavy leaf the same independent set carries half of every corner's mass.
The normalized restrictions at distinct corners also have zero mixed energy. -/
theorem heavy_original (c : Cell) (m : Nat) (wf : WellFormed c)
    (valid : verify c (.heavy m) = true) (w : Fin 4 → ℝ) (inside : Contains c w) :
    ∃ s : Vertex → ℝ, Feasible (onOriginal (cap w)) s ∧
      W113Vega13.AffineSelectors.energy Adj s / 2 ≤ 0 := by
  obtain ⟨p,positive,one,model⟩ := contains_mixture wf inside
  obtain ⟨_,rest⟩ := split_both valid
  obtain ⟨indep,tests⟩ := split_both rest
  let M (j : Fin 4) := VegaInvariantSubdivision.mass (corner c j) m
  let x (j : Fin 4) := normalized (masked (corner c j) m) (2*M j)
  have dpos : 0 < (c.den : ℝ) := by exact_mod_cast wf.1
  have enough (j : Fin 4) : (c.den : ℝ) ≤ 2*(M j : ℝ) := by
    have h : c.den ≤ 2*M j := Nat.le_of_ble_eq_true (every_value tests j.val j.isLt)
    exact_mod_cast h
  have mpos (j : Fin 4) : 0 < (M j : ℝ) := by linarith only [enough j,dpos]
  have box (j : Fin 4) (v : V) : 0 ≤ x j v ∧ x j v ≤ cornerCap c j v := by
    have bound : (masked (corner c j) m v.val : ℝ) ≤ (weight (corner c j) v.val : ℝ) := by
      cases h : bit m v.val <;> simp [masked,h,choose]
    change 0 ≤ (masked (corner c j) m v.val : ℝ) / ((2*M j : Nat) : ℝ) ∧
      (masked (corner c j) m v.val : ℝ) / ((2*M j : Nat) : ℝ) ≤
        (weight (corner c j) v.val : ℝ)/(c.den : ℝ)
    push_cast
    refine ⟨div_nonneg (Nat.cast_nonneg _) (by positivity),?_⟩
    exact (div_le_div_of_nonneg_right bound (by positivity)).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) dpos (enough j))
  have half (j : Fin 4) : (∑ v : V,x j v) = 1/2 := by
    have total : (∑ v : V,(masked (corner c j) m v.val : ℝ)) = (M j : ℝ) := by
      exact_mod_cast masked_total (corner c j) m
    change (∑ v : V, (masked (corner c j) m v.val : ℝ) / ((2*M j : Nat) : ℝ)) = 1/2
    rw [← Finset.sum_div,total,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [(mpos j).ne'] <;> ring
  have cross (i j : Fin 4) : VegaTransport.form FlatVega.graph (x i) (x j)/2 ≤ 0 := by
    change VegaTransport.form FlatVega.graph (normalized (masked (corner c i) m) (2*M i))
      (normalized (masked (corner c j) m) (2*M j))/2 ≤ 0
    rw [normalized_form,masked_cross _ _ m indep]
    norm_num
  obtain ⟨fit,hm,cost⟩ := policy_leaf FlatVega.graph p positive one (cornerCap c) x box half 0 cross
  rw [model] at fit
  exact ⟨onOriginal (mix p x),original_of_flat (cap w) (mix p x) 0 fit hm cost⟩

end
end VegaInvariantSubdivision.Leaf
#print axioms VegaInvariantSubdivision.Leaf.heavy_original
