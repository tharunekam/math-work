import RegularPolicyCut

open scoped BigOperators
namespace VegaRegularPacking.Physical
open VegaC00Primitive VegaRegularCenter W113Vega13

noncomputable section

def originalCapacity (v : Vertex) : ℝ := (q (FlatVega.flatten v) : ℝ)/35
def originalWitness (v : Vertex) : ℝ := (optimalHalf (FlatVega.flatten v).val : ℝ)/70
def originalCosts : Set ℝ :=
  {e | ∃ s : Vertex → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ originalCapacity v) ∧
    (∑ v,s v) = 1/2 ∧ AffineSelectors.energy Adj s/2 = e}

theorem scale_form (a : ℝ) (x : V → ℝ) :
    B (fun i => a*x i) (fun i => a*x i) = (a*a)*B x x := by
  unfold B VegaTransport.form
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : A i j <;> simp [e] <;> ring

theorem natural_form (f : Nat → Nat) :
    B (fun i => (f i.val : ℝ)) (fun i => (f i.val : ℝ)) = (VegaC00Primitive.energy f f : ℝ) := by
  unfold B VegaTransport.form VegaC00Primitive.energy
  rw [← fin_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← fin_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  cases h : edge i.val j.val <;> simp [A,choose,h,Nat.cast_mul]

theorem original_energy (x : V → ℝ) :
    AffineSelectors.energy Adj (fun v => x (FlatVega.flatten v)) = B x x := by
  rw [FlatTransport.energy_transport FlatVega.flatten Adj FlatVega.graph FlatVega.graph_agrees x]
  change VegaTransport.form FlatVega.graph x x = VegaTransport.form A x x
  unfold VegaTransport.form
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : A i j
  · simp [e,(agrees i j).mpr e]
  · have h : ¬ FlatVega.graph i j := fun k => e ((agrees i j).mp k)
    simp [e,h]

theorem original_lower (s : Vertex → ℝ)
    (box : ∀ v, 0 ≤ s v ∧ s v ≤ originalCapacity v) (mass : (∑ v,s v) = 1/2) :
    (22:ℝ)/1225 ≤ AffineSelectors.energy Adj s/2 := by
  let x : V → ℝ := fun i => s (FlatVega.flatten.symm i)
  have fm : (∑ i,x i) = 1/2 := (FlatVega.flatten.symm.sum_comp s).trans mass
  have bound : 44 ≤ B (fun i => 35*x i) (fun i => 35*x i) := by
    apply flat_units_lower
    · intro i
      obtain ⟨hn,hc⟩ := box (FlatVega.flatten.symm i)
      simp only [originalCapacity,Equiv.apply_symm_apply] at hc
      dsimp [x]
      constructor <;> linarith only [hn,hc]
    · rw [← Finset.mul_sum,fm]
      norm_num
  have pull : (fun v => x (FlatVega.flatten v)) = s := by
    funext v
    simp only [x,Equiv.symm_apply_apply]
  have en := original_energy x
  rw [pull] at en
  rw [scale_form,← en] at bound
  linarith only [bound]

theorem witness_box (v : Vertex) : 0 ≤ originalWitness v ∧ originalWitness v ≤ originalCapacity v := by
  have z := Nat.le_of_ble_eq_true (of_every VegaRegularCenter.half_fits (FlatVega.flatten v))
  have realBound : (optimalHalf (FlatVega.flatten v).val : ℝ) ≤ 2*(q (FlatVega.flatten v) : ℝ) := by
    exact_mod_cast z
  constructor
  · unfold originalWitness
    positivity
  · unfold originalWitness originalCapacity
    linarith only [realBound]

theorem witness_mass : (∑ v, originalWitness v) = 1/2 := by
  have hn : (∑ i : V, optimalHalf i.val) = 35 :=
    (fin_sum 13 optimalHalf).trans VegaRegularCenter.half_mass
  have hr : (∑ i : V, (optimalHalf i.val : ℝ)) = 35 := by exact_mod_cast hn
  calc
    (∑ v,originalWitness v) = ∑ i : V,(optimalHalf i.val : ℝ)/70 :=
      FlatVega.flatten.sum_comp (fun i => (optimalHalf i.val : ℝ)/70)
    _ = 1/2 := by rw [← Finset.sum_div,hr]; norm_num

theorem witness_energy : AffineSelectors.energy Adj originalWitness/2 = (22:ℝ)/1225 := by
  let x : V → ℝ := fun i => (optimalHalf i.val : ℝ)
  have h : originalWitness = fun v => (1/70:ℝ)*x (FlatVega.flatten v) := by
    funext v
    unfold originalWitness
    dsimp [x]
    ring
  have hn : B x x = 176 := by
    have hnat := natural_form optimalHalf
    rw [VegaRegularCenter.half_ordered_energy] at hnat
    simpa only [x,Nat.cast_ofNat] using hnat
  rw [h,original_energy (fun i => (1/70:ℝ)*x i),scale_form,hn]
  norm_num

/-- The least unordered internal energy of a real half at the positive regular
capacity q/35 on the original Vega13 vertex type is exactly 22/1225. -/
theorem original_regular_minimum : IsLeast originalCosts ((22:ℝ)/1225) := by
  constructor
  · exact ⟨originalWitness,witness_box,witness_mass,witness_energy⟩
  · intro e he
    obtain ⟨s,box,mass,eqn⟩ := he
    rw [← eqn]
    exact original_lower s box mass

end
end VegaRegularPacking.Physical
#print axioms VegaRegularPacking.Physical.original_lower
#print axioms VegaRegularPacking.Physical.witness_energy
#print axioms VegaRegularPacking.Physical.original_regular_minimum
