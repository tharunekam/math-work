import WeightedFiveLower
import GeneralFibreLift
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push

open scoped BigOperators
namespace VegaWeightedFive
noncomputable section

def deficit (a : Point) (i : Fin 5) : ℝ := 1/2 - a i - a (hop i 2)

def pairCost (a : Point) (i : Fin 5) : ℝ :=
  max 0 (deficit a i) * min (a i) (a (hop i 2))

private theorem has_min_index (a : Point) :
    ∃ i ∈ (Finset.univ : Finset (Fin 5)), ∀ j ∈ (Finset.univ : Finset (Fin 5)), pairCost a i ≤ pairCost a j :=
  Finset.exists_min_image _ _ Finset.univ_nonempty

def minIndex (a : Point) : Fin 5 := Classical.choose (has_min_index a)
def optimum (a : Point) : ℝ := pairCost a (minIndex a)

theorem optimum_le (a : Point) (i : Fin 5) : optimum a ≤ pairCost a i :=
  (Classical.choose_spec (has_min_index a)).2 i (Finset.mem_univ _)

private theorem sum_total (x : Point) : (∑ i, x i) = total x := by
  unfold total
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, add_assoc] <;> rfl

private theorem recover (a : Point) (mass : (∑ i, a i) = 1) :
    capacity (deficit a) = a := by
  rw [sum_total] at mass
  unfold total at mass
  funext i
  fin_cases i <;> norm_num [capacity, deficit, hop] <;> linarith only [mass]

private theorem deficit_mass (a : Point) (mass : (∑ i, a i) = 1) : total (deficit a) = 1/2 := by
  rw [sum_total] at mass
  unfold total at mass
  norm_num [total, deficit, hop] <;> linarith only [mass]

/-- Masses on the cyclic positions i, i+2, i+3, i+4, respectively. -/
private def stencil (i : Fin 5) (u v z t : ℝ) (k : Fin 5) : ℝ :=
  if k=i then u else if k=hop i 2 then v else if k=hop i 3 then z else if k=hop i 4 then t else 0

private theorem stencil_mass (i : Fin 5) (u v z t : ℝ) :
    (∑ k, stencil i u v z t k) = u+v+z+t := by
  rw [sum_total]
  fin_cases i <;> norm_num [total, stencil, hop, Fin.ext_iff] <;> ring

private theorem stencil_energy (i : Fin 5) (u v z t : ℝ) :
    energy (stencil i u v z t) = v*z + z*t + t*u := by
  fin_cases i <;> norm_num [energy, stencil, hop, Fin.ext_iff] <;> ring

private theorem stencil_box (a : Point) (nn : ∀ i,0≤a i) (i : Fin 5) (u v z t : ℝ)
    (hu : 0≤u ∧ u≤a i) (hv : 0≤v ∧ v≤a (hop i 2))
    (hz : 0≤z ∧ z≤a (hop i 3)) (ht : 0≤t ∧ t≤a (hop i 4)) :
    ∀ k, 0≤stencil i u v z t k ∧ stencil i u v z t k≤a k := by
  intro k
  by_cases h1 : k=i
  · simp only [stencil,if_pos h1]
    rw [h1]
    exact hu
  by_cases h2 : k=hop i 2
  · simp only [stencil,if_neg h1,if_pos h2]
    rw [h2]
    exact hv
  by_cases h3 : k=hop i 3
  · simp only [stencil,if_neg h1,if_neg h2,if_pos h3]
    rw [h3]
    exact hz
  by_cases h4 : k=hop i 4
  · simp only [stencil,if_neg h1,if_neg h2,if_neg h3,if_pos h4]
    rw [h4]
    exact ht
  simp only [stencil,if_neg h1,if_neg h2,if_neg h3,if_neg h4]
  exact ⟨le_rfl,nn k⟩

private theorem cost_nonneg (a : Point) (nn : ∀ i, 0≤a i) (i : Fin 5) : 0≤pairCost a i :=
  mul_nonneg (le_max_left _ _) (le_min (nn _) (nn _))

private theorem heavy_witness (a : Point) (nn : ∀ i,0≤a i) (i : Fin 5) (h : deficit a i≤0) :
    ∃ x : Point, (∀ k, 0≤x k ∧ x k≤a k) ∧ (∑ k,x k)=1/2 ∧ energy x=0 := by
  let u := min (a i) (1/2)
  have hu : 0≤u ∧ u≤a i := ⟨le_min (nn _) (by norm_num), min_le_left _ _⟩
  have hv0 : 0≤1/2-u := sub_nonneg.mpr (min_le_right _ _)
  have hv1 : 1/2-u≤a (hop i 2) := by
    change 1/2-min (a i) (1/2) ≤ _
    rcases le_total (a i) (1/2) with small | large
    · rw [min_eq_left small]
      unfold deficit at h
      linarith only [h]
    · rw [min_eq_right large, sub_self]
      exact nn _
  refine ⟨stencil i u (1/2-u) 0 0, stencil_box a nn i _ _ _ _ hu ⟨hv0,hv1⟩
    ⟨le_rfl,nn _⟩ ⟨le_rfl,nn _⟩, ?_, ?_⟩
  · rw [stencil_mass]; ring
  · rw [stencil_energy]; ring

private theorem light_witness (a : Point) (nn : ∀ i,0≤a i) (mass : (∑ i,a i)=1)
    (light : ∀ i,0<deficit a i) (i : Fin 5) :
    ∃ x : Point, (∀ k, 0≤x k ∧ x k≤a k) ∧ (∑ k,x k)=1/2 ∧ energy x=pairCost a i := by
  have h3 : deficit a i ≤ a (hop i 3) := by
    have row :=  congrFun (recover a mass) (hop i 3)
    have pos := light (hop i 4)
    fin_cases i <;> norm_num [capacity,hop] at row pos ⊢ <;> linarith only [row,pos]
  have h4 : deficit a i ≤ a (hop i 4) := by
    have row :=  congrFun (recover a mass) (hop i 4)
    have pos := light (hop i 1)
    fin_cases i <;> norm_num [capacity,hop] at row pos ⊢ <;> linarith only [row,pos]
  rcases le_total (a i) (a (hop i 2)) with left | right
  · refine ⟨stencil i (a i) (a (hop i 2)) 0 (deficit a i),
      stencil_box a nn i _ _ _ _ ⟨nn _,le_rfl⟩ ⟨nn _,le_rfl⟩ ⟨le_rfl,nn _⟩ ⟨(light _).le,h4⟩, ?_, ?_⟩
    · rw [stencil_mass]; unfold deficit; ring
    · rw [stencil_energy, pairCost, max_eq_right (light _).le, min_eq_left left]; ring
  · refine ⟨stencil i (a i) (a (hop i 2)) (deficit a i) 0,
      stencil_box a nn i _ _ _ _ ⟨nn _,le_rfl⟩ ⟨nn _,le_rfl⟩ ⟨(light _).le,h3⟩ ⟨le_rfl,nn _⟩, ?_, ?_⟩
    · rw [stencil_mass]; unfold deficit; ring
    · rw [stencil_energy, pairCost, max_eq_right (light _).le, min_eq_right right]; ring

/-- Exact minimum on the whole closed five-dimensional nonnegative cone
intersected with total capacity one, including zero class weights. -/
theorem exact_cycle_minimum (a : Point) (nn : ∀ i,0≤a i) (mass : (∑ i,a i)=1) :
    IsLeast (VegaFibreLift.feasibleEnergies VegaBalancedCollapse.cycleAdj a (1/2)) (optimum a) := by
  by_cases light : ∀ i,0<deficit a i
  · constructor
    · obtain ⟨x,fit,hx,cost⟩ := light_witness a nn mass light (minIndex a)
      exact ⟨x,fit,hx,(energy_eq x).trans cost⟩
    · rintro z ⟨x,fit,hx,he⟩
      rw [energy_eq] at he
      have bounds : BelowCandidates (deficit a) (optimum a) := by
        intro i
        rw [recover a mass]
        have b := optimum_le a i
        rw [pairCost, max_eq_right (light _).le] at b
        exact ⟨b.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (light i).le),
          b.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (light i).le)⟩
      have h := all_real_halves_lower (deficit a) light (optimum a) bounds x
        (by rw [recover a mass]; exact fit) (by rw [deficit_mass a mass]; exact hx)
      exact he ▸ h
  · push_neg at light
    obtain ⟨i,heavy⟩ := light
    have upper := optimum_le a i
    rw [pairCost, max_eq_left heavy, zero_mul] at upper
    have zero : optimum a = 0 := le_antisymm upper (cost_nonneg a nn (minIndex a))
    rw [zero]
    constructor
    · obtain ⟨x,fit,hx,cost⟩ := heavy_witness a nn i heavy
      exact ⟨x,fit,hx,(energy_eq x).trans cost⟩
    · rintro z ⟨x,fit,_,he⟩
      rw [energy_eq] at he
      have h0 := (fit 0).1
      have h1 := (fit 1).1
      have h2 := (fit 2).1
      have h3 := (fit 3).1
      have h4 := (fit 4).1
      rw [← he]
      unfold energy
      positivity

end
end VegaWeightedFive
#print axioms VegaWeightedFive.exact_cycle_minimum
