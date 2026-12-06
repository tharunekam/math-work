import C00RayAdmissible

open scoped BigOperators
open W113Vega13

namespace VegaPhysicalRay

/-- Flat sets {0,1,6,10,11}, {2,3,5,7,12}, and {0,1,7,9,12}. -/
def maximizingSet (k : Fin 3) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1, t 1, t 5, t 6}
  | 1 => {p 2, p 3, t 0, t 2, t 7}
  | _ => {p 0, p 1, t 2, t 4, t 7}

private theorem summed (e : ℝ) (I : Finset Vertex) :
    (∑ z ∈ I, ray e z) = ((1-e)/5)*((∑ z ∈ I, cN z : ℕ):ℝ) + (I.card:ℝ)*(e/13) := by
  simp [ray,Finset.sum_add_distrib,← Finset.mul_sum,nsmul_eq_mul]

set_option maxRecDepth 32768 in
private theorem witness_counts : ∀ k : Fin 3,
    (∀ x ∈ maximizingSet k, ∀ y ∈ maximizingSet k, ¬ Adj x y) ∧
    (∑ z ∈ maximizingSet k, cN z) = 2 ∧ (maximizingSet k).card = 5 := by decide +kernel

/-- The actual maximum mass of a pairwise independent set, including the boundary e=0.
The upper proof needs the public admissibility theorem at only two parameters. -/
theorem exact_independent_mass (e : ℝ) (he : 0≤e) (he1 : e≤1) :
    (∀ I : Finset Vertex, (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) →
       (∑ z ∈ I, ray e z) ≤ 2/5 - e/65) ∧
    (∀ k : Fin 3, (∀ x ∈ maximizingSet k, ∀ y ∈ maximizingSet k, ¬ Adj x y) ∧
       (∑ z ∈ maximizingSet k, ray e z) = 2/5 - e/65) := by
  constructor
  · intro I ind
    have unif := (admissible 1 (by norm_num) (by norm_num)).independent I ind
    have quarter := (admissible (1/4) (by norm_num) (by norm_num)).independent I ind
    rw [summed] at unif quarter
    have hcard : (I.card:ℝ) < 6 := by linarith
    have hcardN : I.card < 6 := by exact_mod_cast hcard
    have hcycle : ((∑ z ∈ I, cN z : ℕ):ℝ) < 3 := by linarith [(Nat.cast_nonneg I.card : (0 : ℝ) ≤ (I.card : ℝ))]
    have hcycleN : (∑ z ∈ I, cN z) < 3 := by exact_mod_cast hcycle
    have h1 : I.card ≤ 5 := by omega
    have h2 : (∑ z ∈ I, cN z) ≤ 2 := by omega
    have hu : (I.card:ℝ) ≤ 5 := by exact_mod_cast h1
    have hc : ((∑ z ∈ I, cN z : ℕ):ℝ) ≤ 2 := by exact_mod_cast h2
    rw [summed]
    nlinarith [mul_nonneg he (sub_nonneg.mpr hu),mul_nonneg (sub_nonneg.mpr he1) (sub_nonneg.mpr hc)]
  · intro k
    obtain ⟨ind,hs,hc⟩ := witness_counts k
    exact ⟨ind, by rw [summed,hs,hc]; push_cast; ring⟩

end VegaPhysicalRay
#print axioms VegaPhysicalRay.exact_independent_mass
