import ActualAmbientSquaredWordExpansion

namespace E138Regularity.Higher
open Finset OMA.PowerRecurrence
open scoped BigOperators

/-- The diagonal original word pairs certify the full positive null
mass, for any set of ambient labels containing those diagonal pairs. -/
theorem true_ambient_diagonal_mass (d m L : ℕ) (mp : 0<m) (lp : 0<L)
    (K : Finset ((Fin d → Fin (m*L)) × (Fin d → Fin (m*L))))
    (diagonal : ∀ x, (x,x) ∈ K) :
    let I := Fin d → Fin (m*L)
    let w := fun x : I => ∏ i, originalFourierWordWeight m L mp lp (x i)
    (((m*L:ℕ):ℝ)⁻¹)^d≤∑ z ∈ K, w z.1*w z.2 := by
  classical
  intro I w
  let π := originalFourierWordWeight m L mp lp
  obtain ⟨nonneg,mass,sq⟩ := original_fourier_word_weight_laws m L mp lp
  obtain ⟨wn,_,energy,_⟩ := ambient_product_word_weights d (m*L) π nonneg mass
  have wp : (0:ℝ)<(m*L:ℕ) := by exact_mod_cast Nat.mul_pos mp lp
  have one : ((m*L:ℕ):ℝ)⁻¹≤∑ j, (π j)^2 := by
    rw [inv_eq_one_div]
    apply (div_le_iff₀ wp).mpr
    simpa only [mul_comm,π] using sq
  let D := (univ : Finset I).image (fun x => (x,x))
  have sub : D ⊆ K := by
    intro z hz
    obtain ⟨x,_,rfl⟩ := mem_image.mp hz
    exact diagonal x
  have inject : Function.Injective (fun x : I => (x,x)) := fun x y h => congrArg Prod.fst h
  have upper := sum_le_sum_of_subset_of_nonneg (f:=fun z : I × I => w z.1*w z.2) sub
    (fun z _ _ => mul_nonneg (wn z.1) (wn z.2))
  have formula : (∑ z ∈ D, w z.1*w z.2)=∑ x : I, (w x)^2 := by
    dsimp only [D]
    rw [sum_image (fun x _ y _ eq => inject eq)]
    simp only [pow_two]
  rw [formula] at upper
  exact ((pow_le_pow_left₀ (inv_nonneg.mpr wp.le) one d).trans_eq energy.symm).trans upper

/-- Away from even one coordinate's target arc, the entire squared
filter is small in physical coordinates, independent of its current
rational subspace. -/
theorem true_ambient_filter_away (d m Q : ℕ) (qp : 0<Q) (θ : Fin d → ℝ)
    (j : Fin d) (far : (2*(Q:ℝ))⁻¹≤|θ j-(round (θ j):ℝ)|) :
    let L := 8*Q
    let P := ∏ i, (originalDirichletMean L (θ i))^m
    ‖P‖^2≤((1/8:ℝ)^m)^2 := by
  classical
  intro L P
  have lp : 0<L := Nat.mul_pos (by decide) qp
  have qpos : 0<(Q:ℝ) := by exact_mod_cast qp
  have factor (i : Fin d) : ‖(originalDirichletMean L (θ i))^m‖≤1 := by
    rw [norm_pow]
    simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) (norm_original_dirichlet_mean L lp (θ i)) m
  have small : ‖(originalDirichletMean L (θ j))^m‖≤(1/8:ℝ)^m := by
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h := norm_original_dirichlet_mean_away L Q lp qp (θ j) far
    have eq : (Q:ℝ)/(L:ℝ)=1/8 := by dsimp only [L]; push_cast; field_simp [qpos.ne']
    exact h.trans_eq eq
  have rest : (∏ i ∈ (univ : Finset (Fin d)).erase j, ‖(originalDirichletMean L (θ i))^m‖)≤1 :=
    prod_le_one (fun i _ => norm_nonneg _) (fun i _ => factor i)
  have total : ‖P‖≤(1/8:ℝ)^m := by
    dsimp only [P]
    rw [norm_prod,←prod_erase_mul _ _ (mem_univ j)]
    simpa only [one_mul] using mul_le_mul rest small (norm_nonneg _) zero_le_one
  exact pow_le_pow_left₀ (norm_nonneg _) total 2

end E138Regularity.Higher
