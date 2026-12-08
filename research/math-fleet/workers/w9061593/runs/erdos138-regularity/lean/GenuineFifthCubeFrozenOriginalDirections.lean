import GenuineFifthCubeBiaffineDictionary
import FreezeActualOriginalDirectionChart

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- At each fixed original U5 signal level a sufficiently large prime,
polynomial in the requested side, contains a positive physical direction
rectangle. Each of its genuine directions has a positive density of
original heights and its own complete physical generator set is frozen
on every prefix of the one common nonzero original stride. -/
theorem genuine_fifth_cube_frozen_original_directions (α : ℝ) (ap : 0<α) :
    ∃ δ γ r₀ : ℝ, 0<δ ∧ 0<γ ∧ 0<r₀ ∧ ∃ C E : ℕ, 0<C ∧ 0<E ∧
      ∀ (J p : ℕ) [Fact p.Prime], 0<J → C*(J+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (g : (Fin 3 → ZMod p) → ZMod p)
        (c : TruePhysicalChartPackage 1 p Unit) (v : ℕ) (r : ℝ),
        r₀≤r ∧ c.genuine D (fun w z (_ : Unit) => g (Fin.cons z w))
          [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r ∧
        (∀ w z, (w,z) ∈ D → α/2≤Complex.normSq
          (𝔼 x : ZMod p, frequencyIntegrand f (g (Fin.cons z w)) ZMod.stdAddChar (Fin.cons z w) x)) ∧
        (∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D}
          Set.univ (fun t (_ : Unit) => g (Fin.cons z (Function.update w i t)))) ∧
        (∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (fun z (_ : Unit) => g (Fin.cons z w))) ∧
        Nonempty (FrozenOriginalDirectionRectangle J c γ δ) := by
  classical
  obtain ⟨δ,η,r₀,dp,ep,rp,C,E,M₀,_,_,obtainChart⟩ := genuine_fifth_cube_biaffine_original_dictionary α ap
  let G := fun J => ∑ m ∈ range (M₀+1), originalTrilinearParentWidth m J
  have hg : HasNaturalPolynomialBound G := finite_sum_natural_polynomial_bound _ _
    (fun m _ => polynomial_original_trilinear_parent_width m)
  have total : HasNaturalPolynomialBound (fun J => C*(G J+1)^E) :=
    (natural_polynomial_bound_const C).mul ((hg.add (natural_polynomial_bound_const 1)).pow E)
  obtain ⟨C₁,E₁,host⟩ := total
  let γ := (η/48)*η^3/8192
  refine ⟨δ/2,γ,r₀,by positivity,by dsimp only [γ]; positivity,rp,C₁+1,E₁+1,by omega,by omega,?_⟩
  intro J p inst jp size f hf high
  letI : Fact p.Prime := inst
  have stretch : C₁*(J+1)^E₁≤(C₁+1)*(J+1)^(E₁+1) := Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right (by omega : 1≤J+1) (by omega))
  obtain ⟨D,g,c,v,r,M,H,rad,num,genu,heavy,hor,ver,inside,_,heights,cover,Γ,weight⟩ :=
    obtainChart (G J) p (((host J).trans stretch).trans size) f hf high
  have rank : Fintype.card M≤M₀ := by
    have cap : M.card≤c.models.length := by simpa only [Fintype.card_fin] using Finset.card_le_univ M
    simpa only [Fintype.card_coe] using cap.trans num
  have small : originalTrilinearParentWidth (Fintype.card M) J≤G J :=
    Finset.single_le_sum (fun m (_ : m ∈ range (M₀+1)) => Nat.zero_le (originalTrilinearParentWidth m J))
      (mem_range.mpr (by omega))
  have frozen := freeze_actual_original_direction_chart jp c M H inside (δ/2) heights cover ep Γ weight small
  exact ⟨D,g,c,v,r,rad,genu,heavy,hor,ver,frozen⟩

end E138Regularity.PhysicalProbeSampling
