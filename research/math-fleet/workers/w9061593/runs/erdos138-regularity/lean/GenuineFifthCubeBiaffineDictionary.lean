import GenuineFifthCubeOriginalRectanglePackage
import ThickCommonGenuineTrilinearDictionary
import QuantitativePolynomialVectorPlanarChart

namespace E138Regularity.PhysicalProbeSampling
open Finset Complex Polynomial OMA.PhysicalPolarization E138Regularity.Higher
open scoped BigOperators

/-- A large genuine U5 cube yields an arbitrarily wide, common-stride
transverse chart. Every marked chart direction has many original heights
and its entire physical Bohr generator set is covered by the coordinates
of a single jointly biaffine vector alternative at that direction. All
losses and the polynomial host bound are uniform for fixed cube mass. -/
theorem genuine_fifth_cube_biaffine_original_dictionary (α : ℝ) (ap : 0<α) :
    ∃ δ η r₀ : ℝ, 0<δ ∧ 0<η ∧ 0<r₀ ∧ ∃ C E m₀ : ℕ, 0<C ∧ 0<E ∧
      ∀ (B p : ℕ) [Fact p.Prime], C*(B+1)^E≤p →
      ∀ f : ZMod p → ℝ, (∀ x, |f x|≤1) →
      (α≤𝔼 x : ZMod p, 𝔼 h : Fin 5 → ZMod p,
        ∏ w : Fin 5 → Bool, f (x+∑ j, if w j then h j else 0)) →
      ∃ (D : Finset ((Fin 2 → ZMod p) × ZMod p)) (g : (Fin 3 → ZMod p) → ZMod p)
        (c : TruePhysicalChartPackage 1 p Unit) (v : ℕ) (r : ℝ)
        (M : Finset (Fin c.models.length)) (H : Finset (Fin 2 → ZMod p)),
        r₀≤r ∧ c.models.length≤m₀ ∧ c.genuine D (fun w z (_ : Unit) => g (Fin.cons z w))
          [Equiv.swap (0 : Fin 2) 0,Equiv.swap (0 : Fin 2) 1] v r ∧
        (∀ w z, (w,z) ∈ D → α/2≤Complex.normSq
          (𝔼 x : ZMod p, frequencyIntegrand f (g (Fin.cons z w)) ZMod.stdAddChar (Fin.cons z w) x)) ∧
        (∀ z i w, IsAddFreimanHom 6 {t | (Function.update w i t,z) ∈ D}
          Set.univ (fun t (_ : Unit) => g (Fin.cons z (Function.update w i t)))) ∧
        (∀ w, IsAddFreimanHom 6 {z | (w,z) ∈ D} Set.univ (fun z (_ : Unit) => g (Fin.cons z w))) ∧
        H ⊆ c.directions ∧ δ/2*(p:ℝ)^2≤H.card ∧
        (∀ h ∈ H, δ/2*(p:ℝ)≤(c.heights h).card) ∧
        (∀ h ∈ H, ∀ χ ∈ c.generators h, ∃ j : M, χ=(c.models.get j.1).2 h) ∧
        ∃ Γ : OriginalVectorPlanarChart p p B H
          (fun h (j : M) => AddChar.zmodAddEquiv.symm ((c.models.get j.1).2 h)) (η/48),
          (Γ.J:ℝ)*η^3≤8192 := by
  classical
  obtain ⟨λ₀,r₀,lp,rp,p₀,pack⟩ := genuine_fifth_cube_original_rectangle_package α ap
  let M₀ := ⌈1024/(λ₀*r₀^2)⌉₊
  let δ := min 1 (λ₀/(2:ℝ)^M₀)
  have dp : 0<δ := lt_min zero_lt_one (div_pos lp (by positivity))
  have du : δ≤1 := min_le_left _ _
  obtain ⟨η,ep,_,C,E,cp,ei,planar⟩ := quantitative_polynomial_vector_planar_chart
    (δ/2) (by positivity) (by linarith only [du])
  refine ⟨δ,η,r₀,dp,ep,rp,C+p₀,E,M₀,by omega,ei,?_⟩
  intro B p inst room f hf high
  letI : Fact p.Prime := inst
  have scale : 1≤(B+1)^E := Nat.succ_le_of_lt (pow_pos (by omega : 0<B+1) E)
  have host : p₀≤p := by
    have a : C+p₀≤(C+p₀)*(B+1)^E := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (C+p₀) scale
    omega
  have pRoom : C*(B+1)^E≤p := (Nat.mul_le_mul_right _ (by omega : C≤C+p₀)).trans room
  obtain ⟨D,g,c,v,r,rad,_,mass,_,num,genu,horig,vorig,heavy⟩ := pack p host f hf high
  have card : c.models.length≤M₀ := by
    have h : (c.models.length:ℝ)≤1024/(λ₀*r₀^2) := (le_div_iff₀ (by positivity)).mpr
      (by simpa only [mul_assoc] using num)
    exact_mod_cast h.trans (Nat.le_ceil _)
  have denom : (2:ℝ)^c.models.length≤(2:ℝ)^M₀ := pow_le_pow_right₀ (by norm_num) card
  have δbound : δ≤λ₀/(2:ℝ)^c.models.length := (min_le_right _ _).trans
    (div_le_div_of_nonneg_left lp.le (by positivity) denom)
  have site : δ*((p:ℝ)^2*p)≤(c.sites.card:ℝ)/(2:ℝ)^c.models.length := by
    apply (le_div_iff₀ (by positivity)).mpr
    have coeff := (le_div_iff₀ (by positivity : 0<(2:ℝ)^c.models.length)).mp δbound
    calc
      _ = (δ*(2:ℝ)^c.models.length)*((p:ℝ)^2*p) := by ring
      _ ≤ λ₀*((p:ℝ)^2*p) := mul_le_mul_of_nonneg_right coeff (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using mass
  obtain ⟨M,H,inside,hden,heights,laws,cover⟩ := thick_common_genuine_trilinear_dictionary D
    (fun w z (_ : Unit) => g (Fin.cons z w)) c v r dp genu site
  let ξ := fun h (j : M) => AddChar.zmodAddEquiv.symm ((c.models.get j.1).2 h)
  have horizontal (z : ZMod p) : IsAddFreimanHom 6
      {x : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ H} Set.univ (fun x => ξ ![x,z]) := by
    have update (x : ZMod p) : Function.update (![0,z] : Fin 2 → ZMod p) 0 x=![x,z] := by
      funext j; fin_cases j <;> simp
    simpa only [update,ξ] using laws 0 ![0,z]
  have vertical (x : ZMod p) : IsAddFreimanHom 6
      {z : ZMod p | (![x,z] : Fin 2 → ZMod p) ∈ H} Set.univ (fun z => ξ ![x,z]) := by
    have update (z : ZMod p) : Function.update (![x,0] : Fin 2 → ZMod p) 1 z=![x,z] := by
      funext j; fin_cases j <;> simp
    simpa only [update,ξ] using laws 1 ![x,0]
  obtain ⟨Γ,weight⟩ := planar M B p p le_rfl pRoom H ξ
    (by simpa only [pow_two,mul_assoc] using hden) horizontal vertical
  exact ⟨D,g,c,v,r,M,H,rad,card,genu,heavy,horig,vorig,inside,hden,heights,cover,Γ,weight⟩

end E138Regularity.PhysicalProbeSampling
