import PositiveOriginalSpatialPlaneRefinement
import RotateOriginalPhysicalSpatialBox
import NaturalPolynomialBounds

namespace E138Regularity.PhysicalProbeSampling
open Finset E138Regularity.Higher

structure OriginalSpatialPlaneRequest (p : ℕ) (I : Type) where
  domain : Set (Fin 2 → ZMod p)
  value : (Fin 2 → ZMod p) → I → ZMod p
  law : ∀ i w, IsAddFreimanHom 6 {v | Function.update w i v ∈ domain} Set.univ
    (fun v => value (Function.update w i v))

def originalSpatialPlane {K : Type*} (v : Fin 3 → K) : Fin 2 → K := ![v 0,v 1]

def OriginalSpatialPlaneRequest.models {p : ℕ} {I : Type} (R : OriginalSpatialPlaneRequest p I)
    (m : Fin 4 → I → ZMod p) (v : Fin 3 → ZMod p) : Prop :=
  ∀ i, R.value (originalSpatialPlane v) i=m 0 i+v 0*m 1 i+v 1*m 2 i+(v 0*v 1)*m 3 i

@[simp] theorem original_spatial_uncycle_twice {K : Type*} (v : Fin 3 → K) :
    originalSpatialUncycle (originalSpatialUncycle v)=originalSpatialCycle v := by
  funext i; fin_cases i <;> rfl

@[simp] theorem original_spatial_cycle_twice {K : Type*} (v : Fin 3 → K) :
    originalSpatialCycle (originalSpatialCycle v)=originalSpatialUncycle v := by
  funext i; fin_cases i <;> rfl

/-- Simultaneously impose three independent genuine two-coordinate
models in the xy, yz, and zx planes on one positive original spatial
box. The output models hold on precisely the same marked triples. -/
theorem three_positive_original_spatial_planes (d : ℝ) (dp : 0<d) (du : d≤1) :
    ∃ ε : ℝ, 0<ε ∧ ε≤1 ∧ ∃ C₀ E : ℕ, ∀ (B B₀ p : ℕ) [Fact p.Prime]
      (A : Set (Fin 3 → ZMod p)) (C : OriginalPhysicalSpatialBox p B₀ A d), C₀*(B+1)^E≤C.K →
      ∀ (I₀ I₁ I₂ : Type) [Fintype I₀] [Fintype I₁] [Fintype I₂]
        (R₀ : OriginalSpatialPlaneRequest p I₀) (R₁ : OriginalSpatialPlaneRequest p I₁)
        (R₂ : OriginalSpatialPlaneRequest p I₂),
      (∀ v ∈ A, originalSpatialPlane v ∈ R₀.domain ∧
        originalSpatialPlane (originalSpatialCycle v) ∈ R₁.domain ∧
        originalSpatialPlane (originalSpatialUncycle v) ∈ R₂.domain) →
      ∃ (m₀ : Fin 4 → I₀ → ZMod p) (m₁ : Fin 4 → I₁ → ZMod p) (m₂ : Fin 4 → I₂ → ZMod p),
        Nonempty (OriginalPhysicalSpatialBox p B
          {v | v ∈ A ∧ R₀.models m₀ v ∧ R₁.models m₁ (originalSpatialCycle v) ∧
            R₂.models m₂ (originalSpatialUncycle v)} ε) := by
  classical
  obtain ⟨d₁,p₁,u₁,C₁,E₁,_,_,h₁⟩ := positive_original_spatial_plane_refinement d dp du
  obtain ⟨d₂,p₂,u₂,C₂,E₂,_,_,h₂⟩ := positive_original_spatial_plane_refinement d₁ p₁ u₁
  obtain ⟨d₃,p₃,u₃,C₃,E₃,_,_,h₃⟩ := positive_original_spatial_plane_refinement d₂ p₂ u₂
  let f (c e n : ℕ) := c*(n+1)^e
  have poly (c e : ℕ) : HasNaturalPolynomialBound (f c e) := (natural_polynomial_bound_const c).mul
    ((natural_polynomial_bound_id.add (natural_polynomial_bound_const 1)).pow e)
  obtain ⟨C₀,E,all⟩ := (poly C₁ E₁).comp ((poly C₂ E₂).comp (poly C₃ E₃))
  refine ⟨d₃,p₃,u₃,C₀,E,?_⟩
  intro B B₀ p hp A C size I₀ I₁ I₂ i₀ i₁ i₂ R₀ R₁ R₂ avail
  letI : Fact p.Prime := hp
  letI : Fintype I₀ := i₀
  letI : Fintype I₁ := i₁
  letI : Fintype I₂ := i₂
  let Y := f C₃ E₃ B
  let X := f C₂ E₂ Y
  obtain ⟨a₀,b₀,c₀,e₀,⟨P₀⟩⟩ := h₁ I₀ X B₀ p A C ((all B).trans size) R₀.domain R₀.value
    (fun v hv => (avail v hv).1) R₀.law
  let m₀ : Fin 4 → I₀ → ZMod p := ![a₀,b₀,c₀,e₀]
  let A₀ : Set (Fin 3 → ZMod p) := {v | v ∈ A ∧ R₀.models m₀ v}
  change OriginalPhysicalSpatialBox p X A₀ d₁ at P₀
  obtain ⟨Q₀⟩ := rotate_original_physical_spatial_box P₀
  have active₁ (v) (hv : originalSpatialUncycle v ∈ A₀) : originalSpatialPlane v ∈ R₁.domain := by
    simpa only [original_spatial_cycle_uncycle] using (avail _ hv.1).2.1
  obtain ⟨a₁,b₁,c₁,e₁,⟨P₁⟩⟩ := h₂ I₁ Y X p _ Q₀ Q₀.width R₁.domain R₁.value active₁ R₁.law
  let m₁ : Fin 4 → I₁ → ZMod p := ![a₁,b₁,c₁,e₁]
  let A₁ : Set (Fin 3 → ZMod p) := {v | originalSpatialUncycle v ∈ A₀ ∧ R₁.models m₁ v}
  change OriginalPhysicalSpatialBox p Y A₁ d₂ at P₁
  obtain ⟨Q₁⟩ := rotate_original_physical_spatial_box P₁
  have active₂ (v) (hv : originalSpatialUncycle v ∈ A₁) : originalSpatialPlane v ∈ R₂.domain := by
    simpa only [original_spatial_uncycle_thrice] using (avail _ hv.1.1).2.2
  obtain ⟨a₂,b₂,c₂,e₂,⟨P₂⟩⟩ := h₃ I₂ B Y p _ Q₁ Q₁.width R₂.domain R₂.value active₂ R₂.law
  let m₂ : Fin 4 → I₂ → ZMod p := ![a₂,b₂,c₂,e₂]
  let A₂ : Set (Fin 3 → ZMod p) := {v | originalSpatialUncycle v ∈ A₁ ∧ R₂.models m₂ v}
  change OriginalPhysicalSpatialBox p B A₂ d₃ at P₂
  obtain ⟨Q₂⟩ := rotate_original_physical_spatial_box P₂
  refine ⟨m₀,m₁,m₂,⟨Q₂.enlargeDomain ?_⟩⟩
  intro v hv
  change originalSpatialUncycle v ∈ A₂ at hv
  refine ⟨?_,?_,?_,hv.2⟩
  · simpa only [original_spatial_uncycle_thrice] using hv.1.1.1
  · simpa only [original_spatial_uncycle_thrice] using hv.1.1.2
  · simpa only [original_spatial_uncycle_twice] using hv.1.2

end E138Regularity.PhysicalProbeSampling
