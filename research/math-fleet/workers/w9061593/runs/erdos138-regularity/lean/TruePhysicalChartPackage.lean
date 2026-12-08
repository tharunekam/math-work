import CompleteAnchoredTrueFrequencyModels
import OriginalAnchoredPhysicalSites

open scoped BigOperators
open Finset Classical OMA.AP4Counting E138Regularity.Higher E138Regularity.OriginalMixedMark

namespace E138Regularity.PhysicalProbeSampling

/-- One original chart package records all directions, their genuine sites
relative to its own actual origin, and the models covering every frequency. -/
structure TruePhysicalChartPackage (n p : ℕ) (I : Type*) (q : ℕ := p) where
  origin : Fin (n+1) → ZMod p
  directions : Finset (Fin (n+1) → ZMod p)
  heights : (Fin (n+1) → ZMod p) → Finset (ZMod p)
  generators : (Fin (n+1) → ZMod p) → Finset (AddChar (ZMod p) ℂ)
  vertical : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)
  models : List (Finset (Fin (n+1) → ZMod p) × ((Fin (n+1) → ZMod p) → AddChar (ZMod p) ℂ))

noncomputable def TruePhysicalChartPackage.sites {n p q : ℕ} {I : Type*} [Fact p.Prime]
    (c : TruePhysicalChartPackage n p I q) := originalAnchoredPhysicalSites c.origin c.directions c.heights

def TruePhysicalChartPackage.genuine {n p q : ℕ} {I : Type*} [Fact p.Prime]
    (c : TruePhysicalChartPackage n p I q) (A : Finset ((Fin (n+1) → ZMod p) × ZMod p))
    (F : (Fin (n+1) → ZMod p) → ZMod p → (I → ZMod q)) (axes : List (Equiv.Perm (Fin (n+1))))
    (v : ℕ) (r : ℝ) : Prop :=
  (c.models.length:ℝ)*v*r^2 ≤ 1024*(Fintype.card (Fin (n+1) → ZMod p):ℝ) ∧
  (∀ s ∈ c.models, v ≤ s.1.card ∧ ∀ j ∈ axes, FrequencyLines s.2 j s.1) ∧
  (∀ h ∈ c.directions, ((c.generators h).card:ℝ)*r^2 ≤ 1024 ∧ c.vertical h 0=0 ∧
    (∀ x ∈ complexBohr (c.generators h) 1, ∀ y ∈ complexBohr (c.generators h) 1, x+y ∈ complexBohr (c.generators h) 1 →
      c.vertical h (x+y)=c.vertical h x+c.vertical h y) ∧
    ∀ χ ∈ c.generators h, ∃ s ∈ c.models, h ∈ s.1 ∧ χ=s.2 h) ∧
  (∀ h ∈ c.directions, ∀ z ∈ c.heights h, ∀ U, (corner c.origin h U,z) ∈ A) ∧
  ∀ h ∈ c.directions, ∀ z ∈ c.heights h, ∀ y ∈ c.heights h, c.vertical h (z-y)=
    mixed (fun w => F w z) c.origin h-mixed (fun w => F w y) c.origin h

theorem TruePhysicalChartPackage.genuine_mono {n p q : ℕ} {I : Type*} [Fact p.Prime]
    (c : TruePhysicalChartPackage n p I q) {A R : Finset ((Fin (n+1) → ZMod p) × ZMod p)}
    (sub : R ⊆ A) {F axes v r} (g : c.genuine R F axes v r) : c.genuine A F axes v r :=
  ⟨g.1,g.2.1,g.2.2.1,fun h hh z hz U => sub (g.2.2.2.1 h hh z hz U),g.2.2.2.2⟩

end E138Regularity.PhysicalProbeSampling
