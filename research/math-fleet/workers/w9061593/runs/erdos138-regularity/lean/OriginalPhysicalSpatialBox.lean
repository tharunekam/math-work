import Mathlib

namespace E138Regularity.PhysicalProbeSampling
open Finset

/-- A common-stride marked box in the original prime. Its range is an
arbitrary set of physical triples, so previously established values
of other coordinate faces can be retained in successive refinements. -/
structure OriginalPhysicalSpatialBox (p B : ℕ) [Fact p.Prime] (A : Set (Fin 3 → ZMod p)) (d : ℝ) where
  K : ℕ
  positive : 0<K
  width : B≤K
  len : Fin 3 → ℕ
  shape : ∀ i, K≤len i ∧ len i<2*K
  base : Fin 3 → ZMod p
  step : ZMod p
  nonzero : step≠0
  drift : 48*(step.val*K)≤p
  marks : Finset ((i : Fin 3) → Fin (len i))
  mass : d*(Fintype.card ((i : Fin 3) → Fin (len i)):ℝ) ≤ marks.card
  actual : ∀ u ∈ marks, (fun i => base i+(u i).val • step) ∈ A

def originalSpatialTripleEquiv (L : Fin 3 → ℕ) :
    ((i : Fin 3) → Fin (L i)) ≃ ((Fin (L 0) × Fin (L 1)) × Fin (L 2)) :=
  { toFun := fun u => ((u 0,u 1),u 2)
    invFun := fun v => Fin.cons v.1.1 (Fin.cons v.1.2 (Fin.cons v.2 (fun i => Fin.elim0 i)))
    left_inv := by intro u; funext i; fin_cases i <;> rfl
    right_inv := by rintro ⟨⟨x,y⟩,z⟩; rfl }

/-- A biaffine in chart indices has a single biaffine expression in
the original physical field coordinates, even when the chart has a
translated, unwrapped intercept. -/
theorem biaffine_on_original_physical_coordinates {I K : Type*} [Field K]
    (x₀ y₀ q : K) (nz : q≠0) (a b c d : I → K) :
    ∃ A B C D : I → K, ∀ i x y,
      a i+x*b i+y*c i+(x*y)*d i =
      A i+(x₀+x*q)*B i+(y₀+y*q)*C i+((x₀+x*q)*(y₀+y*q))*D i := by
  let D (i : I) := d i/q^2
  let B (i : I) := b i/q-y₀*D i
  let C (i : I) := c i/q-x₀*D i
  let A (i : I) := a i-x₀*(b i/q)-y₀*(c i/q)+(x₀*y₀)*D i
  refine ⟨A,B,C,D,?_⟩
  intro i x y
  dsimp only [A,B,C,D]
  field_simp [nz]
  ring

end E138Regularity.PhysicalProbeSampling
