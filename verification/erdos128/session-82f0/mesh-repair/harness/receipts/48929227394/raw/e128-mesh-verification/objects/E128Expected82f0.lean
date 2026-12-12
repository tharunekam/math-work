import MeshNodes

/- Independent literal guards for the original generic MeshNodes interfaces.
Every span, sign, dual, kernel and child-coverage hypothesis is retained.
Located and output are also expanded explicitly; Cone keeps its original
ordered nonnegative-combination semantics from the pinned FaceFan source.
This generic helper proves no concrete mesh coverage or registered target. -/
set_option autoImplicit false

namespace E128Expected82f0
open scoped BigOperators

theorem located_semantics {X U : Type*}
    (vertex : U → X → ℝ) (family : List (List U)) (w : X → ℝ) :
    W160MeshNodes.Located vertex family w ↔
      ∃ vs ∈ family, W160FaceFan.Cone X (vs.map vertex) w := Iff.rfl

theorem output_semantics {U : Type*} {c : ℕ}
    (apex : U) (families : Fin c → List (List U)) :
    W160MeshNodes.output apex families =
      (List.ofFn families).flatten.map (fun vs => apex :: vs) := rfl

theorem exact_type {X U : Type*} [Fintype X] {n : ℕ}
    (vertex : U → X → ℝ) (b : Fin n → U)
    (L : Fin n → (X → ℝ) →ₗ[ℝ] ℝ)
    (diagonal : ∀ i, 0 < L i (vertex (b i)))
    (off : ∀ i j, j ≠ i → L i (vertex (b j)) = 0)
    (w : X → ℝ)
    (hw : w ∈ Submodule.span ℝ (Set.range fun i => vertex (b i)))
    (feasible : ∀ i, 0 ≤ L i w) :
    ∃ vs ∈ [List.ofFn b], W160FaceFan.Cone X (vs.map vertex) w := by
  exact W160MeshNodes.leaf vertex b L diagonal off w hw feasible

theorem leaf_original_type {X U : Type*} [Fintype X] {n : ℕ}
    (vertex : U → X → ℝ) (b : Fin n → U)
    (L : Fin n → (X → ℝ) →ₗ[ℝ] ℝ)
    (diagonal : ∀ i, 0 < L i (vertex (b i)))
    (off : ∀ i j, j ≠ i → L i (vertex (b j)) = 0)
    (w : X → ℝ)
    (hw : w ∈ Submodule.span ℝ (Set.range fun i => vertex (b i)))
    (feasible : ∀ i, 0 ≤ L i w) :
    W160MeshNodes.Located vertex [List.ofFn b] w := by
  exact W160MeshNodes.leaf vertex b L diagonal off w hw feasible

theorem branch_exact_type {X U H F : Type*} [Fintype X] [Fintype F] {c : ℕ}
    (vertex : U → X → ℝ) (apex : U) (rows : H → X → ℝ)
    (facet : F → H) (index : F → Fin c) (P : Submodule ℝ (X → ℝ))
    (child : Fin c → Submodule ℝ (X → ℝ)) (families : Fin c → List (List U))
    (apex_in : vertex apex ∈ P)
    (pos_apex : ∀ h, 0 ≤ ∑ x, vertex apex x * rows h x)
    (live : ∃ f, 0 < ∑ x, vertex apex x * rows (facet f) x)
    (coef : H → F → ℝ) (nonneg : ∀ h f, 0 ≤ coef h f)
    (dual : ∀ v ∈ P, ∀ h,
      (∑ x, v x * rows h x) = ∑ f, coef h f * (∑ x, v x * rows (facet f) x))
    (kernel : ∀ f, 0 < (∑ x, vertex apex x * rows (facet f) x) →
      ∀ z ∈ P, (∑ x, z x * rows (facet f) x) = 0 → z ∈ child (index f))
    (subs : ∀ i w, w ∈ child i → (∀ h, 0 ≤ ∑ x, w x * rows h x) →
      ∃ vs ∈ families i, W160FaceFan.Cone X (vs.map vertex) w)
    (w : X → ℝ) (hw : w ∈ P) (feasible : ∀ h, 0 ≤ ∑ x, w x * rows h x) :
    ∃ vs ∈ (List.ofFn families).flatten.map (fun vs => apex :: vs),
      W160FaceFan.Cone X (vs.map vertex) w := by
  exact W160MeshNodes.branch vertex apex rows facet index P child families
    apex_in pos_apex live coef nonneg dual kernel subs w hw feasible

theorem branch_original_type {X U H F : Type*} [Fintype X] [Fintype F] {c : ℕ}
    (vertex : U → X → ℝ) (apex : U) (rows : H → X → ℝ)
    (facet : F → H) (index : F → Fin c) (P : Submodule ℝ (X → ℝ))
    (child : Fin c → Submodule ℝ (X → ℝ)) (families : Fin c → List (List U))
    (apex_in : vertex apex ∈ P)
    (pos_apex : ∀ h, 0 ≤ W160ClosedMesh.row (vertex apex) (rows h))
    (live : ∃ f, 0 < W160ClosedMesh.row (vertex apex) (rows (facet f)))
    (coef : H → F → ℝ) (nonneg : ∀ h f, 0 ≤ coef h f)
    (dual : ∀ v ∈ P, ∀ h, W160ClosedMesh.row v (rows h) =
      ∑ f, coef h f * W160ClosedMesh.row v (rows (facet f)))
    (kernel : ∀ f, 0 < W160ClosedMesh.row (vertex apex) (rows (facet f)) →
      ∀ z ∈ P, W160ClosedMesh.row z (rows (facet f)) = 0 → z ∈ child (index f))
    (subs : ∀ i w, w ∈ child i → (∀ h, 0 ≤ W160ClosedMesh.row w (rows h)) →
      W160MeshNodes.Located vertex (families i) w)
    (w : X → ℝ) (hw : w ∈ P) (feasible : ∀ h, 0 ≤ W160ClosedMesh.row w (rows h)) :
    W160MeshNodes.Located vertex (W160MeshNodes.output apex families) w := by
  exact W160MeshNodes.branch vertex apex rows facet index P child families
    apex_in pos_apex live coef nonneg dual kernel subs w hw feasible

end E128Expected82f0
