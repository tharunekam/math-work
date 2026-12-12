import SpanIntegers

/-! Numeric identifiers keep output-cell membership computable. The real span
and cone only enter the soundness proof, independently of the list lookup. -/
namespace W160MeshNodes
open scoped BigOperators
open W160ClosedMesh W160FaceFan W160SpanBasis W160SpanIntegers

variable {X U H F : Type*} [Fintype X] [Fintype F]

def output {c : ℕ} (apex : U) (families : Fin c → List (List U)) : List (List U) :=
  (List.ofFn families).flatten.map fun vs => apex :: vs

def Located (vertex : U → X → ℝ) (family : List (List U)) (w : X → ℝ) : Prop :=
  ∃ vs ∈ family, Cone X (vs.map vertex) w

omit [Fintype X] in
theorem leaf [Fintype X] {n : ℕ} (vertex : U → X → ℝ) (b : Fin n → U)
    (L : Fin n → (X → ℝ) →ₗ[ℝ] ℝ)
    (diagonal : ∀ i, 0 < L i (vertex (b i)))
    (off : ∀ i j, j ≠ i → L i (vertex (b j)) = 0)
    (w : X → ℝ) (hw : w ∈ Submodule.span ℝ (Set.range fun i => vertex (b i)))
    (feasible : ∀ i, 0 ≤ L i w) : Located vertex [List.ofFn b] w := by
  refine ⟨List.ofFn b, by simp, ?_⟩
  have hmap : (List.ofFn b).map vertex =
      List.ofFn (fun i => vertex (b i)) := by
    rw [List.map_ofFn]
    apply congrArg (fun f : Fin n → X → ℝ => List.ofFn f)
    funext i
    rfl
  rw [hmap]
  exact simplex_leaf (fun i => vertex (b i)) L diagonal off w hw feasible

theorem branch {c : ℕ} (vertex : U → X → ℝ) (apex : U) (rows : H → X → ℝ)
    (facet : F → H) (index : F → Fin c) (P : Submodule ℝ (X → ℝ))
    (child : Fin c → Submodule ℝ (X → ℝ)) (families : Fin c → List (List U))
    (apex_in : vertex apex ∈ P) (pos_apex : ∀ h, 0 ≤ row (vertex apex) (rows h))
    (live : ∃ f, 0 < row (vertex apex) (rows (facet f)))
    (coef : H → F → ℝ) (nonneg : ∀ h f, 0 ≤ coef h f)
    (dual : ∀ v ∈ P, ∀ h, row v (rows h) = ∑ f, coef h f * row v (rows (facet f)))
    (kernel : ∀ f, 0 < row (vertex apex) (rows (facet f)) →
      ∀ z ∈ P, row z (rows (facet f)) = 0 → z ∈ child (index f))
    (subs : ∀ i w, w ∈ child i → (∀ h, 0 ≤ row w (rows h)) → Located vertex (families i) w)
    (w : X → ℝ) (hw : w ∈ P) (feasible : ∀ h, 0 ≤ row w (rows h)) :
    Located vertex (output apex families) w := by
  let ft : F → List (X → ℝ) → Prop :=
    fun f vs => ∃ ids ∈ families (index f), ids.map vertex = vs
  have hh (f : F) (_ : 0 < row (vertex apex) (rows (facet f))) (z : X → ℝ)
      (hz : z ∈ child (index f)) (hf : ∀ h, 0 ≤ row z (rows h)) :
      ∃ vs, ft f vs ∧ Cone X vs z := by
    obtain ⟨ids, hi, hc⟩ := subs _ _ hz hf
    exact ⟨ids.map vertex, ⟨ids, hi, rfl⟩, hc⟩
  obtain ⟨f, vs, ⟨ids, hin, he⟩, hc⟩ :=
    W160FaceFan.branch rows facet P (fun f => child (index f)) (vertex apex)
      apex_in pos_apex live coef nonneg dual kernel ft hh w hw feasible
  refine ⟨apex :: ids, ?_, ?_⟩
  · apply List.mem_map.mpr
    refine ⟨ids, List.mem_flatten.mpr ⟨families (index f), ?_, hin⟩, rfl⟩
    exact List.mem_ofFn.mpr ⟨index f, rfl⟩
  · simpa only [List.map_cons, he] using hc

end W160MeshNodes
