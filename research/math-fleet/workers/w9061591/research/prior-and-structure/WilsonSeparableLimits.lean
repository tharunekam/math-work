import WilsonDenseLimits
import WilsonSmearCompactness

namespace W9061591.WilsonLimits
open W9061591.WilsonUV Filter Set TopologicalSpace
open scoped Topology

theorem iterated_for_separable_tests {J : Type*} [Countable J] (X : J → Type*)
    [∀ j, PseudoMetricSpace (X j)] [∀ j, SeparableSpace (X j)]
    (v : ℕ → ℕ → (j : J) → X j → ℂ) (K : J → ℝ) (pos : ∀ j, 0 ≤ K j)
    (lip : ∀ N p j x y, dist (v N p j x) (v N p j y) ≤ K j*dist x y)
    (bounded : ∀ j x, ∃ B : ℝ, ∀ N p, ‖v N p j x‖ ≤ B) :
    ∃ (φ ψ : ℕ → ℕ), StrictMono φ ∧ StrictMono ψ ∧
      ∃ (row : ℕ → (j : J) → X j → ℂ) (lim : (j : J) → X j → ℂ),
        (∀ p j x, Tendsto (fun n => v (φ n) p j x) atTop (𝓝 (row p j x))) ∧
        ∀ j x, Tendsto (fun k => row (ψ k) j x) atTop (𝓝 (lim j x)) := by
  classical
  choose D small dense using fun j => TopologicalSpace.exists_countable_dense (X j)
  letI : ∀ j, Countable ↥(D j) := fun j => (small j).to_subtype
  let I := (j : J) × ↥(D j)
  choose B hB using bounded
  let uv := fun (N : ℕ) (t : I × ℕ) => v N t.2 t.1.1 t.1.2.val
  obtain ⟨φ,h,m,_,_,cv⟩ := selected_complex_limits uv (fun t => B t.1.1 t.1.2.val)
    (fun n t => hB _ _ n t.2) univ isClosed_univ (Eventually.of_forall (fun _ => mem_univ _)).frequently
  have inner (p : ℕ) (j : J) (x : X j) : ∃ a, Tendsto (fun n => v (φ n) p j x) atTop (𝓝 a) := by
    apply extend_from_dense (fun n y => v (φ n) p j y) (K j) (pos j) (fun n => lip (φ n) p j) (dense j) _ x
    intro y hy
    let t : I := ⟨j,⟨y,hy⟩⟩
    exact ⟨h (t,p),cv (t,p)⟩
  choose row hr using inner
  have rowBound (p : ℕ) (j : J) (x : X j) : ‖row p j x‖ ≤ B j x :=
    le_of_tendsto_of_tendsto' (hr p j x).norm tendsto_const_nhds (fun n => hB j x (φ n) p)
  have rowLip (p : ℕ) (j : J) := limit_lipschitz (fun n y => v (φ n) p j y) (K j)
    (fun n => lip (φ n) p j) (row p j) (hr p j)
  let outer := fun (p : ℕ) (t : I) => row p t.1 t.2.val
  obtain ⟨ψ,h',m',_,_,cv'⟩ := selected_complex_limits outer (fun t => B t.1 t.2.val)
    (fun p t => rowBound p t.1 t.2.val) univ isClosed_univ (Eventually.of_forall (fun _ => mem_univ _)).frequently
  have vol (j : J) (x : X j) : ∃ a, Tendsto (fun k => row (ψ k) j x) atTop (𝓝 a) := by
    apply extend_from_dense (fun k y => row (ψ k) j y) (K j) (pos j) (fun k => rowLip (ψ k) j) (dense j) _ x
    intro y hy
    let t : I := ⟨j,⟨y,hy⟩⟩
    exact ⟨h' t,cv' t⟩
  choose lim hl using vol
  exact ⟨φ,ψ,m,m',row,lim,hr,hl⟩

end W9061591.WilsonLimits
