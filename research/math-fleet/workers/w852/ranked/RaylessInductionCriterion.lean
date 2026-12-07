import RaylessComponentInduction

namespace OrdinalRay

open SimpleGraph Set

/-- A ray living entirely in the specified ambient vertex set. -/
def HasRayIn {V : Type} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ f : ℕ → V, Function.Injective f ∧ (∀ n, f n ∈ S) ∧ ∀ n, G.Adj (f n) (f (n+1))

/-- A ray stays in one component of its carrier. -/
theorem raylessOn_closedUnderComponents {V : Type} (G : SimpleGraph V) :
    ClosedUnderComponents G (fun S => ¬ HasRayIn G S) := by
  intro S all
  rintro ⟨f,inj,inside,edges⟩
  let H := G.induce S
  let x (n : ℕ) : S := ⟨f n,inside n⟩
  let k := H.connectedComponentMk (x 0)
  have belongs (n : ℕ) : x n ∈ k.supp := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (k.mem_supp_congr_adj (show H.Adj (x n) (x (n+1)) from edges n)).mp ih
  exact all k ⟨f,inj,fun n => ⟨x n,belongs n,rfl⟩,edges⟩

/-- Deleting a single vertex from a ray leaves an infinite tail. -/
theorem raylessOn_restore_vertex {V : Type} (G : SimpleGraph V) (S : Set V) (v : V)
    (good : ¬ HasRayIn G (S \ {v})) : ¬ HasRayIn G S := by
  classical
  rintro ⟨f,inj,inside,edges⟩
  have after : ∃ k : ℕ, ∀ n : ℕ, f (k+n) ≠ v := by
    by_cases some : ∃ i, f i = v
    · obtain ⟨i,hi⟩ := some
      refine ⟨i+1,?_⟩
      intro n eq
      have contradiction := inj (eq.trans hi.symm)
      omega
    · exact ⟨0,fun n eq => some ⟨0+n,eq⟩⟩
  obtain ⟨k,avoids⟩ := after
  exact good ⟨fun n => f (k+n), fun _ _ eq => Nat.add_left_cancel (inj eq),
    fun n => ⟨inside _,avoids n⟩, fun n => edges (k+n)⟩

/-- Raylessness is exactly validity of structural induction by component
unions and single-vertex restorations. The criterion ranges over all
properties of vertex sets, with no countability hypothesis. -/
theorem rayless_iff_component_induction {V : Type} (G : SimpleGraph V) :
    ¬ HasRay G ↔ ∀ P : Set V → Prop, ClosedUnderComponents G P →
      (∀ (S : Set V) (v : V), P (S \ {v}) → P S) → ∀ S : Set V, P S := by
  constructor
  · exact fun no P comp add => rayless_component_induction G no P comp add
  · intro scheme
    have no := scheme (fun S => ¬ HasRayIn G S) (raylessOn_closedUnderComponents G)
      (raylessOn_restore_vertex G) Set.univ
    rintro ⟨f,inj,edges⟩
    exact no ⟨f,inj,fun _ => trivial,edges⟩

end OrdinalRay

#print axioms OrdinalRay.raylessOn_closedUnderComponents
#print axioms OrdinalRay.raylessOn_restore_vertex
#print axioms OrdinalRay.rayless_iff_component_induction
