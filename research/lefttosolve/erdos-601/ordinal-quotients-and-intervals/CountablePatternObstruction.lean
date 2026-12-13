import FiniteRowIndependentFamilies

/-! # Failure of finite-pattern packing at countable cardinality -/

namespace OrdinalRay

open Set SimpleGraph

/-- At countable cardinality, unbounded finite pattern sizes can defeat
packing. The rows of sizes 1,2,3,... avoid every finite vertex set, yet
every two different rows have an edge between them in one rayless graph. -/
theorem countable_unbounded_pattern_obstruction :
    ∃ (G : SimpleGraph (Σ n : ℕ, Fin (n+1))) (F : ℕ → Finset (Σ n : ℕ, Fin (n+1))),
      ¬ HasRay G ∧ (∀ n, (F n).card = n+1) ∧
      (∀ C : Finset (Σ n : ℕ, Fin (n+1)), ∃ n, ∀ x ∈ F n, x ∉ C) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j) ∧ ∃ x ∈ F i, ∃ y ∈ F j, G.Adj x y) := by
  classical
  let a : ℕ → ℕ := id
  let G := finiteWidthGraph a ⊤
  let row (n : ℕ) : Fin (n+1) ↪ Σ n : ℕ, Fin (n+1) :=
    ⟨fun x => (⟨n,x⟩ : Σ j : ℕ, Fin (j+1)),fun _ _ h =>
      Fin.ext (congrArg (fun z : Σ j : ℕ, Fin (j+1) => z.2.val) h)⟩
  let F (n : ℕ) := Finset.univ.map (row n)
  have first {n : ℕ} {x : Σ n : ℕ, Fin (n+1)} (h : x ∈ F n) : x.1 = n := by
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp h
    rfl
  have inside (n : ℕ) (v : Fin (n+1)) : (⟨n,v⟩ : Σ n : ℕ, Fin (n+1)) ∈ F n :=
    Finset.mem_map.mpr ⟨v,Finset.mem_univ _,rfl⟩
  have crosses : dependentRowInteraction G = ⊤ := finite_width_graph_realizes a ⊤
  refine ⟨G,F,finite_width_graph_rayless a (fun k => ?_) ⊤,fun n => by simp [F],?_,?_⟩
  · simp [a]
  · intro C
    obtain ⟨n,hn⟩ := (C.image Sigma.fst).exists_notMem
    refine ⟨n,fun x hx hc => hn ?_⟩
    exact Finset.mem_image.mpr ⟨x,hc,first hx⟩
  · intro i j ne
    have edge : (dependentRowInteraction G).Adj i j := by rw [crosses]; exact ne
    obtain ⟨_,u,v,h⟩ := edge
    exact ⟨Finset.disjoint_left.mpr (fun _ hx hy => ne ((first hx).symm.trans (first hy))),
      ⟨i,u⟩,inside i u,⟨j,v⟩,inside j v,h⟩

end OrdinalRay

#print axioms OrdinalRay.countable_unbounded_pattern_obstruction
