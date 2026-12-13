import Ray

namespace OrdinalRay

open Set SimpleGraph

/-- Add one vertex adjacent to all the vertices of a graph. -/
def vertexCone {V : Type} (G : SimpleGraph V) : SimpleGraph (Option V) where
  Adj x y := match x,y with
    | none,none => False
    | some _,none | none,some _ => True
    | some a,some b => G.Adj a b
  symm := ⟨by rintro (_|x) (_|y) h <;> first | exact h | exact h.symm⟩
  loopless := ⟨by rintro (_|x) h; exact h; exact h.ne rfl⟩

/-- Adding a universal vertex preserves and reflects raylessness. -/
theorem vertexCone_ray_iff {V : Type} (G : SimpleGraph V) : HasRay (vertexCone G) ↔ HasRay G := by
  classical
  constructor
  · rintro ⟨f,inj,edges⟩
    have tail : ∃ k : ℕ, ∀ n : ℕ, f (k+n) ≠ none := by
      by_cases h : ∃ n, f n = none
      · obtain ⟨i,hi⟩ := h
        refine ⟨i+1,fun n eq => ?_⟩
        have := inj (eq.trans hi.symm)
        omega
      · exact ⟨0,fun n eq => h ⟨0+n,eq⟩⟩
    obtain ⟨k,tail⟩ := tail
    have some (n : ℕ) : ∃ a, f (k+n) = Option.some a := by
      cases h : f (k+n) with
      | none => exact (tail n h).elim
      | some a => exact ⟨a,rfl⟩
    choose g hg using some
    refine ⟨g,fun i j eq => Nat.add_left_cancel (inj ((hg i).trans ((congrArg Option.some eq).trans (hg j).symm))),?_⟩
    intro n
    have edge := edges (k+n)
    rw [hg n,show k+n+1 = k+(n+1) by omega,hg (n+1)] at edge
    exact edge
  · rintro ⟨f,inj,edges⟩
    exact ⟨fun n => some (f n),Option.some_injective _ |>.comp inj,edges⟩

/-- An edge-preserving injection from the cone back into the original
graph forces an infinite clique, given by the orbit of the new vertex. -/
theorem infinite_clique_of_cone_embedding {V : Type} (G : SimpleGraph V) (e : Option V ↪ V)
    (edges : ∀ {x y}, (vertexCone G).Adj x y → G.Adj (e x) (e y)) :
    ∃ v : ℕ → V, Function.Injective v ∧ ∀ i j, i < j → G.Adj (v i) (v j) := by
  let v : ℕ → V := Nat.rec (e none) (fun _ x => e (some x))
  have apart (i j : ℕ) (h : i < j) : v i ≠ v j := by
    induction i generalizing j with
    | zero =>
      cases j with
      | zero => omega
      | succ j => exact fun eq => (by cases (show (none : Option V) = some (v j) from e.injective eq))
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j => exact fun eq => ih j (by omega) (Option.some.inj (e.injective eq))
  refine ⟨v,fun i j eq => le_antisymm (le_of_not_gt (fun lt => apart j i lt eq.symm))
    (le_of_not_gt (fun lt => apart i j lt eq)),?_⟩
  intro i
  induction i with
  | zero =>
    intro j lt
    cases j with
    | zero => omega
    | succ j => exact edges (x := none) (y := some (v j)) trivial
  | succ i ih =>
    intro j lt
    cases j with
    | zero => omega
    | succ j => exact edges (x := some (v i)) (y := some (v j)) (ih j (by omega))

theorem rayless_forbids_cone_embedding {V : Type} (G : SimpleGraph V) (no : ¬ HasRay G) :
    ¬ ∃ e : Option V ↪ V, ∀ {x y}, (vertexCone G).Adj x y → G.Adj (e x) (e y) := by
  rintro ⟨e,edges⟩
  obtain ⟨v,inj,all⟩ := infinite_clique_of_cone_embedding G e edges
  exact no ⟨v,inj,fun n => all n (n+1) (Nat.lt_succ_self n)⟩

end OrdinalRay

#print axioms OrdinalRay.vertexCone_ray_iff
#print axioms OrdinalRay.infinite_clique_of_cone_embedding
#print axioms OrdinalRay.rayless_forbids_cone_embedding
