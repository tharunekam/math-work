import RamseyRowBallAmbient
import Support

namespace Erdos77RowBalls

open Erdos77Moments Erdos77Common Erdos77Bounds

variable {V : Type*} [Fintype V]

/-- Neighbors of v whose external adjacency row differs in at most D places. -/
noncomputable def nearNeighbors (G : SimpleGraph V) (v : V) (D : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun u => G.Adj v u ∧ externalDistance G v u ≤ D)

/-- Red neighbors of v which cannot extend a red clique containing u. The
diagonal point u is retained since an edge cannot extend to itself. -/
noncomputable def missingNeighbors (G : SimpleGraph V) (v u : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.Adj v x ∧ ¬G.Adj u x)

private theorem nearNeighbors_mem (G : SimpleGraph V) (v w : V) (D : ℕ) :
    w∈nearNeighbors G v D ↔ G.Adj v w ∧ externalDistance G v w≤D := by
  classical
  simp [nearNeighbors]

private theorem missingNeighbors_mem (G : SimpleGraph V) (v w x : V) :
    x∈missingNeighbors G v w ↔ G.Adj v x ∧ ¬G.Adj w x := by
  classical
  simp [missingNeighbors]

theorem missingNeighbors_card (G : SimpleGraph V) (v u : V) :
    (missingNeighbors G v u).card ≤ externalDistance G v u+1 := by
  classical
  let F := Finset.univ.filter (fun x => x≠v ∧ x≠u ∧ ¬(G.Adj u x ↔ G.Adj v x))
  have sub : missingNeighbors G v u ⊆ insert u F := by
    intro x hx
    obtain ⟨vx,ux⟩ := (Finset.mem_filter.mp hx).2
    by_cases xu : x=u
    · exact Finset.mem_insert.mpr (Or.inl xu)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,vx.ne.symm,xu,fun h => ux (h.mpr vx)⟩))
  have num : externalDistance G v u=F.card := by
    exact sum_bit_card Finset.univ (fun x => x≠v ∧ x≠u ∧ ¬(G.Adj u x ↔ G.Adj v x))
  rw [num]
  exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)

/-- A near-neighbor set larger than s(D+1) contains a clique of order s+1.
All the vertices of that clique have rows within the prescribed distance of v. -/
theorem clique_in_nearNeighbors (G : SimpleGraph V) (v : V) (D s : ℕ)
    (many : s*(D+1)<(nearNeighbors G v D).card) :
    ∃ T ⊆ nearNeighbors G v D,G.IsNClique (s+1) T := by
  classical
  let C := nearNeighbors G v D
  have grow : ∀ n : ℕ,n≤s+1 → ∃T ⊆ C,G.IsNClique n T := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨∅,Finset.empty_subset _,by simp⟩
    | succ n ih =>
      intro h
      obtain ⟨T,sub,hit⟩ := ih (by omega)
      let E := T.biUnion (missingNeighbors G v)
      have finiteCost : E.card≤T.card*(D+1) :=
        Finset.card_biUnion_le_card_mul T _ _ (fun w hw =>
          (missingNeighbors_card G v w).trans (Nat.add_le_add_right ((Finset.mem_filter.mp (sub hw)).2.2) 1))
      have space : E.card<C.card := by
        rw [hit.card_eq] at finiteCost
        exact (finiteCost.trans (Nat.mul_le_mul_right _ (show n≤s by omega))).trans_lt many
      have outsider : ¬C⊆E := fun inc => (Nat.not_lt_of_ge (Finset.card_le_card inc)) space
      obtain ⟨x,hx,out⟩ : ∃x∈C,x∉E := by
        by_contra! all
        exact outsider all
      have vx := (Finset.mem_filter.mp hx).2.1
      refine ⟨insert x T,Finset.insert_subset hx sub,hit.insert ?_⟩
      intro w hw
      by_contra missed
      exact out (Finset.mem_biUnion.mpr ⟨w,hw,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,vx,fun h => missed h.symm⟩⟩)
  exact grow (s+1) (Nat.le_refl _)

/-- If a near-neighbor clique has s vertices, removing at most s(D+1)
neighbors of the center leaves a common neighborhood of its union with v.
The latter has order strictly below the smaller off-diagonal Ramsey number. -/
theorem degree_bound_of_near_clique (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {D s k l : ℕ} (T : Finset V) (near : T ⊆ nearNeighbors G v D) (hit : G.IsNClique s T)
    (scale : s+1≤k) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree l) :
    G.degree v ≤ s*(D+1)+(SimpleGraph.classicalRamsey (k-(s+1)) l-1) := by
  classical
  let E := T.biUnion (missingNeighbors G v)
  let K := insert v T
  let U := commonFinset G K
  have triangle : G.IsNClique (s+1) K :=
    hit.insert (fun w hw => ((nearNeighbors_mem G v w D).mp (near hw)).1)
  have residual : U.card ≤ SimpleGraph.classicalRamsey (k-(s+1)) l-1 := by
    apply common_card_le_of_ramsey_bound (a:=s+1) (b:=k-(s+1)) (k:=l) (s:=K)
      (by simpa only [Nat.add_sub_of_le scale] using red) blue triangle
    · intro w hw x hx
      exact (mem_commonFinset G K x).mp hx w hw
    · intro enough
      exact clique_or_compl_of_classicalRamsey_le_card G (k-(s+1)) l U (by omega)
  have cost : E.card≤s*(D+1) := by
    rw [←hit.card_eq]
    exact Finset.card_biUnion_le_card_mul T _ _ (fun w hw =>
      (missingNeighbors_card G v w).trans (Nat.add_le_add_right ((nearNeighbors_mem G v w D).mp (near hw)).2 1))
  have cover : G.neighborFinset v ⊆ E ∪ U := by
    intro x hx
    have vx := (G.mem_neighborFinset v x).mp hx
    by_cases bad : x∈E
    · exact Finset.mem_union_left _ bad
    · apply Finset.mem_union_right
      apply (mem_commonFinset G K x).mpr
      intro w hw
      rcases Finset.mem_insert.mp hw with eqn|t
      · subst w
        exact vx
      · by_contra missed
        exact bad (Finset.mem_biUnion.mpr ⟨w,t,(missingNeighbors_mem G v w x).mpr ⟨vx,missed⟩⟩)
  rw [←G.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add cost residual))

/-- At every scale, a vertex of very high degree has few same-color neighbors
whose outside adjacency rows are near it. This connects row profiles at the
large ambient level to an explicit smaller, one-color Ramsey threshold. -/
theorem near_degree_dichotomy (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    {D s k l : ℕ} (scale : s+2≤k) (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree l) :
    (nearNeighbors G v D).card ≤ s*(D+1) ∨
      G.degree v ≤ (s+1)*(D+1)+(SimpleGraph.classicalRamsey (k-(s+2)) l-1) := by
  by_cases few : (nearNeighbors G v D).card≤s*(D+1)
  · exact Or.inl few
  · obtain ⟨T,sub,hit⟩ := clique_in_nearNeighbors G v D s (Nat.lt_of_not_ge few)
    exact Or.inr (degree_bound_of_near_clique G v T sub hit scale red blue)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.missingNeighbors_card
#print axioms Erdos77RowBalls.clique_in_nearNeighbors
#print axioms Erdos77RowBalls.degree_bound_of_near_clique
#print axioms Erdos77RowBalls.near_degree_dichotomy
