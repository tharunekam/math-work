import RamseyAllWidthRamsey

namespace Erdos77Traces

open Finset SimpleGraph

private theorem fixed_clique_face {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k r : ℕ) (rk : r≤k) (v : V) (I J : Finset V)
    (inside : I⊆G.neighborFinset v) (clique : G.IsClique (I : Set V))
    (js : J⊆I) (size : J.card=r) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (((G.neighborFinset v)\I).filter (fun x => J⊆I.filter (fun i => G.Adj i x))).card≤
      classicalRamsey (k-r) (k+1)-1 := by
  classical
  let P := ((G.neighborFinset v)\I).filter (fun x => J⊆I.filter (fun i => G.Adj i x))
  by_contra! large
  have enough : classicalRamsey (k-r) (k+1)≤P.card := by dsimp [P]; omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G (k-r) (k+1) P enough with
    ⟨C,sub,cl⟩ | ⟨C,_,cl⟩
  · have outside {x : V} (hx : x∈C) : x∈G.neighborFinset v\I := (Finset.mem_filter.mp (sub hx)).1
    have dis : Disjoint J C := Finset.disjoint_left.mpr
        (fun _ hj hc => (Finset.mem_sdiff.mp (outside hc)).2 (js hj))
    have cross {i x : V} (hi : i∈J) (hx : x∈C) : G.Adj i x :=
      (Finset.mem_filter.mp ((Finset.mem_filter.mp (sub hx)).2 hi)).2
    have joined : G.IsClique ((J∪C : Finset V) : Set V) := by
      intro x hx y hy ne
      rcases Finset.mem_union.mp hx with hx|hx <;> rcases Finset.mem_union.mp hy with hy|hy
      · exact clique (js hx) (js hy) ne
      · exact cross hx hy
      · exact (cross hy hx).symm
      · exact cl.isClique hx hy ne
    have card : (J∪C).card=k := by
      rw [Finset.card_union_of_disjoint dis,size,cl.card_eq]
      omega
    have core : G.IsNClique k (J∪C) := ⟨joined,card⟩
    apply red _ (core.insert ?_)
    intro x hx
    apply SimpleGraph.mem_neighborFinset.mp
    rcases Finset.mem_union.mp hx with h|h
    · exact inside (js h)
    · exact (Finset.mem_sdiff.mp (outside h)).1
  · exact blue _ cl

private theorem large_oriented_degree {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k h m d s : ℕ) (dm : d≤m) (sr : s+1≤k)
    (pins : classicalRamsey m (k+1)≤h) (v : V) (enough : h≤G.degree v)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (h-m)*(d.choose (s+1)+(m-d)*d.choose s)≤
      m.choose (s+1)*(classicalRamsey (k-(s+1)) (k+1)-1)+(m*(diagonalRamsey k-1))*d.choose s := by
  classical
  let S := G.neighborFinset v
  have known : S.card=G.degree v := SimpleGraph.card_neighborFinset_eq_degree ..
  have fit : classicalRamsey m (k+1)≤S.card := by omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G m (k+1) S fit with
    ⟨I,inside,cl⟩|⟨C,_,cl⟩
  · let X := S\I
    let present := fun x => I.filter (fun i => G.Adj i x)
    have cols (i : V) (hi : i∈I) : (X.filter (fun x => i∉present x)).card≤diagonalRamsey k-1 := by
      simpa only [X,S,present,Finset.mem_filter,hi,true_and] using opposite_cap G k v i I hi red blue
    have faces (J : Finset V) (hJ : J∈I.powersetCard (s+1)) :
        (X.filter (fun x => J⊆present x)).card≤classicalRamsey (k-(s+1)) (k+1)-1 :=
      fixed_clique_face G k (s+1) sr v I J inside cl.isClique
        (Finset.mem_powersetCard.mp hJ).1 (Finset.mem_powersetCard.mp hJ).2 red blue
    have a := Erdos77TraceConvex.affine_population I X present (fun _ _ => Finset.filter_subset ..)
      (diagonalRamsey k-1) d s (classicalRamsey (k-(s+1)) (k+1)-1) (by simpa only [cl.card_eq] using dm) cols faces
    rw [cl.card_eq] at a
    have least : h-m≤X.card := by
      change h-m≤(S\I).card
      rw [Finset.card_sdiff_of_subset inside,cl.card_eq,known]
      omega
    exact (Nat.mul_le_mul_right _ least).trans a
  · exact False.elim (blue _ cl)

/-- If a half-degree in the actual (k+1)-critical graph forces m pins,
a large diagonal jump places a lower constraint on every fixed
off-diagonal entry R(k-r,k+1), independent of the critical coloring. -/
theorem actual_jump_forces_off_diagonal (k m d s : ℕ) (positive : 0<k) (dm : d≤m) (sr : s+1≤k)
    (pins : classicalRamsey m (k+1)≤(diagonalRamsey (k+1)-2)/2) :
    ((diagonalRamsey (k+1)-2)/2-m)*(d.choose (s+1)+(m-d)*d.choose s)≤
      m.choose (s+1)*(classicalRamsey (k-(s+1)) (k+1)-1)+(m*(diagonalRamsey k-1))*d.choose s := by
  classical
  let h := (diagonalRamsey (k+1)-2)/2
  have z := Erdos77Bounds.le_diagonalRamsey (k+1)
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  let v : Fin (diagonalRamsey (k+1)-1) := ⟨0,by omega⟩
  by_cases big : h≤G.degree v
  · exact large_oriented_degree G k h m d s dm sr pins v big red blue
  · have other : h≤Gᶜ.degree v := by
      rw [SimpleGraph.degree_compl,Fintype.card_fin]
      dsimp [h] at big ⊢
      omega
    exact large_oriented_degree Gᶜ k h m d s dm sr pins v other blue (by simpa using red)

end Erdos77Traces

#print axioms Erdos77Traces.actual_jump_forces_off_diagonal
