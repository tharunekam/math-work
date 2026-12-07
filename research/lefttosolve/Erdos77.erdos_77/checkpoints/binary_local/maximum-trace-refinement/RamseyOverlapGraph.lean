import RamseyMaximumTraces
import RamseyOverlapArithmetic

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A common red/blue neighborhood avoids both k-cliques: the red pole
extends every red clique, and the blue pole every blue one. -/
theorem mixed_column (k : ℕ) (v i : V) (red : G.CliqueFree (k+1))
    (blue : Gᶜ.CliqueFree (k+1)) :
    ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card ≤ diagonalRamsey k-1 := by
  classical
  by_contra! excess
  have enough : classicalRamsey k k ≤ ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card := by
    change diagonalRamsey k ≤ _
    omega
  rcases Erdos77Bounds.clique_or_compl_of_classicalRamsey_le_card G k k _ enough with
    ⟨C,sub,hit⟩ | ⟨C,sub,hit⟩
  · exact red _ (hit.insert (fun x hx =>
      by simpa only [SimpleGraph.mem_neighborFinset] using (Finset.mem_filter.mp (sub hx)).1))
  · exact blue _ (hit.insert (fun x hx => ((Finset.mem_filter.mp (sub hx)).2).symm))

/-- At a maximum red-degree vertex, double count blue edges out of its
red neighborhood. The column indexed by the vertex itself is empty. -/
theorem max_degree_mixed_product (k : ℕ) (v : V) (maximal : ∀ x, G.degree x≤G.degree v)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    G.degree v * Gᶜ.degree v ≤ (Fintype.card V-1)*(diagonalRamsey k-1) := by
  classical
  let T := (Finset.univ : Finset V).erase v
  have lo (x : V) (hx : x ∈ G.neighborFinset v) :
      Gᶜ.degree v ≤ (T.filter (fun i => Gᶜ.Adj x i)).card := by
    have eq : T.filter (fun i => Gᶜ.Adj x i) = Gᶜ.neighborFinset x := by
      ext i
      simp only [T,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,
        SimpleGraph.mem_neighborFinset]
      constructor
      · exact And.right
      · intro edge
        refine ⟨?_,edge⟩
        rintro rfl
        apply edge.2
        apply SimpleGraph.Adj.symm
        simpa only [SimpleGraph.mem_neighborFinset] using hx
    rw [eq,SimpleGraph.card_neighborFinset_eq_degree,SimpleGraph.degree_compl,SimpleGraph.degree_compl]
    have bound := maximal x
    omega
  have hi (i : V) (_ : i ∈ T) :
      ((G.neighborFinset v).filter (fun x => Gᶜ.Adj x i)).card ≤ diagonalRamsey k-1 :=
    mixed_column G k v i red blue
  have count := Finset.card_nsmul_le_card_nsmul (r := fun x i : V => Gᶜ.Adj x i)
    (s := G.neighborFinset v) (t := T) (m := Gᶜ.degree v) (n := diagonalRamsey k-1) lo hi
  simpa only [T,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_erase_of_mem (Finset.mem_univ v),Finset.card_univ] using count

/-- A common cap q(R_k−1) on both color degrees now yields q²/(q−1)
instead of summing the two degree caps. -/
theorem order_of_two_degree_caps (k q : ℕ) (hk : 2≤k) (one : 1≤q) (v0 : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1))
    (rCap : ∀ v, G.degree v≤q*(diagonalRamsey k-1))
    (bCap : ∀ v, Gᶜ.degree v≤q*(diagonalRamsey k-1)) :
    (q-1)*(Fintype.card V-1) ≤ q*q*(diagonalRamsey k-1) := by
  classical
  obtain ⟨v,_,maximal⟩ := Finset.exists_max_image Finset.univ (fun x : V => G.degree x) ⟨v0,Finset.mem_univ _⟩
  have prod := max_degree_mixed_product G k v (fun x => maximal x (Finset.mem_univ _)) red blue
  have rg := G.degree_lt_card_verts v
  have add : G.degree v+Gᶜ.degree v=Fintype.card V-1 := by
    rw [SimpleGraph.degree_compl]
    omega
  have base := Erdos77Bounds.le_diagonalRamsey k
  exact improve _ _ q _ _ (by omega) one add (rCap v) (bCap v) prod

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_column
#print axioms Erdos77Overlap.max_degree_mixed_product
#print axioms Erdos77Overlap.order_of_two_degree_caps
