import ConferenceSaturation
import RamseyRowBallConference

namespace Erdos77RowBalls

open Erdos77Moments Erdos77Conference

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem pair_intersection (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    commonFinset G {u,v}=G.neighborFinset u∩G.neighborFinset v := by
  ext x
  simp

/-- Identify the native signed-row energy with squared absolute differences
of ordinary graph and complement degrees, including the one-vertex case. -/
theorem degreeImbalance_sq_signed (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((degreeImbalance G v : ℕ) : ℤ)^2=(∑w : V,edgeSign G v w)^2 := by
  have dc:=G.degree_compl v
  have dr:=G.degree_lt_card_verts v
  have eqn : 2*(G.degree v : ℤ)-((Fintype.card V : ℤ)-1)=
      (G.degree v : ℤ)-(Gᶜ.degree v : ℤ) := by omega
  rw [signed_degree,eqn]
  by_cases h : Gᶜ.degree v≤G.degree v
  · have ha : degreeImbalance G v=G.degree v-Gᶜ.degree v := by
      unfold degreeImbalance
      omega
    rw [ha,Nat.cast_sub h]
  · have h' : G.degree v≤Gᶜ.degree v := by omega
    have ha : degreeImbalance G v=Gᶜ.degree v-G.degree v := by
      unfold degreeImbalance
      omega
    rw [ha,Nat.cast_sub h']
    ring

/-- A native two-color Ramsey avoider has a separated set with an explicit
exceptional-set penalty controlled by the slack in the conference bound.
Every distance is measured in the original graph after removing the two
endpoints. All vertices and both edge colors enter the count. -/
theorem avoider_separated_core (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (L : ℕ) (hk : 2≤k) (bp : 0<B)
    (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) :
    ∃S : Finset V,
      3*((((Fintype.card V-S.card)*(L+1)^2 : ℕ) : ℤ))≤
        (Fintype.card V : ℤ)*((Fintype.card V : ℤ)-1)*(4*(B : ℤ)+1-Fintype.card V) ∧
      ∀u∈S,∀v∈S,u≠v → Fintype.card V-1≤externalDistance G u v+2*B+L := by
  let E:=∑v : V,degreeImbalance G v^2
  have signed : (E : ℤ)=∑v : V,(∑w : V,edgeSign G v w)^2 := by
    dsimp only [E]
    push_cast
    exact Finset.sum_congr rfl (fun v _ => degreeImbalance_sq_signed G v)
  have nn : 0≤∑u : V,∑v : V,edgeDeficit G B u v :=
    Finset.sum_nonneg (fun u _ => Finset.sum_nonneg
      (fun v _ => edge_deficit_nonneg G hk bp cap red blue u v))
  have budget:=conference_deficit_identity G B
  rw [←signed] at budget
  have rcap (u v : V) (e : G.Adj u v) :
      (G.neighborFinset u∩G.neighborFinset v).card≤B-1 := by
    rw [←pair_intersection,cap]
    exact pair_cap G hk red blue e
  have bcap (u v : V) (e : Gᶜ.Adj u v) :
      (Gᶜ.neighborFinset u∩Gᶜ.neighborFinset v).card≤B-1 := by
    rw [←pair_intersection,cap]
    exact pair_cap Gᶜ hk blue (by simpa only [compl_compl] using red) e
  obtain ⟨S,cost,sep⟩:=separated_core_of_imbalance_energy G L B E bp le_rfl rcap bcap
  refine ⟨S,?_,sep⟩
  have hp : ((((Fintype.card V-S.card)*(L+1)^2 : ℕ) : ℤ))≤(E : ℤ) := by
    exact_mod_cast cost
  omega

/-- At exact conference order, every distinct pair of rows has identical
exterior distance, independently of the color on the pair. -/
theorem avoider_exact_distance_at_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B : ℕ} (hk : 2≤k) (bp : 0<B)
    (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k)
    (order : Fintype.card V=4*B+1) {u v : V} (ne : u≠v) :
    externalDistance G u v=2*B := by
  have srg:=srg_of_extremal_avoider G hk bp cap order red blue
  have count (x y : V) : (G.neighborFinset x∩G.neighborFinset y).card=
      Fintype.card (G.commonNeighbors x y) := by
    have sets : G.neighborFinset x∩G.neighborFinset y=(G.commonNeighbors x y).toFinset := by
      ext z
      simp only [Finset.mem_inter,SimpleGraph.mem_neighborFinset,Set.mem_toFinset,SimpleGraph.mem_commonNeighbors]
    rw [sets,Set.toFinset_card]
  exact conference_exterior_distance G B bp srg.regular
    (fun x y e => (count x y).trans (srg.of_adj x y e))
    (fun x y h e => (count x y).trans (srg.of_not_adj h e)) ne

end Erdos77RowBalls

#print axioms Erdos77RowBalls.degreeImbalance_sq_signed
#print axioms Erdos77RowBalls.avoider_separated_core
#print axioms Erdos77RowBalls.avoider_exact_distance_at_equality
