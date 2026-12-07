import RamseyBlockShortfall
import RamseyRatioSlackCore

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every red-blue two-step walk is counted at its middle vertex. -/
theorem mixed_rows_plus_degree_products (D : ℕ) (cap : ∀ u v,mixedCount G u v≤D) :
    (∑ u,rowShortfall G D u)+(∑ x,G.degree x*Gᶜ.degree x)=Fintype.card V*(Fintype.card V-1)*D := by
  classical
  have outward (u : V) : G.neighborFinset u=Finset.univ.filter (G.Adj u) := by
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]
  have inward (x : V) : Finset.univ.filter (fun u : V => G.Adj u x)=G.neighborFinset x := by
    ext u
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset]
    exact ⟨fun e => e.symm,fun e => e.symm⟩
  have walks : (∑ u,∑ x∈G.neighborFinset u,Gᶜ.degree x)=∑ x,G.degree x*Gᶜ.degree x := by
    calc
      _ = ∑ u,∑ x,if G.Adj u x then Gᶜ.degree x else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        rw [outward,Finset.sum_filter]
      _ = ∑ x,∑ u,if G.Adj u x then Gᶜ.degree x else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        rw [←Finset.sum_filter,inward,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,SimpleGraph.card_neighborFinset_eq_degree]
  rw [←walks,←Finset.sum_add_distrib]
  calc
    _ = ∑ _u : V, (Fintype.card V-1)*D := Finset.sum_congr rfl (fun u _ => row_incidence_balance G D cap u)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,Nat.mul_assoc]

/-- The difference from the cap-derived global Ramsey ratio is the sum
of two nonnegative physical quantities. -/
theorem exact_graph_ratio_budget (D q : ℕ) (one : 1≤q) (cap : ∀ u v,mixedCount G u v≤D)
    (red : ∀ u,G.degree u≤q*D) (blue : ∀ u,Gᶜ.degree u≤q*D) :
    (∑ u,rowShortfall G D u)+(∑ u,(q*D-G.degree u)*(q*D-Gᶜ.degree u))+
      Fintype.card V*D*((q-1)*(Fintype.card V-1))=Fintype.card V*D*(q*q*D) := by
  classical
  let n := Fintype.card V
  let m := n-1
  have colors (u : V) : G.degree u+Gᶜ.degree u=m := by
    dsimp [m,n]
    have h := G.degree_lt_card_verts u
    rw [SimpleGraph.degree_compl]
    omega
  have point (u : V) := Erdos77RatioSlack.capped_product (q*D) (G.degree u) (Gᶜ.degree u) (red u) (blue u)
  have identities : (∑ _u : V,(q*D)*m)+(∑ u,(q*D-G.degree u)*(q*D-Gᶜ.degree u))=
      (∑ _u : V,(q*D)*(q*D))+(∑ u,G.degree u*Gᶜ.degree u) := by
    simp only [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun u _ => by simpa only [colors] using point u)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] at identities
  apply Erdos77RatioSlack.exact_budget n m D q _ (∑ u,G.degree u*Gᶜ.degree u) _ one
    (mixed_rows_plus_degree_products G D cap)
  simpa only [Nat.mul_assoc] using identities

/-- If fewer than one J-th of the rows have shortfall at most K, the
ratio inequality has an explicitly certified strict additive gap. -/
theorem graph_ratio_tail (D q J K : ℕ) (one : 1≤q) (copies : 1≤J) (cap : ∀ u v,mixedCount G u v≤D)
    (red : ∀ u,G.degree u≤q*D) (blue : ∀ u,Gᶜ.degree u≤q*D)
    (many : J*(Finset.univ.filter (fun u => rowShortfall G D u≤K)).card<Fintype.card V) :
    (J-1)*(K+1)+J*D*((q-1)*(Fintype.card V-1))<J*D*(q*q*D) := by
  classical
  let S := Finset.univ.filter (fun u => K<rowShortfall G D u)
  let low := (Finset.univ.filter (fun u => rowShortfall G D u≤K)).card
  have split : low+S.card=Fintype.card V := by
    simpa only [low,S,Finset.card_univ,not_le] using
      Finset.card_filter_add_card_filter_not (Finset.univ : Finset V) (fun u => rowShortfall G D u≤K)
  have each : (∑ _u∈S,K+1)≤∑ u∈S,rowShortfall G D u :=
    Finset.sum_le_sum (fun u hu => Nat.succ_le_of_lt (Finset.mem_filter.mp hu).2)
  have rest : (∑ u∈S,rowShortfall G D u)≤∑ u,rowShortfall G D u :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => Nat.zero_le _)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at each
  have lower : (Fintype.card V-low)*(K+1)≤∑ u,rowShortfall G D u := by
    rw [show Fintype.card V-low=S.card by omega]
    exact each.trans rest
  exact Erdos77RatioSlack.tail_forces_slack _ _ D q _ _ low K J many copies lower
    (exact_graph_ratio_budget G D q one cap red blue)

end Erdos77Overlap

#print axioms Erdos77Overlap.mixed_rows_plus_degree_products
#print axioms Erdos77Overlap.exact_graph_ratio_budget
#print axioms Erdos77Overlap.graph_ratio_tail
