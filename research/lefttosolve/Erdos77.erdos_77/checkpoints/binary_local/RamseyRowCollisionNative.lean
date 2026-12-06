import RamseyRowCollisionCount
import RamseyRowCollisionRate
import RamseyRowBallShatter
import RamseyRowBallConferenceNative

namespace Erdos77RowBalls

open Erdos77Moments
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def agreement (G : SimpleGraph V) (u v : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => G.Adj v x ↔ G.Adj u x)

private theorem count_equal_traces (G : SimpleGraph V) (u v : V) (q : ℕ) :
    (Finset.univ.filter (fun t : Fin q → V => traceAt G t v=traceAt G t u)).card=
      (agreement G u v).card^q := by
  classical
  have same (t : Fin q → V) : traceAt G t v=traceAt G t u ↔ ∀i,t i∈agreement G u v := by
    constructor
    · intro eqn i
      have hit : i∈traceAt G t v ↔ i∈traceAt G t u := by rw [eqn]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only [mem_traceAt] using hit⟩
    · intro h
      ext i
      simpa only [mem_traceAt] using (Finset.mem_filter.mp (h i)).2
  have sets : Finset.univ.filter (fun t : Fin q → V => traceAt G t v=traceAt G t u)=
      Finset.univ.filter (fun t : Fin q → V => ∀i,t i∈agreement G u v) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,same]
  rw [sets,card_tuples_mem]

/-- Exact census of ordered equal-row pairs over all ordered coordinate
samples. Equal coordinates in a sample are allowed. -/
theorem total_projected_collisions (G : SimpleGraph V) (S : Finset V) (q : ℕ) :
    (∑t : Fin q → V,projectedCollisions S (traceAt G t))=
      ∑u∈S,∑v∈S,(agreement G u v).card^q := by
  classical
  unfold projectedCollisions
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [sum_card_filter_swap Finset.univ S (fun t v => traceAt G t v=traceAt G t u)]
  apply Finset.sum_congr rfl
  intro v _
  exact count_equal_traces G u v q

/-- Actual graph code bound: if the q-coordinate collision budget cannot
fit even one absent pattern per sample, some q actual distinct vertices
are shattered by the selected ordinary graph rows. -/
theorem collision_vc_lower (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (q D : ℕ) (sn : S.Nonempty)
    (sep : ∀u∈S,∀v∈S,u≠v → D≤externalDistance G u v)
    (room : (2^q-1)*((Fintype.card V)^q+(S.card-1)*(Fintype.card V-D)^q)<
      S.card*(Fintype.card V)^q) :
    q≤(S.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  classical
  let N:=Fintype.card V
  have agree (u v : V) : (agreement G u v).card+ordinaryDistance G u v=N := by
    unfold agreement ordinaryDistance
    rw [sum_bit_card,Finset.card_filter_add_card_filter_not,Finset.card_univ]
  have row (u : V) (hu : u∈S) :
      (∑v∈S,(agreement G u v).card^q)≤N^q+(S.card-1)*(N-D)^q := by
    have self : agreement G u u=Finset.univ := by simp [agreement]
    have off (v : V) (hv : v∈S.erase u) : (agreement G u v).card^q≤(N-D)^q := by
      obtain ⟨ne,hit⟩:=Finset.mem_erase.mp hv
      have far:=sep u hu v hit ne.symm
      have h:=agree u v
      rw [ordinary_eq_external] at h
      exact Nat.pow_le_pow_left (by omega) q
    have k:=Finset.sum_le_sum off
    simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_erase_of_mem hu] at k
    rw [←Finset.sum_erase_add S (fun v => (agreement G u v).card^q) hu,self,Finset.card_univ]
    exact (Nat.add_le_add_right k (N^q)).trans_eq (Nat.add_comm _ _)
  have total : (∑t : Fin q → V,projectedCollisions S (traceAt G t))≤
      S.card*(N^q+(S.card-1)*(N-D)^q) := by
    rw [total_projected_collisions]
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] using Finset.sum_le_sum row
  have fullroom : (Fintype.card (Finset (Fin q))-1)*(∑t : Fin q → V,projectedCollisions S (traceAt G t))<
      (Finset.univ : Finset (Fin q → V)).card*S.card^2 := by
    simp only [Fintype.card_finset,Fintype.card_fin,Finset.card_univ,Fintype.card_fun]
    have scaled:=Nat.mul_le_mul_left (2^q-1) total
    have strict:=Nat.mul_lt_mul_of_pos_left room (Finset.card_pos.mpr sn)
    change (2^q-1)*(∑t : Fin q → V,projectedCollisions S (traceAt G t))<N^q*S.card^2
    change S.card*((2^q-1)*(N^q+(S.card-1)*(N-D)^q))<S.card*(S.card*N^q) at strict
    nlinarith only [scaled,strict]
  obtain ⟨t,_,all⟩:=exists_full_projection S (Finset.univ : Finset (Fin q → V)) (traceAt G) fullroom
  have sh : (S.image (traceAt G t)).Shatters (Finset.univ : Finset (Fin q)) := by
    intro P _
    exact ⟨P,by rw [all];exact Finset.mem_univ _,Finset.univ_inter _⟩
  have bound:=sh.card_le_vcDim.trans (trace_vcDim_le G S t)
  simpa only [Finset.card_univ,Fintype.card_fin] using bound

/-- Half-logarithmic VC bound at actual conference equality. This applies
to the canonical smaller Ramsey number B and to every pair of graph colors. -/
theorem conference_vc_half_log (G : SimpleGraph V) [DecidableRel G.Adj]
    {k B q : ℕ} (hk : 2≤k) (bp : 0<B) (cap : B=SimpleGraph.classicalRamsey (k-2) k)
    (red : G.CliqueFree k) (blue : Gᶜ.CliqueFree k) (order : Fintype.card V=4*B+1)
    (size : 2*((2:ℕ)^q)^2≤Fintype.card V) :
    q≤(Finset.univ.image (fun v => (G.neighborFinset v : Finset _))).vcDim := by
  have pos : 0<(Finset.univ : Finset V).card := by rw [Finset.card_univ,order];omega
  apply collision_vc_lower G Finset.univ q (2*B) (Finset.card_pos.mp pos)
  · intro u _ v _ ne
    exact (avoider_exact_distance_at_equality G hk bp cap red blue order ne).ge
  · have step:=conference_collision_room bp (order ▸ size)
    rw [Finset.card_univ,order,show 4*B+1-2*B=2*B+1 by omega,show 4*B+1-1=4*B by omega]
    exact step.trans_eq ((pow_succ (4*B+1) q).trans (Nat.mul_comm _ _))

end Erdos77RowBalls

#print axioms Erdos77RowBalls.total_projected_collisions
#print axioms Erdos77RowBalls.collision_vc_lower
#print axioms Erdos77RowBalls.conference_vc_half_log
