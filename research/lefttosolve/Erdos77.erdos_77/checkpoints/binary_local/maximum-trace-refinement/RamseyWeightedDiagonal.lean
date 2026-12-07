import RamseyTraceRatio
import RamseyWeightedTraceGraph
import RamseyWeightedTraceProjection
import RamseyWeightedTraceSlack

namespace Erdos77Traces

open Finset SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Counting every trace of width at most s with its minimum weight
projects the complete weighted distribution onto one width. -/
theorem width_of_graph_moment (S I : Finset V) (k q s : ℕ) (positive : 0<q)
    (hI : I ⊆ S) (mk : I.card≤k) (red : G.IsClique (I : Set V))
    (maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card)
    (blue : Gᶜ.CliqueFree (k+1)) :
    ((S \ I).filter (fun x => (missingTrace G I x).card ≤ s)).card * q^(2*(k-s)) ≤
      (q+1)^(2*k) := by
  classical
  let A := (S \ I).filter (fun x => (missingTrace G I x).card≤s)
  let t := min I.card s
  have pos : 0<q*q := Nat.mul_pos positive positive
  have lower : A.card*(q*q)^(I.card-t) ≤ ∑ x ∈ S \ I, (q*q)^(I.card-(missingTrace G I x).card) := by
    calc
      _ = ∑ _x ∈ A, (q*q)^(I.card-t) := by
        simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ x ∈ A, (q*q)^(I.card-(missingTrace G I x).card) := by
        apply Finset.sum_le_sum
        intro x hx
        have h := (Finset.mem_filter.mp hx).2
        have c : (missingTrace G I x).card ≤ I.card := Finset.card_le_card (Finset.filter_subset ..)
        exact Nat.pow_le_pow_right pos (by dsimp [t]; omega)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) (fun _ _ _ => Nat.zero_le _)
  have moment := graph_weighted_trace G S I k q positive hI red maximal blue
  have projected := Erdos77WeightedTraces.project_width k I.card t q A.card positive (Nat.min_le_left ..) mk
    ((Nat.mul_le_mul_left (q^k) (lower.trans (Nat.le_add_left ..))).trans moment)
  apply Nat.le_trans (Nat.mul_le_mul_left A.card (Nat.pow_le_pow_right positive ?_)) projected
  dsimp [t]
  omega

/-- Every neighborhood in a diagonal (k+1)-avoider has size at most
24(R(k,k)-1) once k is at least 2^18. -/
theorem weighted_degree [Fintype V] (k : ℕ) (big : 262144≤k) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset v).card ≤ 24*(diagonalRamsey k-1) := by
  classical
  let S := G.neighborFinset v
  let D := diagonalRamsey k-1
  let F : Finset (Finset V) := S.powerset.filter (fun J : Finset V => G.IsClique (J : Set V))
  have ne : F.Nonempty := ⟨∅,by simp [F]⟩
  obtain ⟨I,hF,hmax⟩ := Finset.exists_max_image F Finset.card ne
  have mem := Finset.mem_filter.mp hF
  have hI : I ⊆ S := Finset.mem_powerset.mp mem.1
  have cl : G.IsClique (I : Set V) := mem.2
  have maximal : ∀ J ⊆ S, G.IsClique (J : Set V) → J.card ≤ I.card :=
    fun J sub hc => hmax J (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr sub, hc⟩)
  have mk : I.card<k := by
    by_contra! large
    have core : G.IsNClique I.card I := ⟨cl,rfl⟩
    have hit := core.insert (fun x hx => by simpa only [S,SimpleGraph.mem_neighborFinset] using hI hx)
    exact (SimpleGraph.CliqueFree.mono (by omega : k+1≤I.card+1) red) _ hit
  let P := fun x => (missingTrace G I x).card≤k/24
  let L := ((S \ I).filter P).card
  let H := ((S \ I).filter (fun x => ¬ P x)).card
  have scalar := width_of_graph_moment G S I k 23 (k/24) (by decide) hI mk.le cl maximal blue
  have spent := Erdos77WeightedTraces.absorb_small_traces k L big scalar
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
  have small : (k/24+1)*(L+k) ≤ D := by dsimp [D]; omega
  have large : H*(k/24+1) ≤ I.card*D := large_trace_count G S I D (k/24)
    (fun i hi => opposite_cap G k v i I hi red blue)
  have degree := Erdos77WeightedTraces.degree_from_width k I.card L H D mk small large
  have split : L+H=(S \ I).card := (S \ I).card_filter_add_card_filter_not P
  rw [Finset.card_sdiff_of_subset hI] at split
  have inc := Finset.card_le_card hI
  change S.card ≤ 24*D
  omega

/-- Explicit diagonal specialization of the dense vertex-deletion bound
of Conlon–Fox–Sudakov via a weighted Erdős–Szemerédi clique trace. -/
theorem weighted_diagonal_successor {k : ℕ} (big : 262144≤k) :
    diagonalRamsey (k+1) ≤ 48*diagonalRamsey k := by
  classical
  by_contra! large
  obtain ⟨G,red,blue⟩ := Erdos77Bounds.exists_ramseyFree_of_lt
    (show 48*diagonalRamsey k < classicalRamsey (k+1) (k+1) from large)
  have base := Erdos77Bounds.le_diagonalRamsey k
  let v : Fin (48*diagonalRamsey k) := ⟨0,by omega⟩
  have r := weighted_degree G k big v red blue
  have b := weighted_degree Gᶜ k big v blue (by simpa using red)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at r b
  rw [SimpleGraph.degree_compl,Fintype.card_fin] at b
  omega

end Erdos77Traces

#print axioms Erdos77Traces.width_of_graph_moment
#print axioms Erdos77Traces.weighted_degree
#print axioms Erdos77Traces.weighted_diagonal_successor
