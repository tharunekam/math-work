import RamseyLevelCore
import RamseyWeightedDiagonal
import RamseyOverlapRatio

namespace Erdos77Level

open Finset SimpleGraph Erdos77Traces

private theorem degree_from_thirds (k m L H D : Nat) (mk : m<k)
    (small : (k/3+1)*(L+k) ≤ D) (large : H*(k/3+1) ≤ m*D) :
    m+L+H ≤ 3*D := by
  let b := k/3+1
  have room : m+1 ≤ 3*b := by dsimp [b]; omega
  have before : (m+L)*b ≤ D := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left b (by omega : m+L≤L+k)) small
  have sum := Nat.add_le_add before large
  rw [←Nat.add_mul] at sum
  have upper : D+m*D = (m+1)*D := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [upper] at sum
  have result := Nat.le_trans sum (Nat.mul_le_mul_right D room)
  rw [show 3*b*D=3*D*b by ac_rfl] at result
  exact Nat.le_of_mul_le_mul_right result (by dsimp [b]; omega)


variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem high_degree [Fintype V] (k : ℕ) (big : 900≤k)
    (level : 18^k≤5^k*(diagonalRamsey k-1)) (v : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset v).card ≤ 3*(diagonalRamsey k-1) := by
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
  let P := fun x => (missingTrace G I x).card≤k/3
  let L := ((S \ I).filter P).card
  let H := ((S \ I).filter (fun x => ¬ P x)).card
  have scalar := width_of_graph_moment G S I k 2 (k/3) (by decide) hI mk.le cl maximal blue
  have small := high_level_charge k L D big level scalar
  have large : H*(k/3+1) ≤ I.card*D := large_trace_count G S I D (k/3)
    (fun i hi => opposite_cap G k v i I hi red blue)
  have degree := degree_from_thirds k I.card L H D mk small large
  have split : L+H=(S \ I).card := (S \ I).card_filter_add_card_filter_not P
  rw [Finset.card_sdiff_of_subset hI] at split
  have inc := Finset.card_le_card hI
  change S.card ≤ 3*D
  omega


/-- An unusually large consecutive jump cannot start at a normalized
diagonal Ramsey threshold already at or above 18/5. -/
theorem consecutive_at_high_level {k : ℕ} (big : 900≤k)
    (level : 18^k≤5^k*(diagonalRamsey k-1)) :
    2*diagonalRamsey (k+1)≤9*diagonalRamsey k := by
  apply Erdos77Overlap.ratio_from_degree k 3 (by omega) (by decide)
  intro n G _ v red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using high_degree G k big level v red blue

theorem large_jump_excludes_high_level {k : ℕ} (big : 900≤k)
    (jump : 9*diagonalRamsey k<2*diagonalRamsey (k+1)) :
    5^k*(diagonalRamsey k-1)<18^k := by
  by_contra! high
  exact (Nat.not_lt_of_ge (consecutive_at_high_level big high)) jump

end Erdos77Level

#print axioms Erdos77Level.high_degree
#print axioms Erdos77Level.consecutive_at_high_level
#print axioms Erdos77Level.large_jump_excludes_high_level
