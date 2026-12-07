import RamseyLevelGridTable
import RamseyWeightedDiagonal
import RamseyOverlapRatio

namespace Erdos77LevelGrid

open Finset SimpleGraph Erdos77Traces

private theorem degree_from_budget (s k m L H D : Nat) (mk : m<k) (room : m+1≤s*(k/s+1))
    (small : (k/s+1)*(L+k) ≤ D) (large : H*(k/s+1) ≤ m*D) :
    m+L+H ≤ s*D := by
  let b := k/s+1
  have before : (m+L)*b ≤ D := by
    rw [Nat.mul_comm]
    exact Nat.le_trans (Nat.mul_le_mul_left b (by omega : m+L≤L+k)) small
  have sum := Nat.add_le_add before large
  rw [←Nat.add_mul] at sum
  have upper : D+m*D = (m+1)*D := by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [upper] at sum
  have result := Nat.le_trans sum (Nat.mul_le_mul_right D room)
  rw [show s*b*D=s*D*b by ac_rfl] at result
  exact Nat.le_of_mul_le_mul_right result (by dsimp [b]; omega)


private theorem poly_aux (n b : ℕ) (bit : b≤1) :
    2*(32+2*n+b+1)*(32+2*n+b)≤2^((32+2*n+b-2)/2) := by
  induction n with
  | zero =>
    have cases : b=0 ∨ b=1 := by omega
    rcases cases with rfl | rfl <;> decide
  | succ n ih =>
    let t := 32+2*n+b
    have big : 32≤t := by dsimp [t]; omega
    have old : 2*(t+1)*t≤2^((t-2)/2) := ih
    have step : 2*(t+2+1)*(t+2)≤(2*(t+1)*t)*2 := by
      nlinarith [Nat.mul_le_mul_left t (show 8≤t by omega)]
    rw [show 32+2*(n+1)+b=t+2 by dsimp [t]; omega,
      show (t+2-2)/2=(t-2)/2+1 by omega,Nat.pow_succ]
    exact step.trans (Nat.mul_le_mul_right _ old)

private theorem poly_budget (k : ℕ) (large : 32≤k) :
    2*(k+1)*k≤diagonalRamsey k-1 := by
  have part := poly_aux ((k-32)/2) ((k-32)%2) (by omega)
  rw [show 32+2*((k-32)/2)+(k-32)%2=k by omega] at part
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey ((k-2)/2) k (by omega) (by omega)
  omega

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_at_level [Fintype V] (s u v N k : ℕ) (cert : Certificate s u v N)
    (start : N≤k/s) (poly : 2*(k+1)*k≤diagonalRamsey k-1)
    (level : u^k≤v^k*(diagonalRamsey k-1)) (vtx : V)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (G.neighborFinset vtx).card ≤ s*(diagonalRamsey k-1) := by
  have spos := cert.width
  classical
  let S := G.neighborFinset vtx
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
  let P := fun x => (missingTrace G I x).card≤k/s
  let L := ((S \ I).filter P).card
  let H := ((S \ I).filter (fun x => ¬ P x)).card
  have scalar := width_of_graph_moment G S I k (s-1) (k/s) (by omega) hI mk.le cl maximal blue
  rw [show s-1+1=s by omega] at scalar
  have small := level_charge s u v k N L D cert.width cert.denominator start cert.growth cert.first cert.step cert.tail level poly scalar
  have large : H*(k/s+1) ≤ I.card*D := large_trace_count G S I D (k/s)
    (fun i hi => opposite_cap G k vtx i I hi red blue)
  have hs : 0<s := by omega
  have rem := Nat.mod_lt k hs
  have cut : k < s*(k/s+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    have exactCut := Nat.div_add_mod k s
    omega
  have degree := degree_from_budget s k I.card L H D mk (by omega) small large
  have split : L+H=(S \ I).card := (S \ I).card_filter_add_card_filter_not P
  rw [Finset.card_sdiff_of_subset hI] at split
  have inc := Finset.card_le_card hI
  change S.card ≤ s*D
  omega


theorem successor_at_level (s u v N k : ℕ) (cert : Certificate s u v N)
    (large : 32≤k) (start : N≤k/s) (level : u^k≤v^k*(diagonalRamsey k-1)) :
    (s-1)*diagonalRamsey (k+1)≤s*s*diagonalRamsey k := by
  apply Erdos77Overlap.ratio_from_degree k s (by omega) cert.width
  intro n G inst p red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    degree_at_level G s u v N k cert start (poly_budget k large) level p red blue

theorem level_3 {k : ℕ} (big : 795≤k) (level : 18^k≤5^k*(diagonalRamsey k-1)) :
    2*diagonalRamsey (k+1)≤9*diagonalRamsey k :=
  successor_at_level 3 18 5 265 k param_3 (by omega) (by omega) level

theorem level_4 {k : ℕ} (big : 352≤k) (level : 25^k≤8^k*(diagonalRamsey k-1)) :
    3*diagonalRamsey (k+1)≤16*diagonalRamsey k :=
  successor_at_level 4 25 8 88 k param_4 (by omega) (by omega) level

theorem level_5 {k : ℕ} (big : 490≤k) (level : 11^k≤4^k*(diagonalRamsey k-1)) :
    4*diagonalRamsey (k+1)≤25*diagonalRamsey k :=
  successor_at_level 5 11 4 98 k param_5 (by omega) (by omega) level

theorem level_6 {k : ℕ} (big : 312≤k) (level : 5^k≤2^k*(diagonalRamsey k-1)) :
    5*diagonalRamsey (k+1)≤36*diagonalRamsey k :=
  successor_at_level 6 5 2 52 k param_6 (by omega) (by omega) level

theorem level_7 {k : ℕ} (big : 140≤k) (level : 7^k≤3^k*(diagonalRamsey k-1)) :
    6*diagonalRamsey (k+1)≤49*diagonalRamsey k :=
  successor_at_level 7 7 3 20 k param_7 (by omega) (by omega) level

theorem level_8 {k : ℕ} (big : 208≤k) (level : 13^k≤6^k*(diagonalRamsey k-1)) :
    7*diagonalRamsey (k+1)≤64*diagonalRamsey k :=
  successor_at_level 8 13 6 26 k param_8 (by omega) (by omega) level

theorem level_9 {k : ℕ} (big : 189≤k) (level : 41^k≤20^k*(diagonalRamsey k-1)) :
    8*diagonalRamsey (k+1)≤81*diagonalRamsey k :=
  successor_at_level 9 41 20 21 k param_9 (by omega) (by omega) level

theorem level_10 {k : ℕ} (big : 70≤k) (level : 2^k≤1^k*(diagonalRamsey k-1)) :
    9*diagonalRamsey (k+1)≤100*diagonalRamsey k :=
  successor_at_level 10 2 1 7 k param_10 (by omega) (by omega) level

theorem level_12 {k : ℕ} (big : 276≤k) (level : 9^k≤5^k*(diagonalRamsey k-1)) :
    11*diagonalRamsey (k+1)≤144*diagonalRamsey k :=
  successor_at_level 12 9 5 23 k param_12 (by omega) (by omega) level

theorem level_16 {k : ℕ} (big : 192≤k) (level : 13^k≤8^k*(diagonalRamsey k-1)) :
    15*diagonalRamsey (k+1)≤256*diagonalRamsey k :=
  successor_at_level 16 13 8 12 k param_16 (by omega) (by omega) level

theorem level_20 {k : ℕ} (big : 460≤k) (level : 3^k≤2^k*(diagonalRamsey k-1)) :
    19*diagonalRamsey (k+1)≤400*diagonalRamsey k :=
  successor_at_level 20 3 2 23 k param_20 (by omega) (by omega) level

theorem level_24 {k : ℕ} (big : 336≤k) (level : 10^k≤7^k*(diagonalRamsey k-1)) :
    23*diagonalRamsey (k+1)≤576*diagonalRamsey k :=
  successor_at_level 24 10 7 14 k param_24 (by omega) (by omega) level

end Erdos77LevelGrid

#print axioms Erdos77LevelGrid.degree_at_level
#print axioms Erdos77LevelGrid.successor_at_level
#print axioms Erdos77LevelGrid.level_3
#print axioms Erdos77LevelGrid.level_4
#print axioms Erdos77LevelGrid.level_5
#print axioms Erdos77LevelGrid.level_6
#print axioms Erdos77LevelGrid.level_7
#print axioms Erdos77LevelGrid.level_8
#print axioms Erdos77LevelGrid.level_9
#print axioms Erdos77LevelGrid.level_10
#print axioms Erdos77LevelGrid.level_12
#print axioms Erdos77LevelGrid.level_16
#print axioms Erdos77LevelGrid.level_20
#print axioms Erdos77LevelGrid.level_24
