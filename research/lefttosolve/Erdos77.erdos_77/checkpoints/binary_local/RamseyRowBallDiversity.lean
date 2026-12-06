import RamseyRowBallPacking
import RamseyRowBallMinority
import ErdosCellFirstMoment
import Mathlib.Data.Nat.Log

namespace Erdos77RowBalls

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Classical first-moment order makes the homogeneous clique number of a
true critical graph at most 2 log₂ N+2, with an integer logarithm. -/
theorem critical_logarithmic_clique_cap {k N : ℕ} (large : 4≤k)
    (critical : SimpleGraph.diagonalRamsey k≤N+1) : k≤2*Nat.log 2 N+3 := by
  let t := (k-2)/2
  have first := Erdos77FirstMoment.two_pow_lt_diagonalRamsey t k
    (by dsimp [t];omega) (by dsimp [t];omega)
  have below : (2:ℕ)^t≤N := by omega
  have cut : t≤Nat.log 2 N := by
    by_contra! low
    have upper := Nat.lt_pow_succ_log_self (by decide : 1<2) N
    have bridge := Nat.pow_le_pow_right (by decide : 0<2) low
    omega
  dsimp [t] at cut
  omega

/-- The usual symmetric difference of two open neighborhoods as a vertex
count. The separately defined external distance omits the two endpoints. -/
noncomputable def ordinaryDistance (G : SimpleGraph V) (v w : V) : ℕ :=
  ∑x,bit (¬(G.Adj w x ↔ G.Adj v x))

theorem ordinary_eq_external (G : SimpleGraph V) (v w : V) :
    ordinaryDistance G v w=externalDistance G v w+2*bit (G.Adj v w) := by
  classical
  let out := fun x => bit (x≠v ∧ x≠w ∧ ¬(G.Adj w x ↔ G.Adj v x))
  let fee := fun (a x : V) => if x=a then bit (G.Adj v w) else 0
  have term (x : V) : bit (¬(G.Adj w x ↔ G.Adj v x))=out x+fee v x+fee w x := by
    by_cases vw : v=w
    · subst w
      simp [out,fee,bit]
    by_cases xv : x=v
    · subst x
      by_cases edge : G.Adj v w
      · have back := edge.symm
        simp_all [out,fee,bit]
      · have back : ¬G.Adj w v := fun h => edge h.symm
        simp_all [out,fee,bit]
    by_cases xw : x=w
    · subst x
      simp_all [out,fee,bit]
    · simp [out,fee,xv,xw]
  have total : ordinaryDistance G v w=(∑x,out x)+(∑x,fee v x)+(∑x,fee w x) := by
    unfold ordinaryDistance
    have eqn : (∑x : V,bit (¬(G.Adj w x ↔ G.Adj v x)))=∑x : V,(out x+fee v x+fee w x) :=
      Finset.sum_congr rfl (fun x _ => term x)
    simpa only [Finset.sum_add_distrib] using eqn
  have fv : (∑x,fee v x)=bit (G.Adj v w) := by simp [fee]
  have fw : (∑x,fee w x)=bit (G.Adj v w) := by simp [fee]
  rw [total,fv,fw]
  change externalDistance G v w+_+_=_
  ring

theorem distance_comap_le (G : SimpleGraph V) (j : W ↪ V) (v w : W) :
    externalDistance (G.comap j) v w≤externalDistance G (j v) (j w) := by
  classical
  rw [←mismatch_count,←mismatch_count]
  have sub : (mismatches (G.comap j) v w).map j ⊆ mismatches G (j v) (j w) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
    obtain ⟨xv,xw,rel⟩ := (Finset.mem_filter.mp hx).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => xv (j.injective h),fun h => xw (j.injective h),rel⟩
  simpa only [Finset.card_map] using Finset.card_le_card sub

/-- Finite bridge to Bukh–Sudakov diversity. In a selected induced
subgraph with at most B ordinary-neighborhood exceptions per vertex,
we produce at least |W|/B genuinely separated rows of the whole graph.
The cut D+3 includes the exact two possible endpoint discrepancies. -/
theorem packing_of_diverse_subgraph (G : SimpleGraph V) (j : W ↪ V) (D B : ℕ)
    (diverse : ∀w : W,(Finset.univ.filter (fun y => ordinaryDistance (G.comap j) w y<D+3)).card≤B) :
    ∃S : Finset V,(farRows G D).IsClique S ∧ Fintype.card W≤S.card*B := by
  classical
  let H := G.comap j
  let F := farRows H D
  obtain ⟨S,hit⟩ := F.exists_isNClique_cliqueNum
  have cover : Finset.univ⊆S.biUnion (fun w => closedBall H w D) := by
    intro x _
    by_contra outside
    have far (w : W) (hw : w∈S) : F.Adj x w := by
      have absent : x∉closedBall H w D := fun e => outside (Finset.mem_biUnion.mpr ⟨w,hw,e⟩)
      have ne := (mem_closedBall H w x D).not.mp absent
      change D<externalDistance H x w
      rw [externalDistance_comm H x w]
      omega
    have extra:=hit.insert far
    have cap:=extra.isClique.card_le_cliqueNum
    rw [extra.card_eq] at cap
    omega
  have ball (w : W) : (closedBall H w D).card≤B := by
    apply (Finset.card_le_card ?_).trans (diverse w)
    intro y hy
    have close := (mem_closedBall H w y D).mp hy
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    rw [ordinary_eq_external]
    change externalDistance H w y + 2 * bit (H.Adj w y)<D+3
    have one : bit (H.Adj w y)≤1 := by by_cases edge : H.Adj w y <;> simp [bit,edge]
    omega
  have n := (Finset.card_le_card cover).trans
    (Finset.card_biUnion_le_card_mul S _ B (fun w _ => ball w))
  refine ⟨S.map j,?_,by simpa only [Finset.card_map,Finset.card_univ] using n⟩
  intro x hx y hy ne
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hy
  have sep := hit.isClique ha hb (fun h => ne (congrArg j h))
  exact (show D<externalDistance H a b from sep).trans_le (distance_comap_le G j a b)

end Erdos77RowBalls

#print axioms Erdos77RowBalls.critical_logarithmic_clique_cap
#print axioms Erdos77RowBalls.ordinary_eq_external
#print axioms Erdos77RowBalls.distance_comap_le
#print axioms Erdos77RowBalls.packing_of_diverse_subgraph
