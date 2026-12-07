import RamseyGraphSelection
import RamseyGreedyGraph
import RamseyMixedMajority
import RamseySaturatedDegree
import RamseySaturatedScale
import Mathlib.Data.Nat.Sqrt

namespace Erdos77Overlap

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Beyond the factor-eight threshold, every clique avoider at the
classical exponential scale has an oriented mixed row with shortfall
strictly greater than its order minus D. -/
theorem dense_orientation_shortfall (k D : ℕ) (hk : 724≤k)
    (lower : 2^((k-2)/2)≤Fintype.card V) (high : 8*D<Fintype.card V-1)
    (cap : ∀ u v,mixedCount G u v≤D) (red : G.CliqueFree (k+1))
    (major : ∀ u,Gᶜ.degree u≤G.degree u) :
    ∃ u,Fintype.card V<D+rowShortfall G D u := by
  classical
  let n := Fintype.card V
  have big : 512≤n := by
    calc
      512 = 2^9 := by decide
      _ ≤ 2^((k-2)/2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := lower
  have nonempty : Nonempty V := Fintype.card_pos_iff.mp (show 0<n by omega)
  obtain ⟨u0⟩ := nonempty
  obtain ⟨v,_,hmin⟩ := Finset.exists_min_image Finset.univ G.degree ⟨u0,Finset.mem_univ u0⟩
  let d := G.degree v
  let b := Gᶜ.degree v
  have colors : d+b=n-1 := by
    change G.degree v+Gᶜ.degree v=Fintype.card V-1
    have h := G.degree_lt_card_verts v
    rw [SimpleGraph.degree_compl]
    omega
  have anchor : d*b≤(n-1)*D := degree_product_of_mixed_cap G D cap v
  have biased := Erdos77Saturated.dense_color (n-1) d b D (by omega) colors (major v) anchor high
  rw [show n-1+1=n by omega] at biased
  by_contra! all
  let K := n-D
  let z := n.sqrt
  let L := z+2
  have dd : D≤n := by change 8*D<n-1 at high; omega
  have dk : D+K=n := by dsimp [K]; omega
  have rows (u : V) : rowShortfall G D u≤K := by
    have hu : D+rowShortfall G D u≤n := all u
    dsimp [K]
    omega
  have below : z*z≤n := by
    have h : z*z<n+1 := Nat.sqrt_mul_sqrt_lt_succ n
    omega
  have upper : n+1≤(z+1)*(z+1) := Nat.succ_le_succ_sqrt n
  have radius : D+K≤L*(L-1) := by
    rw [dk]
    change n≤(z+2)*((z+2)-1)
    rw [show z+2-1=z+1 by omega]
    exact (Nat.le_trans (by omega : n≤(z+1)*(z+1))
      (Nat.mul_le_mul_right _ (by omega : z+1≤z+2)))
  have error : L*L≤4*n := Erdos77Saturated.rounding_square n z (by omega) below
  have total := Erdos77Greedy.clique_free_rate G 17 20 L k (by decide) red
    (graph_subset_retention G d b D K L colors (major v) (fun u => hmin u (Finset.mem_univ _))
      anchor biased cap rows (by dsimp [L]; omega) radius)
  exact (Nat.not_le_of_gt (Erdos77Saturated.enough_for_clique k n L hk (by omega) lower error)) total

/-- The orientation-independent consequence: in the original coloring
either a row or, equivalently after color reversal, a column is deficient. -/
theorem high_ratio_shortfall (k D : ℕ) (hk : 724≤k)
    (lower : 2^((k-2)/2)≤Fintype.card V) (high : 8*D<Fintype.card V-1)
    (cap : ∀ u v,mixedCount G u v≤D)
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    (∃ u,Fintype.card V<D+rowShortfall G D u) ∨
      (∃ u,Fintype.card V<D+rowShortfall Gᶜ D u) := by
  classical
  rcases uniform_majority G D cap (by omega) with r | b
  · exact Or.inl (dense_orientation_shortfall G k D hk lower high cap red (fun u => (r u).le))
  · right
    apply dense_orientation_shortfall Gᶜ k D hk lower high _ blue
    · intro u v
      simpa only [mixed_count_compl] using cap v u
    · intro u
      simpa only [SimpleGraph.compl_compl] using (b u).le

end Erdos77Overlap

#print axioms Erdos77Overlap.dense_orientation_shortfall
#print axioms Erdos77Overlap.high_ratio_shortfall
