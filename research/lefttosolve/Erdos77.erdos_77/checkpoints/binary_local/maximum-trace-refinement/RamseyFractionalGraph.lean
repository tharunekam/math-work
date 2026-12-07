import RamseyFractionalCore
import RamseyWeightedDiagonal
import RamseyOverlapRatio

namespace Erdos77Fractional

open Finset SimpleGraph Erdos77Traces

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rational_degree_of_charge [Fintype V] (k a b t h : ℕ) (positive : 0<h)
    (capacity : a*k≤b*(t+1))
    (charge : ∀ L : ℕ, L*h^(2*(k-t))≤(h+1)^(2*k) → (t+1)*(L+k)≤diagonalRamsey k-1)
    (vtx : V) (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree (k+1)) :
    a*(G.neighborFinset vtx).card≤b*(diagonalRamsey k-1) := by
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
  let P := fun x => (missingTrace G I x).card≤t
  let L := ((S \ I).filter P).card
  let H := ((S \ I).filter (fun x => ¬ P x)).card
  have scalar := width_of_graph_moment G S I k h t positive hI mk.le cl maximal blue
  have small := charge L scalar
  have large : H*(t+1) ≤ I.card*D := large_trace_count G S I D (t)
    (fun i hi => opposite_cap G k vtx i I hi red blue)
  have size := Nat.le_trans (Nat.mul_le_mul_left a (show I.card+1≤k by omega)) capacity
  have degree := rational_degree I.card L H k t D a b mk size small large
  have split : L+H=(S \ I).card := (S \ I).card_filter_add_card_filter_not P
  rw [Finset.card_sdiff_of_subset hI] at split
  have inc := Finset.card_le_card hI
  have total : I.card+L+H=S.card := by omega
  rw [total] at degree
  exact degree


theorem successor_from_fractional_degree (k a b : ℕ) (hk : 2≤k) (ab : a≤b)
    (caps : ∀ (n : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (v : Fin n),
      H.CliqueFree (k+1) → Hᶜ.CliqueFree (k+1) → a*H.degree v≤b*(diagonalRamsey k-1)) :
    a*(b-a)*diagonalRamsey (k+1)≤b*b*diagonalRamsey k := by
  classical
  have base := Erdos77Bounds.le_diagonalRamsey k
  have top := Erdos77Bounds.le_diagonalRamsey (k+1)
  obtain ⟨H,red,blue⟩ := Erdos77Bounds.exists_critical_graph (show 0<k+1 by omega)
  let v0 : Fin (diagonalRamsey (k+1)-1) := ⟨0,by omega⟩
  obtain ⟨v,_,maximal⟩ := Finset.exists_max_image Finset.univ H.degree ⟨v0,Finset.mem_univ _⟩
  have prod := Erdos77Overlap.max_degree_mixed_product H k v
    (fun x => maximal x (Finset.mem_univ _)) red blue
  have rg := H.degree_lt_card_verts v
  have add : H.degree v+Hᶜ.degree v=Fintype.card (Fin (diagonalRamsey (k+1)-1))-1 := by
    rw [SimpleGraph.degree_compl]; omega
  have redCap := caps _ H v red blue
  have blueCap := caps _ Hᶜ v blue (by simpa using red)
  have order := rectangle_ratio _ _ b a _ _ (by omega) ab add redCap blueCap prod
  rw [Fintype.card_fin] at order
  exact critical_fraction _ _ b a (by omega) (by omega) ab (by simpa only [Nat.sub_sub] using order)

theorem successor_from_weighted_trace (k a b t h : ℕ) (hk : 2≤k) (ab : a≤b)
    (pos : 0<h) (cap : a*k≤b*(t+1))
    (charge : ∀ L : ℕ, L*h^(2*(k-t))≤(h+1)^(2*k) → (t+1)*(L+k)≤diagonalRamsey k-1) :
    a*(b-a)*diagonalRamsey (k+1)≤b*b*diagonalRamsey k := by
  apply successor_from_fractional_degree k a b hk ab
  intro n H inst x red blue
  simpa only [SimpleGraph.card_neighborFinset_eq_degree] using
    rational_degree_of_charge H k a b t h pos cap charge x red blue

/-- The actual diagonal Ramsey order is too small to exclude the scalar
counterexample. Half-width concentration needs more than this moment. -/
theorem canonical_half_width_obstruction (k t h : ℕ) (positive : 0<h) (half : k≤2*t) :
    ∃ L, L*h^(2*(k-t))≤(h+1)^(2*k) ∧ diagonalRamsey k-1<L := by
  have cap := Erdos77Bounds.classicalRamsey_le_pow k k
  change diagonalRamsey k≤2^(k+k) at cap
  have binary : 2^(k+k)=4^k := by rw [show k+k=2*k by omega,Nat.pow_mul]
  rw [binary] at cap
  have pos : 0<4^k := Nat.pow_pos (by decide)
  exact scalar_trace_counterexample k t h _ positive half (by omega)

end Erdos77Fractional

#print axioms Erdos77Fractional.rational_degree_of_charge
#print axioms Erdos77Fractional.successor_from_fractional_degree
#print axioms Erdos77Fractional.successor_from_weighted_trace

#print axioms Erdos77Fractional.canonical_half_width_obstruction
