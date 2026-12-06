import RamseyDefectTuran
import RamseyWeightedNoise

namespace Erdos77WeightedCells

open Finset Erdos77Rules Erdos77CellRules

/-- Counting a grid subset by columns is exact, including empty columns. -/
theorem card_eq_sum_column_sizes {N : ℕ} (S : Finset (Fin N × Fin N)) :
    S.card = ∑ w : Fin N, (univ.filter (fun v : Fin N => (v,w) ∈ S)).card := by
  classical
  calc
    S.card = ∑ w : Fin N, (S.filter (fun x => x.2 = w)).card := by
      apply card_eq_sum_card_fiberwise (f := Prod.snd)
      intro a ha
      exact mem_univ _
    _ = _ := by
      apply sum_congr rfl
      intro w _
      apply card_bij (fun x _ => x.1)
      · rintro ⟨v,u⟩ hx
        obtain ⟨hs, eq⟩ := mem_filter.mp hx
        change u = w at eq
        subst u
        exact mem_filter.mpr ⟨mem_univ _, hs⟩
      · rintro ⟨v,u⟩ hv ⟨z,t⟩ hz eq
        apply Prod.ext eq
        exact (mem_filter.mp hv).2.trans (mem_filter.mp hz).2.symm
      · intro v hv
        exact ⟨(v,w), mem_filter.mpr ⟨(mem_filter.mp hv).2, rfl⟩, rfl⟩

/-- The amount of edge editing is exponentially large in average degree.
The graph D can be any undirected set containing all actual changes. -/
theorem disagreement_edges_lower_bound {N k : ℕ}
    (big : 2^26 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (table : Bool → Bool → Bool) (K : Color (Fin N × Fin N))
    (D : SimpleGraph (Fin N × Fin N)) [DecidableRel D.Adj]
    (agree : ∀ (x y : Fin N × Fin N), x ≠ y → ¬ D.Adj x y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e) :
    2^(k/191) * (N*N) < 2*D.edgeFinset.card + N*N := by
  classical
  have hp : 0 < N := (Nat.pow_pos (show 0 < 2 by decide)).trans_le size
  let _ : NeZero N := ⟨hp.ne'⟩
  obtain ⟨S, hS⟩ := D.exists_isNIndepSet_indepNum
  let lab (x : Fin N × Fin N) := decide (x ∈ S)
  have sparse : 2^(k/191)*S.card < N*N := by
    by_contra! dense
    have hm : N*N ≤ 2^(k/191) * ∑ w : Fin N,
        (univ.filter (fun v : Fin N => lab (v,w) = true)).card := by
      simpa only [lab, decide_eq_true_eq, ← card_eq_sum_column_sizes S] using dense
    obtain ⟨color, e, monoE, _⟩ := heavy_atom_forces_local_rule_from_26 big size G H gr gb hr hb
      lab true table K (fun x y hx hy ne => agree x y ne
        (hS.isIndepSet (of_decide_eq_true hx) (of_decide_eq_true hy) ne)) hm
    exact avoid color ⟨e, monoE⟩
  rw [hS.card_eq] at sparse
  have turan : (N*N)^2 ≤ D.indepNum * (2*D.edgeFinset.card + N*N) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using independence_edge_bound D
  by_contra! small
  have masspos : 0 < N*N := Nat.mul_pos hp hp
  have lt := Nat.mul_lt_mul_of_pos_right sparse masspos
  have bound := turan.trans (Nat.mul_le_mul_left D.indepNum small)
  have reorder : D.indepNum * (2^(k/191) * (N*N)) = (2^(k/191)*D.indepNum)*(N*N) := by ring
  rw [reorder, pow_two] at bound
  exact lt.not_ge bound

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.card_eq_sum_column_sizes
#print axioms Erdos77WeightedCells.disagreement_edges_lower_bound
