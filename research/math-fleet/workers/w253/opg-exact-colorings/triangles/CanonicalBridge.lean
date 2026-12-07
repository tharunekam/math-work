import OMAReductions.R_opg_exact_colorings_of_graphs_R2_H1_R1
import TriangleTransfer

namespace Erickson.TriangleDirections
open Finset
open OMA.R_opg_exact_colorings_of_graphs_R2
open OMA.R_opg_exact_colorings_of_graphs_R2_H1_R1

/-- Transfer the finite triangle construction to an exact coloring of the countable complete graph. -/
theorem avoid_by_triangles {p L e d c m : ℕ} (hp : 0 < p) (odd : L%2=1) (hd : d ≤ L)
    (hc : c=p*(3*L+e)+d+1) (few_left : 3*L+e+d+1 < m)
    (few_right : p*(L+e)+d+1 < m)
    (reject : ∀ i : ℕ, 2 ≤ i → i ≤ p → ¬i ∣ m-1-d) :
    ¬ OMA.S_opg_exact_colorings_of_graphs.P c m := by
  classical
  apply avoid_iff_finite.mpr
  refine transfer (V:=Fin p ⊕ Side L e) (C:=Shade p L e d) ?_ ?_ (edge hd) (edge_sym odd hd) ?_
  · simp only [Fintype.card_sum,Fintype.card_fin,side_card]
    have ha := Nat.le_mul_of_pos_right p (show 0 < 3*L+e by omega)
    have hb := Nat.le_mul_of_pos_left (3*L+e) hp
    omega
  · have layers : L + (L + L) + e = 3 * L + e := by omega
    have count : p * (L + (L + L) + e) = p * (3 * L + e) :=
      congrArg (fun n : ℕ => p * n) layers
    simp only [Shade,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,side_card]
    omega
  · change pal hd univ=univ ∧ ∀ U : Finset (Vertex p L e), none∈U → (pal hd U).card≠m
    obtain ⟨all,avoid⟩ := triangle_pattern odd hd few_left few_right reject
    exact ⟨all,fun U _ => avoid U⟩

#print axioms avoid_by_triangles
end Erickson.TriangleDirections
