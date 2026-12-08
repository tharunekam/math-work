import RamseyWeightedNoise
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Consequences for changes to a grid coloring. A defect graph may contain extra
edges and need not be given with a partition. The deletion estimate applies
to any set meeting every doubled monochromatic clique. -/

namespace Erdos77WeightedCells

open Finset Erdos77Rules Erdos77CellRules

theorem dense_columns_force_local_rule {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (table : Bool → Bool → Bool) (K : Color (Fin N × Fin N))
    (S : Fin N → Finset (Fin N))
    (agree : ∀ (x y : Fin N × Fin N), x.1 ∈ S x.2 → y.1 ∈ S y.2 → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (mass : N*N ≤ 2^(k/191) * ∑ w, (S w).card) :
    ∃ c, ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e ∧
      (∀ i, (e i).1 ∈ S (e i).2) := by
  classical
  let lab (x : Fin N × Fin N) := decide (x.1 ∈ S x.2)
  have fiber (w : Fin N) : univ.filter (fun v : Fin N => lab (v,w) = true) = S w := by
    ext v
    simp [lab]
  have lawful (x y : Fin N × Fin N) (hx : lab x = true) (hy : lab y = true) (ne : x ≠ y) :
      K x y = gridRule (colorOf G) (colorOf H) table x y :=
    agree x y (of_decide_eq_true hx) (of_decide_eq_true hy) ne
  obtain ⟨c,e,hit,inside⟩ := heavy_atom_forces_local_rule big size G H gr gb hr hb
    lab true table K lawful (by simpa only [fiber] using mass)
  exact ⟨c,e,hit,fun i => of_decide_eq_true (inside i)⟩

theorem small_vertex_cover_impossible {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (table : Bool → Bool → Bool) (K : Color (Fin N × Fin N))
    (D : Fin N → Finset (Fin N))
    (agree : ∀ (x y : Fin N × Fin N), x.1 ∉ D x.2 → y.1 ∉ D y.2 → x ≠ y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (cover : ∀ c (e : Fin (2*k) ↪ Fin N × Fin N), mono K c e → ∃ i, (e i).1 ∈ D (e i).2) :
    2^(k/191) * (N*N - ∑ w, (D w).card) < N*N := by
  classical
  have partition : (∑ w, ((D w)ᶜ).card) + (∑ w, (D w).card) = N*N := by
    rw [← sum_add_distrib]
    simp [card_compl_add_card]
  have rest : N*N - (∑ w, (D w).card) = ∑ w, ((D w)ᶜ).card := by omega
  rw [rest]
  by_contra! dense
  obtain ⟨c,e,hit,inside⟩ := dense_columns_force_local_rule big size G H gr gb hr hb
    table K (fun w => (D w)ᶜ)
    (fun x y hx hy ne => agree x y (mem_compl.mp hx) (mem_compl.mp hy) ne) dense
  obtain ⟨i,hi⟩ := cover c e hit
  exact (mem_compl.mp (inside i)) hi

theorem disagreement_coloring_needs_many_colors {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (table : Bool → Bool → Bool) (K : Color (Fin N × Fin N)) (D : SimpleGraph (Fin N × Fin N))
    (agree : ∀ (x y : Fin N × Fin N), x ≠ y → ¬ D.Adj x y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e)
    {m : ℕ} (C : D.Coloring (Fin m)) : 2^(k/191) < m := by
  classical
  have bound := exponentially_many_used_labels big size G H gr gb hr hb
    (fun x => C x) (fun _ => table) K
    (fun _ x y hx hy ne => agree x y ne (fun adj => C.valid adj (hx.trans hy.symm))) avoid
  exact bound.trans_le (by
    simpa only [Fintype.card_fin] using
      ((univ : Finset (Fin N × Fin N)).image (fun x => C x)).card_le_univ)

theorem disagreement_chromatic_number {N k : ℕ}
    (big : 2^40 ≤ k) (size : 2^((k-6)/2) ≤ N)
    (G H : SimpleGraph (Fin N)) (gr : G.CliqueFree k) (gb : Gᶜ.CliqueFree k)
    (hr : H.CliqueFree k) (hb : Hᶜ.CliqueFree k)
    (table : Bool → Bool → Bool) (K : Color (Fin N × Fin N)) (D : SimpleGraph (Fin N × Fin N))
    (agree : ∀ (x y : Fin N × Fin N), x ≠ y → ¬ D.Adj x y →
      K x y = gridRule (colorOf G) (colorOf H) table x y)
    (avoid : ∀ c, ¬ ∃ e : Fin (2*k) ↪ Fin N × Fin N, mono K c e) :
    ((2^(k/191) + 1 : ℕ) : ℕ∞) ≤ D.chromaticNumber := by
  apply SimpleGraph.le_chromaticNumber_iff_coloring.mpr
  intro m C
  exact disagreement_coloring_needs_many_colors big size G H gr gb hr hb table K D agree avoid C

end Erdos77WeightedCells

#print axioms Erdos77WeightedCells.dense_columns_force_local_rule
#print axioms Erdos77WeightedCells.small_vertex_cover_impossible
#print axioms Erdos77WeightedCells.disagreement_coloring_needs_many_colors
#print axioms Erdos77WeightedCells.disagreement_chromatic_number
