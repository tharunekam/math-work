import CanonicalScaffold

/-! One proof for the complete complement cells 18 and 19: their first four
linear inequalities already force a sparse half on the support consisting of
three isolated vertices and the single edge p2--p4. -/

namespace W22Vega13

open scoped BigOperators

private def cell19I : Finset Vertex := {p 3, t 0, t 3}
private def cell19A : Finset Vertex := {p 2}
private def cell19B : Finset Vertex := {p 4}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem cell19_graph :
    Disjoint cell19I cell19A ∧ Disjoint cell19I cell19B ∧ Disjoint cell19A cell19B ∧
    (∀ x ∈ cell19I, ∀ y ∈ cell19I ∪ cell19A ∪ cell19B, ¬ Adj x y) ∧
    (∀ x ∈ cell19A, ∀ y ∈ cell19A, ¬ Adj x y) ∧
    (∀ x ∈ cell19B, ∀ y ∈ cell19B, ¬ Adj x y) := by
  have hi0 : cell19I ⊆ independentSet 0 := by decide
  have hi1 : cell19I ⊆ independentSet 1 := by decide
  have ha0 : cell19A ⊆ independentSet 0 := by decide
  have hb1 : cell19B ⊆ independentSet 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx ha
    have he : x = p 2 := Finset.mem_singleton.mp ha
    exact (by decide : p 2 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19A) (he ▸ hx)
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact independentSet_independent 0 x (hi0 hx) y (hi0 hy)
      · exact independentSet_independent 0 x (hi0 hx) y (ha0 hy)
    · exact independentSet_independent 1 x (hi1 hx) y (hb1 hy)
  · exact fun x hx y hy => independentSet_independent 0 x (ha0 hx) y (ha0 hy)
  · exact fun x hx y hy => independentSet_independent 1 x (hb1 hx) y (hb1 hy)

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-0.txt" "passed"

private theorem cell19_I_sum (w : Vertex → ℝ) :
    (∑ z ∈ cell19I, w z) = w (p 3) + w (t 0) + w (t 3) := by
  unfold cell19I
  rw [Finset.sum_insert (by decide : p 3 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-1.txt" "passed"

private theorem cell19_J_sum (w : Vertex → ℝ) :
    (∑ z ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w z) =
      w (p 3) + w (p 4) + w (t 0) + w (t 3) := by
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4, t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : p 4 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-2.txt" "passed"

private theorem cell19_bound
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 : ℝ)
    (htotal : x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 = 1)
    (hP : 1 / 2 < x0 + (x1 + (x2 + (x3 + x4))))
    (hJ : x3 + x4 + x5 + x8 < 2 / 5)
    (h01_available : x0+x1+x6+x7+x9+x10+x11+x12 ≤ 1 / 2)
    (h04_mass : x0+x4 ≤ 11 / 50) (h12_mass : x1+x2 ≤ 11 / 50)
    (h23_available : x2+x3+x5+x7+x8+x10+x11+x12 ≤ 1 / 2)
    (sym10 : x6 ≤ x5) (sym43 : x9 ≤ x8) :
    11 / 50 ≤ x3+x5+x8 := by
  have hf14 : 0 ≤ 2 - 5 * (x3 + x4 + x5 + x8) := by
    linarith only [hJ]
  have hf34 := sub_nonneg.mpr sym10
  have hf36 := sub_nonneg.mpr sym43
  have hf37 : 0 ≤ 2 * (x0 + x1 + x2 + x3 + x4) - 1 := by
    linarith only [hP]
  have hf38 : 0 ≤ 1 - 2 * (x0 + x1 + x6 + x7 + x9 +
      x10 + x11 + x12) := by linarith only [h01_available]
  have hf39 : 0 ≤ 11 - 50 * (x0 + x4) := by linarith only [h04_mass]
  have hf40 : 0 ≤ 11 - 50 * (x1 + x2) := by linarith only [h12_mass]
  have hf41 : 0 ≤ 1 - 2 * (x2 + x3 + x5 + x7 + x8 +
      x10 + x11 + x12) := by linarith only [h23_available]
  linear_combination (norm := (ring_nf; norm_num)) (1/5 : ℝ) * hf14 + hf34 + hf36 +
    (1/2 : ℝ) * hf37 + (1/2 : ℝ) * hf38 + (1/25 : ℝ) * hf39 +
    (1/25 : ℝ) * hf40 + (1/2 : ℝ) * hf41 + 2 * htotal.symm

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-3.txt" "passed"

private theorem cell19_cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-4.txt" "passed"

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem sparse_half_cells18_19 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2) :
    SparseHalf w := by
  have htotal := ha.mass
  rw [sum_weights] at htotal
  have hP : 1 / 2 < w (p 0) + (w (p 1) + (w (p 2) + (w (p 3) + w (p 4)))) := by
    have h1 : (0 : Fin 4).succ = (1 : Fin 5) := by decide
    have h2 : (0 : Fin 3).succ.succ = (2 : Fin 5) := by decide
    have h3 : (0 : Fin 2).succ.succ.succ = (3 : Fin 5) := by decide
    have h4 : (0 : Fin 1).succ.succ.succ.succ = (4 : Fin 5) := by decide
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, h1, h2, h3, h4] using ha.pentagon
  have hJ := ha.independent (independentSet 1) (independentSet_independent 1)
  change (∑ x ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w x) < 2/5 at hJ
  rw [cell19_J_sum] at hJ
  have hlarge : 11 / 50 ≤ ∑ x ∈ cell19I, w x := by
    rw [cell19_I_sum]
    exact cell19_bound (w (p 0)) (w (p 1)) (w (p 2)) (w (p 3)) (w (p 4))
      (w (t 0)) (w (t 1)) (w (t 2)) (w (t 3)) (w (t 4)) (w (t 5))
      (w (t 6)) (w (t 7)) htotal hP hJ h01_available h04_mass h12_mass
      h23_available ha.sym10 ha.sym43
  have hsmall : (∑ x ∈ cell19I, w x) ≤ 1 / 2 := by
    rw [cell19_I_sum]
    linarith only [hJ, ha.nonneg (p 4)]
  have hcover : 1 / 2 ≤ (∑ x ∈ cell19I, w x) + (∑ x ∈ cell19A, w x) +
      (∑ x ∈ cell19B, w x) := by
    rw [cell19_I_sum, cell19A, cell19B, Finset.sum_singleton, Finset.sum_singleton]
    linarith only [htotal, h01_available]
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := cell19_graph
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg cell19I cell19A cell19B
    hIA hIB hAB hI hA hB hsmall hcover
  exact cell19_cost _ hlarge hsmall

theorem sparse_half_cell18 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (_h34_mass : w (p 3) + w (p 4) ≤ 11 / 50) :
    SparseHalf w :=
  sparse_half_cells18_19 w ha h01_available h04_mass h12_mass h23_available

theorem sparse_half_cell19 (w : Vertex → ℝ) (ha : Admissible w)
    (h01_available :
      w (p 0) + w (p 1) + w (t 1) + w (t 2) + w (t 4) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (h04_mass : w (p 0) + w (p 4) ≤ 11 / 50)
    (h12_mass : w (p 1) + w (p 2) ≤ 11 / 50)
    (h23_available :
      w (p 2) + w (p 3) + w (t 0) + w (t 2) + w (t 3) + w (t 5) +
        w (t 6) + w (t 7) ≤ 1 / 2)
    (_h34_available :
      w (p 3) + w (p 4) + w (t 0) + w (t 3) + w (t 6) + w (t 7) ≤ 1 / 2) :
    SparseHalf w :=
  sparse_half_cells18_19 w ha h01_available h04_mass h12_mass h23_available

run_cmd IO.FS.writeFile "/home/agent/.codex/skills/remote-skills/math-fleet-runtime-d4a32cf318c1/vega13-h2/alternative/lean-cells/fast-stage-5.txt" "passed"

#print axioms sparse_half_cells18_19
#print axioms sparse_half_cell18
#print axioms sparse_half_cell19

end W22Vega13
