import W18Bridge
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Set.Finite.Lattice

/-!
# An exact all-orders formulation of the negation of Erdős 552(ii)

Uniform bounded deficit for the four-cycle versus star Ramsey number is
equivalent, up to an explicit fixed constant, to C₄-free graphs at every
sufficiently large order whose minimum degree is at least `Nat.sqrt N - c`.
This is a reduction. Neither side of the final equivalence is asserted.
-/

namespace W18AllOrders

open SimpleGraph Finset

noncomputable abbrev c4StarRamsey (n : ℕ) : ℕ :=
  graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n))

/-- A graph of exactly the specified order, with a fixed natural-number loss
from the square-root minimum degree. Decidable adjacency is only computational
data and does not restrict the existential graph, by classical logic. -/
def DenseAtOrder (N c : ℕ) : Prop :=
  ∃ (G : SimpleGraph (Fin N)) (hdec : DecidableRel G.Adj),
    letI : DecidableRel G.Adj := hdec
    ¬ (cycleGraph 4).IsContained G ∧ ∀ v, Nat.sqrt N - c ≤ G.degree v

/-- The graph construction is required at every sufficiently large order. -/
def UniformDenseGraphs : Prop :=
  ∃ c N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → DenseAtOrder N c

/-- The direct integer-valued Ramsey certificate from an all-orders graph family. -/
theorem uniform_graph_nat_lower (c N₀ : ℕ)
    (hfamily : ∀ N : ℕ, N₀ ≤ N → DenseAtOrder N c)
    (n : ℕ) (hn : N₀ ≤ n) :
    n + (Nat.sqrt n - c) < c4StarRamsey n := by
  classical
  let d := Nat.sqrt n - c
  let N := n + d
  have hnN : n ≤ N := by dsimp [N]; omega
  obtain ⟨G, hdec, hC4, hdeg⟩ := hfamily N (hn.trans hnN)
  let _ : DecidableRel G.Adj := hdec
  apply W18Bridge.lt_c4_star_ramsey_of_min_degree G hC4
  intro v
  have hm : Nat.sqrt n - c ≤ Nat.sqrt N - c :=
    Nat.sub_le_sub_right (Nat.sqrt_le_sqrt hnN) c
  exact hm.trans (hdeg v)

/-- The fixed graph-degree loss `c` costs at most `c+1` in the real Ramsey bound. -/
theorem uniform_graph_real_lower (c N₀ : ℕ)
    (hfamily : ∀ N : ℕ, N₀ ≤ N → DenseAtOrder N c)
    (n : ℕ) (hn : N₀ ≤ n) (hc : c ≤ Nat.sqrt n) :
    (n : ℝ) + Real.sqrt n - ((c : ℝ) + 1) < (c4StarRamsey n : ℝ) := by
  have hnat := uniform_graph_nat_lower c N₀ hfamily n hn
  have hRamsey : (n : ℝ) + (Nat.sqrt n - c : ℕ) < (c4StarRamsey n : ℝ) := by
    exact_mod_cast hnat
  have hcancel : Nat.sqrt n - c + c = Nat.sqrt n := by omega
  have hcancelR : ((Nat.sqrt n - c : ℕ) : ℝ) + c = Nat.sqrt n := by
    exact_mod_cast hcancel
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
  linarith

/-- Under a uniform graph family, one fixed deficit has only finitely many witnesses. -/
theorem finite_deficit_of_uniform_graphs (c N₀ : ℕ)
    (hfamily : ∀ N : ℕ, N₀ ≤ N → DenseAtOrder N c) :
    Set.Finite {n : ℕ | (c4StarRamsey n : ℝ) ≤
      (n : ℝ) + Real.sqrt n - ((c : ℝ) + 1)} := by
  let B := max N₀ (c ^ 2)
  refine (Finset.range B).finite_toSet.subset ?_
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  have hBn : B ≤ n := Nat.le_of_not_gt h
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hBn
  have hcn : c ≤ Nat.sqrt n := Nat.le_sqrt'.mpr ((le_max_right _ _).trans hBn)
  exact (not_le_of_gt (uniform_graph_real_lower c N₀ hfamily n hn₀ hcn)) hn

/-- One exceptional finite deficit set yields a strict lower bound for all
sufficiently large Ramsey parameters. -/
theorem exists_eventual_lower_of_finite_deficit (C : ℝ)
    (hfin : Set.Finite {n : ℕ | (c4StarRamsey n : ℝ) ≤
      (n : ℝ) + Real.sqrt n - C}) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      (n : ℝ) + Real.sqrt n - C < (c4StarRamsey n : ℝ) := by
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, ?_⟩
  intro n hn
  by_contra h
  have hm : n ≤ M := hM (le_of_not_gt h)
  omega

/-- A useful elementary estimate in the inverse change of parameters.
Its proof keeps all truncated natural subtractions explicit. -/
theorem sqrt_pred_sq_le_sub (N : ℕ) :
    (Nat.sqrt N - 1) ^ 2 ≤ N - Nat.sqrt N := by
  calc
    _ = (Nat.sqrt N - 1) * (Nat.sqrt N - 1) := by rw [pow_two]
    _ ≤ Nat.sqrt N * (Nat.sqrt N - 1) :=
      Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = Nat.sqrt N * Nat.sqrt N - Nat.sqrt N := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    _ ≤ N - Nat.sqrt N := Nat.sub_le_sub_right (Nat.sqrt_le N) _

/-- An eventual real Ramsey lower bound supplies graphs at every large order.
The graph-degree loss is `ceil(C)+2`; no algebraic structure is required. -/
theorem uniform_graphs_of_eventual_lower (C : ℝ) (M : ℕ)
    (hlower : ∀ n : ℕ, M ≤ n →
      (n : ℝ) + Real.sqrt n - C < (c4StarRamsey n : ℝ)) :
    ∀ N : ℕ, (M + 2) ^ 2 ≤ N → DenseAtOrder N (⌈C⌉₊ + 2) := by
  classical
  intro N hN
  let m := Nat.sqrt N
  let K := ⌈C⌉₊
  let n := N - m + K + 2
  have hm : M + 2 ≤ m := Nat.le_sqrt'.mpr hN
  have hmN : m ≤ N := Nat.sqrt_le_self N
  have hsub : N - m + m = N := Nat.sub_add_cancel hmN
  have hsq : m * m ≤ N := Nat.sqrt_le N
  have htwo : 2 * m ≤ m * m :=
    Nat.mul_le_mul_right m (by omega : 2 ≤ m)
  have htwoN : 2 * m ≤ N := htwo.trans hsq
  have hMn : M ≤ n := by dsimp [n]; omega
  have hpredsq : (m - 1) ^ 2 ≤ n :=
    (sqrt_pred_sq_le_sub N).trans (by dsimp [n, m]; omega)
  have hroot : m ≤ Nat.sqrt n + 1 := by
    have hp : m - 1 ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hpredsq
    omega
  have hrootR : (m : ℝ) ≤ Real.sqrt n + 1 := by
    have hp : (m : ℝ) ≤ (Nat.sqrt n : ℝ) + 1 := by exact_mod_cast hroot
    have hs := Real.nat_sqrt_le_real_sqrt (a := n)
    linarith
  have hn_eq : n + m = N + K + 2 := by dsimp [n]; omega
  have hn_eqR : (n : ℝ) + (m : ℝ) = (N : ℝ) + (K : ℝ) + 2 := by
    exact_mod_cast hn_eq
  have hK : C ≤ (K : ℝ) := Nat.le_ceil C
  have hNreal : (N : ℝ) < (n : ℝ) + Real.sqrt n - C := by linarith
  have hRreal : (N : ℝ) < (c4StarRamsey n : ℝ) :=
    hNreal.trans (hlower n hMn)
  have hR : N < c4StarRamsey n := by exact_mod_cast hRreal
  obtain ⟨G, hdec, hC4, hdeg⟩ :=
    (W18Bridge.lt_c4_star_ramsey_iff_witness n N).mp hR
  let _ : DecidableRel G.Adj := hdec
  refine ⟨G, hdec, hC4, ?_⟩
  intro v
  have hv := hdeg v
  change m - (K + 2) ≤ G.degree v
  omega

/-- Exact equivalence with the negation of the upstream infinitude statement.
This does not prove either side; it identifies the unrestricted construction
problem that would be necessary and sufficient for a disproof. -/
theorem not_erdos552ii_iff_uniform_dense_graphs :
    (¬ (∀ (C : ℝ), 0 < C →
      Set.Infinite {n : ℕ | (c4StarRamsey n : ℝ) ≤
        (n : ℝ) + Real.sqrt n - C})) ↔ UniformDenseGraphs := by
  classical
  constructor
  · intro h
    have hex : ∃ C : ℝ, 0 < C ∧
        Set.Finite {n : ℕ | (c4StarRamsey n : ℝ) ≤
          (n : ℝ) + Real.sqrt n - C} := by
      by_contra hno
      apply h
      intro C hC
      exact fun hf => hno ⟨C, hC, hf⟩
    obtain ⟨C, _hC, hfin⟩ := hex
    obtain ⟨M, hM⟩ := exists_eventual_lower_of_finite_deficit C hfin
    exact ⟨⌈C⌉₊ + 2, (M + 2) ^ 2, uniform_graphs_of_eventual_lower C M hM⟩
  · rintro ⟨c, N₀, hfamily⟩ h
    exact (h ((c : ℝ) + 1) (by positivity))
      (finite_deficit_of_uniform_graphs c N₀ hfamily)

end W18AllOrders

#print axioms W18AllOrders.uniform_graph_nat_lower
#print axioms W18AllOrders.uniform_graph_real_lower
#print axioms W18AllOrders.finite_deficit_of_uniform_graphs
#print axioms W18AllOrders.exists_eventual_lower_of_finite_deficit
#print axioms W18AllOrders.sqrt_pred_sq_le_sub
#print axioms W18AllOrders.uniform_graphs_of_eventual_lower
#print axioms W18AllOrders.not_erdos552ii_iff_uniform_dense_graphs
