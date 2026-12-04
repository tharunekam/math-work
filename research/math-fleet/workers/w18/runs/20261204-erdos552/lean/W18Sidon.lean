import W18Bridge
import FormalConjecturesForMathlib.Combinatorics.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Sidon sum graphs and a conditional obstruction to Erdős 552(ii)

The sum graph of a strong Sidon set in a finite abelian group is C₄-free
and loses at most one neighbor to the removal of loops. The final theorem
is explicitly conditional on a uniform family of large Sidon sets.
That uniform construction is not established in this file.

`IsSidon` is the existing Formal Conjectures definition. It permits repeated
summands and is stronger than the convention sometimes called weak Sidon.
-/

namespace W18Sidon

open SimpleGraph Finset

variable {Γ : Type*} [AddCommGroup Γ]

/-- The loop-free sum graph associated with the set of permitted edge sums. -/
def sumGraph (A : Finset Γ) : SimpleGraph Γ where
  Adj x y := x ≠ y ∧ x + y ∈ A
  symm.symm x y h := ⟨h.1.symm, by simpa only [add_comm] using h.2⟩
  loopless.irrefl x h := h.1 rfl

@[simp]
theorem sumGraph_adj (A : Finset Γ) (x y : Γ) :
    (sumGraph A).Adj x y ↔ x ≠ y ∧ x + y ∈ A := Iff.rfl

instance sumGraph_decidableAdj [DecidableEq Γ] (A : Finset Γ) :
    DecidableRel (sumGraph A).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ x + y ∈ A))

/-- The two possible Sidon matchings identify either the common neighbors or
the original pair of vertices. The latter is excluded by distinctness. -/
theorem sumGraph_common_neighbor_unique (A : Finset Γ) (hA : IsSidon (A : Set Γ))
    {a b x y : Γ} (hab : a ≠ b)
    (hax : (sumGraph A).Adj a x) (hbx : (sumGraph A).Adj b x)
    (hay : (sumGraph A).Adj a y) (hby : (sumGraph A).Adj b y) : x = y := by
  have hsum : (a + x) + (b + y) = (a + y) + (b + x) := by
    simp only [add_assoc, add_left_comm, add_comm]
  rcases hA (a + x) hax.2 (a + y) hay.2
      (b + y) hby.2 (b + x) hbx.2 hsum with h | h
  · exact add_left_cancel h.1
  · exact False.elim (hab (add_right_cancel h.1))

/-- A strong Sidon set gives a graph containing no non-induced four-cycle. -/
theorem sumGraph_c4_free (A : Finset Γ) (hA : IsSidon (A : Set Γ)) :
    ¬ (cycleGraph 4).IsContained (sumGraph A) := by
  rintro ⟨f⟩
  have h02 : f (0 : Fin 4) ≠ f 2 := by
    intro h
    exact (by decide : (0 : Fin 4) ≠ 2) (f.injective h)
  have h13 : f (1 : Fin 4) = f 3 :=
    sumGraph_common_neighbor_unique A hA h02
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (f.injective h13)

section Finite

variable [Fintype Γ] [DecidableEq Γ]

/-- Translating a permitted sum by `-x` gives its unique possible neighbor of
`x`; the only possible deletion is the loop at `x` itself. -/
theorem neighborFinset_sumGraph (A : Finset Γ) (x : Γ) :
    (sumGraph A).neighborFinset x = (A.image (fun a => a - x)).erase x := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, sumGraph_adj, Finset.mem_erase,
    Finset.mem_image]
  constructor
  · rintro ⟨hxy, hsum⟩
    refine ⟨hxy.symm, x + y, hsum, ?_⟩
    simp [add_comm]
  · rintro ⟨hyx, a, ha, heq⟩
    refine ⟨hyx.symm, ?_⟩
    have hsum : x + y = a := by
      rw [← heq]
      simp [add_comm]
    rwa [hsum]

/-- The degree is exact: one edge is removed precisely when the doubled
vertex lies in the Sidon set. This identity does not require the Sidon property. -/
theorem degree_sumGraph (A : Finset Γ) (x : Γ) :
    (sumGraph A).degree x = if x + x ∈ A then A.card - 1 else A.card := by
  have hinj : Function.Injective (fun a : Γ => a - x) := by
    intro a b h
    calc
      a = (a - x) + x := (sub_add_cancel a x).symm
      _ = (b - x) + x := congrArg (fun z => z + x) h
      _ = b := sub_add_cancel b x
  have hmem : x ∈ A.image (fun a => a - x) ↔ x + x ∈ A := by
    constructor
    · intro hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
      have heq : a = x + x := by
        calc
          a = (a - x) + x := (sub_add_cancel a x).symm
          _ = x + x := congrArg (fun z => z + x) hax
      exact heq ▸ ha
    · intro hx
      exact Finset.mem_image.mpr ⟨x + x, hx, by simp⟩
  rw [← card_neighborFinset_eq_degree, neighborFinset_sumGraph,
    Finset.card_erase_eq_ite, hmem, Finset.card_image_of_injective _ hinj]

/-- Removing loops loses at most one of the `|A|` possible neighbors. -/
theorem card_pred_le_degree (A : Finset Γ) (x : Γ) :
    A.card - 1 ≤ (sumGraph A).degree x := by
  rw [degree_sumGraph]
  split_ifs <;> omega

end Finite

/-- A finite abelian Sidon sum graph is a concrete lower-bound witness for the
actual four-cycle versus star Ramsey number. -/
theorem lt_c4_star_ramsey_of_sidon [Fintype Γ]
    (A : Finset Γ) (hA : IsSidon (A : Set Γ)) (n : ℕ)
    (hsize : Fintype.card Γ ≤ n + (A.card - 1)) :
    Fintype.card Γ <
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) := by
  classical
  apply W18Bridge.lt_c4_star_ramsey_of_finite_witness (sumGraph A)
    (sumGraph_c4_free A hA)
  intro x
  have hd := card_pred_le_degree A x
  omega

section UniformFamily

variable (Δ : ℕ → Type*) [∀ N, AddCommGroup (Δ N)] [∀ N, Fintype (Δ N)]
    (A : ∀ N, Finset (Δ N)) (c N₀ : ℕ)
    (hcard : ∀ N, N₀ ≤ N → Fintype.card (Δ N) = N)
    (hSidon : ∀ N, N₀ ≤ N → IsSidon (A N : Set (Δ N)))
    (hsize : ∀ N, N₀ ≤ N → Nat.sqrt N ≤ (A N).card + c)

include hcard hSidon hsize

/-- Conditional natural-number lower bound. The uniform Sidon construction is
an explicit hypothesis, including a graph for every sufficiently large order. -/
theorem uniform_sidon_nat_lower (n : ℕ) (hn : N₀ ≤ n)
    (hc : c + 1 ≤ Nat.sqrt n) :
    n + (Nat.sqrt n - c - 1) <
      graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) := by
  let d := Nat.sqrt n - c - 1
  let N := n + d
  have hnN : n ≤ N := by dsimp [N]; omega
  have hN : N₀ ≤ N := hn.trans hnN
  have hmono : Nat.sqrt n ≤ Nat.sqrt N := Nat.sqrt_le_sqrt hnN
  have hsizeN := hsize N hN
  have hd : d ≤ (A N).card - 1 := by dsimp [d]; omega
  have hbound : Fintype.card (Δ N) ≤ n + ((A N).card - 1) := by
    rw [hcard N hN]
    dsimp [N]
    omega
  have hRamsey := lt_c4_star_ramsey_of_sidon (A N) (hSidon N hN) n hbound
  rw [hcard N hN] at hRamsey
  exact hRamsey

/-- Conditional real lower bound with an explicit constant. This is uniform
after the elementary square-root threshold, rather than only along a subsequence. -/
theorem uniform_sidon_real_lower (n : ℕ) (hn : N₀ ≤ n)
    (hc : c + 1 ≤ Nat.sqrt n) :
    (n : ℝ) + Real.sqrt n - ((c : ℝ) + 2) <
      (graphRamsey (cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) := by
  have hnat := uniform_sidon_nat_lower Δ A c N₀ hcard hSidon hsize n hn hc
  have hRamsey : (n : ℝ) + (Nat.sqrt n - c - 1 : ℕ) <
      (graphRamsey (cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) := by
    exact_mod_cast hnat
  have hcancel : Nat.sqrt n - c - 1 + c + 1 = Nat.sqrt n := by omega
  have hcancelR : ((Nat.sqrt n - c - 1 : ℕ) : ℝ) + c + 1 = Nat.sqrt n := by
    exact_mod_cast hcancel
  have hsqrt := Real.real_sqrt_lt_nat_sqrt_succ (a := n)
  linarith

/-- If the hypothetical uniform Sidon family exists, one fixed deficit has only
finitely many witnesses. No existence claim for that family is made here. -/
theorem finite_deficit_of_uniform_sidon :
    Set.Finite {n : ℕ |
      (graphRamsey (cycleGraph 4)
        (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤
          (n : ℝ) + Real.sqrt n - ((c : ℝ) + 2)} := by
  let B := max N₀ ((c + 1) ^ 2)
  refine (Finset.range B).finite_toSet.subset ?_
  intro n hn
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra h
  have hBn : B ≤ n := Nat.le_of_not_gt h
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hBn
  have hcn : c + 1 ≤ Nat.sqrt n :=
    Nat.le_sqrt'.mpr ((le_max_right _ _).trans hBn)
  exact (not_le_of_gt (uniform_sidon_real_lower Δ A c N₀
    hcard hSidon hsize n hn₀ hcn)) hn

/-- A precise sufficient construction for disproving Erdős 552(ii).
The unproved uniform Sidon hypothesis remains among the theorem parameters. -/
theorem not_erdos552ii_of_uniform_sidon :
    ¬ (∀ (C : ℝ), 0 < C →
      Set.Infinite {n : ℕ |
        (graphRamsey (cycleGraph 4)
          (completeBipartiteGraph (Fin 1) (Fin n)) : ℝ) ≤
            (n : ℝ) + Real.sqrt n - C}) := by
  intro h
  have hc₀ : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hinf := h ((c : ℝ) + 2) (by linarith)
  exact hinf (finite_deficit_of_uniform_sidon Δ A c N₀ hcard hSidon hsize)

end UniformFamily

end W18Sidon

#print axioms W18Sidon.sumGraph_adj
#print axioms W18Sidon.sumGraph_common_neighbor_unique
#print axioms W18Sidon.sumGraph_c4_free
#print axioms W18Sidon.neighborFinset_sumGraph
#print axioms W18Sidon.degree_sumGraph
#print axioms W18Sidon.card_pred_le_degree
#print axioms W18Sidon.lt_c4_star_ramsey_of_sidon
#print axioms W18Sidon.uniform_sidon_nat_lower
#print axioms W18Sidon.uniform_sidon_real_lower
#print axioms W18Sidon.finite_deficit_of_uniform_sidon
#print axioms W18Sidon.not_erdos552ii_of_uniform_sidon
