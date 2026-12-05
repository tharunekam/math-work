import FleetHelpers.Codegree
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace FleetHelpers.Codegree

variable {E P : Type*}

/-- Column sums of a finite incidence matrix. -/
def columnDegree (edges : Finset E) (I : E → P → ℕ) (p : P) : ℕ :=
  ∑ e ∈ edges, I e p

/-- Each incidence at p contributes the column degree of p. -/
theorem sum_columnDegree_sq (edges : Finset E) (pairs : Finset P) (I : E → P → ℕ) :
    (∑ p ∈ pairs, columnDegree edges I p ^ 2) =
      ∑ e ∈ edges, ∑ p ∈ pairs, I e p * columnDegree edges I p := by
  calc
    _ = ∑ p ∈ pairs, ∑ e ∈ edges, I e p * columnDegree edges I p := by
      apply Finset.sum_congr rfl
      intro p _
      rw [← Finset.sum_mul, pow_two]
      rfl
    _ = _ := Finset.sum_comm

/-- Three incidences per edge and an upper bound for their total column degrees
give the finite Cauchy–Schwarz estimate on the entire edge family. -/
theorem edge_count_from_weighted_rows (edges : Finset E) (pairs : Finset P)
    (I : E → P → ℕ) (B : ℕ)
    (rows : ∀ e ∈ edges, (∑ p ∈ pairs, I e p) = 3)
    (weighted : ∀ e ∈ edges, (∑ p ∈ pairs, I e p * columnDegree edges I p) ≤ B) :
    9 * edges.card ≤ pairs.card * B := by
  have total : (∑ p ∈ pairs, columnDegree edges I p) = 3 * edges.card := by
    calc
      _ = ∑ e ∈ edges, ∑ p ∈ pairs, I e p := Finset.sum_comm
      _ = ∑ _e ∈ edges, (3 : ℕ) := Finset.sum_congr rfl rows
      _ = _ := by simp [Nat.mul_comm]
  have sqbound : (∑ p ∈ pairs, columnDegree edges I p ^ 2) ≤ edges.card * B := by
    rw [sum_columnDegree_sq]
    calc
      _ ≤ ∑ _e ∈ edges, B := Finset.sum_le_sum weighted
      _ = _ := by simp
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq pairs (fun _ => (1 : ℕ)) (columnDegree edges I)
  have bound : (3 * edges.card) ^ 2 ≤ pairs.card * (edges.card * B) := by
    have cauchy' : (∑ p ∈ pairs, columnDegree edges I p) ^ 2 ≤
        pairs.card * (∑ p ∈ pairs, columnDegree edges I p ^ 2) := by simpa using cauchy
    rw [total] at cauchy'
    exact cauchy'.trans (Nat.mul_le_mul_left _ sqbound)
  by_cases hz : edges.card = 0
  · simp [hz]
  · refine Nat.le_of_mul_le_mul_right (c := edges.card) ?_ (Nat.pos_of_ne_zero hz)
    calc
      (9 * edges.card) * edges.card = (3 * edges.card) ^ 2 := by ring
      _ ≤ pairs.card * (edges.card * B) := bound
      _ = (pairs.card * B) * edges.card := by ring


section FinsetIncidence

variable {V : Type*} [DecidableEq V]

/-- One incidence of an unordered vertex pair with an edge. -/
def pairIncidence (e p : Finset V) : ℕ := if p ⊆ e then 1 else 0

/-- Counting containing edges by edge yields the same degree as counting their
third vertices. Uniformity and the two distinct endpoints are essential here. -/
theorem columnDegree_pair [Fintype V] (H : Finset (Finset V)) (hu : H.IsUniform 3)
    {a b : V} (hab : a ≠ b) :
    columnDegree H pairIncidence ({a, b} : Finset V) = pairCodegree H a b := by
  classical
  let T := (Finset.univ : Finset V).filter
    (fun x => x ≠ a ∧ x ≠ b ∧ ({a, b, x} : Finset V) ∈ H)
  let G := H.filter (fun e => ({a, b} : Finset V) ⊆ e)
  have col : columnDegree H pairIncidence ({a,b} : Finset V) = G.card := by
    simp only [G, columnDegree, pairIncidence, Finset.card_eq_sum_ones, Finset.sum_filter]
  have deg : pairCodegree H a b = T.card := by
    simp only [T, pairCodegree, pairHit, Finset.card_eq_sum_ones, Finset.sum_filter]
  have image_eq : T.image (fun x => ({a, b, x} : Finset V)) = G := by
    ext e
    constructor
    · intro he
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
      have hx' := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨hx'.2.2, ?_⟩
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      tauto
    · intro he
      obtain ⟨heH, hp⟩ := Finset.mem_filter.mp he
      have hrem : (e \ ({a, b} : Finset V)).card = 1 := by
        rw [Finset.card_sdiff_of_subset hp, hu e heH]
        simp [hab]
      obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hrem
      have hxmem : x ∈ e \ ({a, b} : Finset V) := by rw [hx]; simp
      have hxnot : x ≠ a ∧ x ≠ b := by
        simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
          (Finset.mem_sdiff.mp hxmem).2
      have heq : e = ({a, b, x} : Finset V) := by
        calc
          e = ({a, b} : Finset V) ∪ (e \ {a, b}) := (Finset.union_sdiff_of_subset hp).symm
          _ = _ := by rw [hx]; ext y; simp
      refine Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, heq.symm⟩
      exact ⟨hxnot.1, hxnot.2, heq ▸ heH⟩
  have inj : Set.InjOn (fun x => ({a,b,x} : Finset V)) (↑T : Set V) := by
    intro x hx y _ hxy
    have hh := (Finset.mem_filter.mp hx).2
    change ({a, b, x} : Finset V) = {a, b, y} at hxy
    have hm : x ∈ ({a,b,y} : Finset V) := by rw [← hxy]; simp
    simpa [hh.1, hh.2.1] using hm
  rw [col, deg, ← image_eq]
  exact Finset.card_image_of_injOn inj

/-- Restrict the universal pair-incidence sum to the actual two-element
subsets of the row edge. -/
theorem pair_weighted_row [Fintype V] (e : Finset V) (f : Finset V → ℕ) :
    (∑ p ∈ (Finset.univ : Finset V).powersetCard 2, pairIncidence e p * f p) =
      ∑ p ∈ e.powersetCard 2, f p := by
  classical
  have supports : ((Finset.univ : Finset V).powersetCard 2).filter (fun p => p ⊆ e) =
      e.powersetCard 2 := by
    ext p
    simp [Finset.mem_powersetCard, and_comm]
  rw [← supports, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p ⊆ e <;> simp [pairIncidence, hp]


/-- The three two-element faces of a triple, with each face appearing once. -/
theorem pair_sum_triple {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f : Finset V → ℕ) :
    (∑ p ∈ ({a,b,c} : Finset V).powersetCard 2, f p) =
      f {a,b} + f {a,c} + f {b,c} := by
  classical
  have faces : ({a,b,c} : Finset V).powersetCard 2 =
      ({{a,b}, {a,c}, {b,c}} : Finset (Finset V)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hp
      have eqf : p = ({a,b,c} : Finset V).filter (fun x => x ∈ p) := by
        ext z
        exact ⟨fun hz => Finset.mem_filter.mpr ⟨hsub hz, hz⟩, fun hz => (Finset.mem_filter.mp hz).2⟩
      by_cases ha : a ∈ p <;> by_cases hb : b ∈ p <;> by_cases hc : c ∈ p
      all_goals
        simp [Finset.filter_insert, Finset.filter_singleton, ha, hb, hc] at eqf
        rw [eqf] at hcard ⊢
        simp_all [Finset.card_insert_of_notMem]
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;>
        apply Finset.mem_powersetCard.mpr <;> constructor
      all_goals first
        | (intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto)
        | simp [hab, hac, hbc, Finset.card_insert_of_notMem]
  have h1 : ({a,b} : Finset V) ≠ {a,c} := by
    intro h
    have hm : b ∈ ({a,c} : Finset V) := by rw [← h]; simp
    simp [Ne.symm hab, hbc] at hm
  have h2 : ({a,b} : Finset V) ≠ {b,c} := by
    intro h
    have hm : a ∈ ({b,c} : Finset V) := by rw [← h]; simp
    simp [hab, hac] at hm
  have h3 : ({a,c} : Finset V) ≠ {b,c} := by
    intro h
    have hm : a ∈ ({b,c} : Finset V) := by rw [← h]; simp
    simp [hab, hac] at hm
  rw [faces]
  simp [Finset.sum_insert, h1, h2, h3, Nat.add_assoc]

/-- A finite tetrahedron-free three-uniform family has at most the stated
number of edges. All incidences are unordered pairs of distinct vertices. -/
theorem nine_mul_card_le {n : ℕ} (H : Finset (Finset (Fin n)))
    (hu : H.IsUniform 3) (hfree : ¬ H.ContainsCompleteHypergraph 3 4) :
    9 * H.card ≤ n.choose 2 * (2 * n - 3) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).powersetCard 2
  have rows (e : Finset (Fin n)) (he : e ∈ H) :
      (∑ p ∈ pairs, pairIncidence e p) = 3 := by
    have eqn := pair_weighted_row e (fun _ => (1 : ℕ))
    simpa [pairs, hu e he, Finset.card_powersetCard] using eqn
  have weighted (e : Finset (Fin n)) (he : e ∈ H) :
      (∑ p ∈ pairs, pairIncidence e p * columnDegree H pairIncidence p) ≤ 2 * n - 3 := by
    obtain ⟨a,b,c,hab,hac,hbc,eqe⟩ := Finset.card_eq_three.mp (hu e he)
    subst e
    change (∑ p ∈ (Finset.univ : Finset (Fin n)).powersetCard 2,
      pairIncidence {a,b,c} p * columnDegree H pairIncidence p) ≤ _
    rw [pair_weighted_row, pair_sum_triple hab hac hbc,
      columnDegree_pair H hu hab, columnDegree_pair H hu hac, columnDegree_pair H hu hbc]
    exact edge_codegree_sum_fin H hfree hab hac hbc he
  have bound := edge_count_from_weighted_rows H pairs pairIncidence (2*n-3) rows weighted
  simpa [pairs, Finset.card_powersetCard] using bound

end FinsetIncidence


/-- The finite codegree estimate applies to the precise supremum in the registered problem. -/
theorem nine_mul_extremal_le (n : ℕ) :
    9 * Hypergraph.cliqueExtremalNumber n 3 4 ≤ n.choose 2 * (2 * n - 3) := by
  classical
  have hq : Hypergraph.cliqueExtremalNumber n 3 4 ≤ (n.choose 2 * (2*n-3)) / 9 := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    apply Finset.sup_le
    intro H hH
    simp only [Finset.mem_filter] at hH
    obtain ⟨hpow, hfree⟩ := hH
    have hu : H.IsUniform 3 := by
      intro e he
      exact (Finset.mem_powersetCard.mp ((Finset.mem_powerset.mp hpow) he)).2
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 9)).2
      (by simpa only [Nat.mul_comm H.card 9] using nine_mul_card_le H hu hfree)
  simpa only [Nat.mul_comm (Hypergraph.cliqueExtremalNumber n 3 4) 9] using
    (Nat.le_div_iff_mul_le (by decide : 0 < 9)).1 hq

theorem scaled_extremal_le (n : ℕ) :
    3 * Hypergraph.cliqueExtremalNumber n 3 4 * (n-2) ≤ n.choose 3 * (2*n-3) := by
  have choose : n.choose 3 * 3 = n.choose 2 * (n-2) := Nat.choose_succ_right_eq n 2
  refine Nat.le_of_mul_le_mul_right (c := 3) ?_ (by decide)
  calc
    (3 * Hypergraph.cliqueExtremalNumber n 3 4 * (n-2)) * 3 =
        (9 * Hypergraph.cliqueExtremalNumber n 3 4) * (n-2) := by ring
    _ ≤ (n.choose 2 * (2*n-3)) * (n-2) := Nat.mul_le_mul_right _ (nine_mul_extremal_le n)
    _ = (n.choose 2 * (n-2)) * (2*n-3) := by ring
    _ = (n.choose 3 * (2*n-3)) * 3 := by rw [← choose]; ring

/-- For n≥3 this error term tends to zero. -/
theorem normalized_extremal_le (n : ℕ) (hn : 3 ≤ n) :
    (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3 ≤
      2 / 3 + 1 / (n : ℝ) := by
  have n3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have cn : (0 : ℝ) < n.choose 3 := by exact_mod_cast Nat.choose_pos hn
  have n0 : (0 : ℝ) < n := by linarith
  have n2 : (0 : ℝ) < (n : ℝ) - 2 := by linarith
  have d0 : (0 : ℝ) < 3 * ((n : ℝ) - 2) := by linarith
  have scaled : (3 : ℝ) * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) * ((n-2 : ℕ) : ℝ) ≤
      (n.choose 3 : ℝ) * ((2*n-3 : ℕ) : ℝ) := by exact_mod_cast scaled_extremal_le n
  rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 3 ≤ 2*n)] at scaled
  push_cast at scaled
  calc
    _ ≤ (2*(n : ℝ) - 3) / (3*((n : ℝ)-2)) := by
      apply (div_le_div_iff₀ cn d0).2
      nlinarith [scaled]
    _ = 2 / 3 + 1 / (3*((n : ℝ)-2)) := by
      field_simp [ne_of_gt n2]
      ring
    _ ≤ 2 / 3 + 1 / (n : ℝ) := by
      exact add_le_add le_rfl ((div_le_div_iff₀ d0 n0).2 (by linarith))

open Filter
open scoped Topology

/-- Every limit of the registered K₄³ extremal density is at most two thirds. -/
theorem limiting_density_le_two_thirds {L : ℝ}
    (h : Tendsto (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / n.choose 3)
      atTop (𝓝 L)) : L ≤ 2 / 3 := by
  have upper : Tendsto (fun n : ℕ => (2/3 : ℝ) + 1/(n : ℝ)) atTop (𝓝 (2/3)) := by
    have constant : Tendsto (fun _ : ℕ => (2/3 : ℝ)) atTop (𝓝 (2/3 : ℝ)) := tendsto_const_nhds
    have reciprocal : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using constant.add reciprocal
  exact le_of_tendsto_of_tendsto h upper
    ((eventually_ge_atTop (3 : ℕ)).mono fun n hn => normalized_extremal_le n hn)

end FleetHelpers.Codegree
