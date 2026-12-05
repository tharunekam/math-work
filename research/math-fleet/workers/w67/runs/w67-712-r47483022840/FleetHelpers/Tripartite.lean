import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.OrderClosed
import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite

/-! Turán's cyclic three-part construction for the tetrahedron problem. -/

namespace FleetHelpers.Tripartite

/-- A rainbow triple, or a double colour followed by its successor modulo three. -/
def cyclicTriple (a b c : Fin 3) : Bool :=
  ((a != b) && (a != c) && (b != c)) ||
  ((a == b) && (c == a + 1)) ||
  ((b == c) && (a == b + 1)) ||
  ((c == a) && (b == c + 1))

/-- Among the four triples of any four colours, at least one fails the edge rule. -/
theorem four_colors :
    ∀ a b c d : Fin 3, ¬ (cyclicTriple a b c = true ∧ cyclicTriple a b d = true ∧
      cyclicTriple a c d = true ∧ cyclicTriple b c d = true) := by
  decide

/-- Exactly fifteen of the twenty-seven ordered colour triples are permitted. -/
theorem cyclicTriple_count :
    ((Finset.univ : Finset (Fin 3 × Fin 3 × Fin 3)).filter
      (fun t => cyclicTriple t.1 t.2.1 t.2.2 = true)).card = 15 := by
  decide

private theorem accepted_permutations :
    ∀ a b c : Fin 3, cyclicTriple a b c = true →
      cyclicTriple a c b = true ∧ cyclicTriple b a c = true ∧
      cyclicTriple b c a = true ∧ cyclicTriple c a b = true ∧ cyclicTriple c b a = true := by
  decide

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The three-uniform family obtained from any colouring of the vertices. -/
noncomputable def cyclicEdges (χ : V → Fin 3) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard 3).filter fun e =>
    ∀ a ∈ e, ∀ b ∈ e, ∀ c ∈ e,
      a ≠ b → a ≠ c → b ≠ c → cyclicTriple (χ a) (χ b) (χ c) = true

/-- The membership of a triple of distinct vertices depends only on its three colours. -/
theorem triple_mem_iff (χ : V → Fin 3) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V) ∈ cyclicEdges χ ↔ cyclicTriple (χ a) (χ b) (χ c) = true := by
  classical
  constructor
  · intro he
    exact (Finset.mem_filter.mp he).2 a (by simp) b (by simp) c (by simp) hab hac hbc
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩⟩, ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := accepted_permutations _ _ _ h
    intro i hi j hj k hk hij hik hjk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj hk
    grind

theorem cyclicEdges_uniform (χ : V → Fin 3) : (cyclicEdges χ).IsUniform 3 := by
  classical
  intro e he
  exact (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2

/-- No four vertices span a complete 3-uniform hypergraph. -/
theorem cyclicEdges_tetrahedron_free (χ : V → Fin 3) :
    ¬ (cyclicEdges χ).ContainsCompleteHypergraph 3 4 := by
  classical
  rintro ⟨S, hS, hfull⟩
  obtain ⟨w, x, y, z, hwx, hwy, hwz, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_four.mp hS
  have edge (a b c : V) (ha : a ∈ ({w, x, y, z} : Finset V))
      (hb : b ∈ ({w, x, y, z} : Finset V)) (hc : c ∈ ({w, x, y, z} : Finset V))
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      cyclicTriple (χ a) (χ b) (χ c) = true := by
    have hmem : ({a, b, c} : Finset V) ∈ ({w, x, y, z} : Finset V).powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha (Finset.insert_subset hb (Finset.singleton_subset_iff.mpr hc)),
        Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩⟩
    have h := (Finset.mem_filter.mp (hfull hmem)).2
    exact h a (by simp) b (by simp) c (by simp) hab hac hbc
  exact four_colors (χ w) (χ x) (χ y) (χ z)
    ⟨edge w x y (by simp) (by simp) (by simp) hwx hwy hxy,
     edge w x z (by simp) (by simp) (by simp) hwx hwz hxz,
     edge w y z (by simp) (by simp) (by simp) hwy hwz hyz,
     edge x y z (by simp) (by simp) (by simp) hxy hxz hyz⟩

/-- Consequently every colouring supplies a lower bound on the catalogue extremal number. -/
theorem cyclicEdges_card_le (n : ℕ) (χ : Fin n → Fin 3) :
    (cyclicEdges χ).card ≤ Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter]
  refine ⟨Finset.mem_powerset.mpr ?_, cyclicEdges_tetrahedron_free χ⟩
  intro e he
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cyclicEdges_uniform χ e he⟩

private abbrev ColorTriple := Fin 3 × Fin 3 × Fin 3

/-- Separate the colours of three specified vertices from the remaining assignment. -/
private def splitColors (a b c : V) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (V → Fin 3) ≃ ColorTriple × ({v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → Fin 3) where
  toFun χ := ((χ a, χ b, χ c), fun v => χ v.1)
  invFun t v := if ha : v = a then t.1.1 else if hb : v = b then t.1.2.1
    else if hc : v = c then t.1.2.2 else t.2 ⟨v, ha, hb, hc⟩
  left_inv χ := by
    funext v
    by_cases ha : v = a <;> by_cases hb : v = b <;> by_cases hc : v = c <;> simp_all
  right_inv t := by
    rcases t with ⟨⟨A, B, C⟩, rest⟩
    apply Prod.ext
    · simp [Ne.symm hab, Ne.symm hac, Ne.symm hbc]
    · funext v
      simp [v.property.1, v.property.2.1, v.property.2.2]

/-- Double-counting a fixed candidate edge over all vertex colourings gives the exact
ratio 15/27, irrespective of how many other vertices there are. -/
theorem colorings_containing_triple (e : Finset V) (he : e.card = 3) :
    9 * ((Finset.univ : Finset (V → Fin 3)).filter (fun χ => e ∈ cyclicEdges χ)).card =
      5 * Fintype.card (V → Fin 3) := by
  classical
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp he
  let R := {v : V // v ≠ a ∧ v ≠ b ∧ v ≠ c} → Fin 3
  let E : (V → Fin 3) ≃ ColorTriple × R := splitColors a b c hab hac hbc
  let G := (Finset.univ : Finset ColorTriple).filter (fun t => cyclicTriple t.1 t.2.1 t.2.2 = true)
  let A := (Finset.univ : Finset (V → Fin 3)).filter
    (fun χ => ({a, b, c} : Finset V) ∈ cyclicEdges χ)
  have himage : A.map E.toEmbedding = G ×ˢ (Finset.univ : Finset R) := by
    ext t
    constructor
    · intro h
      obtain ⟨χ, hχ, rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (triple_mem_iff χ hab hac hbc).mp (Finset.mem_filter.mp hχ).2⟩, Finset.mem_univ _⟩
    · intro h
      refine Finset.mem_map.mpr ⟨E.symm t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        E.apply_symm_apply t⟩
      apply (triple_mem_iff (E.symm t) hab hac hbc).mpr
      change cyclicTriple (E (E.symm t)).1.1 (E (E.symm t)).1.2.1 (E (E.symm t)).1.2.2 = true
      rw [E.apply_symm_apply]
      exact (Finset.mem_filter.mp (Finset.mem_product.mp h).1).2
  have hcard : A.card = G.card * Fintype.card R := by
    simpa only [Finset.card_map, Finset.card_product, Finset.card_univ] using congrArg Finset.card himage
  have hsize : Fintype.card (V → Fin 3) = 27 * Fintype.card R := by
    simpa [ColorTriple] using Fintype.card_congr E
  change 9 * A.card = 5 * Fintype.card (V → Fin 3)
  rw [hcard, show G.card = 15 from cyclicTriple_count, hsize]
  omega

private theorem filter_card_sum {T : Type*} (s : Finset T) (p : T → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ i ∈ s, (if p i then 1 else 0 : ℕ) :=
  (Finset.sum_boole (R := ℕ) p s).symm

/-- Turán's cyclic construction, averaged over all colourings, gives a finite-size bound.
It implies the classical lower bound of 5/9 for the limiting tetrahedron density. -/
theorem five_ninths_finite (n : ℕ) :
    5 * n.choose 3 ≤ 9 * Hypergraph.cliqueExtremalNumber n 3 4 := by
  classical
  let T : Finset (Finset (Fin n)) := Finset.univ.powersetCard 3
  let C := Fin n → Fin 3
  have hrow (χ : C) : (cyclicEdges χ).card =
      ∑ e ∈ T, (if e ∈ cyclicEdges χ then 1 else 0 : ℕ) := by
    apply Finset.card_eq_sum_ite
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, cyclicEdges_uniform χ e he⟩
  have hsum : (∑ χ : C, 9 * (cyclicEdges χ).card) = 5 * (n.choose 3) * Fintype.card C := by
    calc
      _ = ∑ χ : C, ∑ e ∈ T, 9 * (if e ∈ cyclicEdges χ then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro χ _
        rw [hrow, Finset.mul_sum]
      _ = ∑ e ∈ T, ∑ χ : C, 9 * (if e ∈ cyclicEdges χ then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ _e ∈ T, 5 * Fintype.card C := by
        apply Finset.sum_congr rfl
        intro e he
        rw [← Finset.mul_sum, ← filter_card_sum]
        exact colorings_containing_triple e (Finset.mem_powersetCard.mp he).2
      _ = _ := by simp [T, Nat.mul_assoc, Nat.mul_comm]
  have hle : (∑ χ : C, 9 * (cyclicEdges χ).card) ≤
      (9 * Hypergraph.cliqueExtremalNumber n 3 4) * Fintype.card C := by
    calc
      _ ≤ ∑ _χ : C, 9 * Hypergraph.cliqueExtremalNumber n 3 4 :=
        Finset.sum_le_sum fun χ _ => Nat.mul_le_mul_left 9 (cyclicEdges_card_le n χ)
      _ = _ := by simp [Nat.mul_comm]
  rw [hsum] at hle
  by_contra hn
  exact (Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge hn) (Fintype.card_pos (α := C))).not_ge hle

/-- The finite normalized edge density is at least 5/9 whenever triples exist. -/
theorem five_ninths_normalized {n : ℕ} (hn : 3 ≤ n) :
    (5 : ℝ) / 9 ≤ (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / (n.choose 3 : ℝ) := by
  have hpos : 0 < (n.choose 3 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  apply (le_div_iff₀ hpos).mpr
  have h : 5 * (n.choose 3 : ℝ) ≤ 9 * (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) := by
    exact_mod_cast five_ninths_finite n
  linarith

/-- Any limit asked for in the tetrahedron case is at least 5/9. -/
theorem five_ninths_le_limit {d : ℝ}
    (hd : Filter.Tendsto
      (fun n : ℕ => (Hypergraph.cliqueExtremalNumber n 3 4 : ℝ) / (n.choose 3 : ℝ))
      Filter.atTop (nhds d)) : (5 : ℝ) / 9 ≤ d := by
  apply le_of_tendsto_of_tendsto tendsto_const_nhds hd
  exact Filter.eventually_atTop.mpr ⟨3, fun _ hn => five_ninths_normalized hn⟩

end FleetHelpers.Tripartite
