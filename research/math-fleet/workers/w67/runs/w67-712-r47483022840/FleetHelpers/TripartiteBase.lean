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

end FleetHelpers.Tripartite
