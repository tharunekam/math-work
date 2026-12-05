import FormalConjecturesForMathlib.Combinatorics.Hypergraph.Finite
import Mathlib.Tactic

/-! # Complement identities for finite triple systems -/

namespace W251Complement

open Filter

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Complement an edge family inside the collection of triples on the ground set. -/
def complement (G : Finset (Finset V)) : Finset (Finset V) :=
  Finset.univ.powersetCard 3 \ G

theorem complement_subset (G : Finset (Finset V)) :
    complement G ⊆ Finset.univ.powersetCard 3 := by
  intro e he
  exact (Finset.mem_sdiff.mp he).1

theorem card_complement_add_card {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    (complement G).card + G.card = (Fintype.card V).choose 3 := by
  simpa only [complement, Finset.card_powersetCard, Finset.card_univ] using
    Finset.card_sdiff_add_card_eq_card hG

theorem induced_subset_triples {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    G.hypergraphInduce S ⊆ S.powersetCard 3 := by
  intro e he
  obtain ⟨heG, heS⟩ := Finset.mem_filter.mp he
  exact Finset.mem_powersetCard.mpr ⟨heS, (Finset.mem_powersetCard.mp (hG heG)).2⟩

theorem induce_complement (G : Finset (Finset V)) (S : Finset V) :
    (complement G).hypergraphInduce S = S.powersetCard 3 \ G.hypergraphInduce S := by
  ext e
  simp only [complement, Finset.hypergraphInduce, Finset.mem_filter, Finset.mem_sdiff,
    Finset.mem_powersetCard, Finset.subset_univ, true_and]
  tauto

theorem induced_card_sum {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) :
    ((complement G).hypergraphInduce S).card + (G.hypergraphInduce S).card =
      S.card.choose 3 := by
  rw [induce_complement, Finset.card_sdiff_add_card_eq_card (induced_subset_triples hG S),
    Finset.card_powersetCard]

theorem four_vertex_card_sum {G : Finset (Finset V)}
    (hG : G ⊆ Finset.univ.powersetCard 3) (S : Finset V) (hS : S.card = 4) :
    ((complement G).hypergraphInduce S).card + (G.hypergraphInduce S).card = 4 := by
  simpa only [hS, show (4 : ℕ).choose 3 = 4 by decide] using induced_card_sum hG S

theorem complement_induced_zero_iff (G : Finset (Finset V)) (S : Finset V) :
    ((complement G).hypergraphInduce S).card = 0 ↔ S.powersetCard 3 ⊆ G := by
  rw [induce_complement, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  constructor
  · intro h e he
    exact (Finset.mem_filter.mp (h he)).1
  · intro h e he
    exact Finset.mem_filter.mpr ⟨h he, (Finset.mem_powersetCard.mp he).1⟩

/-- No four vertices induce either zero triples or three triples. -/
def AvoidsZeroThree (H : Finset (Finset V)) : Prop :=
  ∀ S : Finset V, S.card = 4 →
    (H.hypergraphInduce S).card ≠ 0 ∧ (H.hypergraphInduce S).card ≠ 3

theorem forbidden_iff {G : Finset (Finset V)} (hG : G ⊆ Finset.univ.powersetCard 3) :
    (¬ G.ContainsCompleteHypergraph 3 4 ∧
      ∀ S : Finset V, S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ↔
      AvoidsZeroThree (complement G) := by
  constructor
  · rintro ⟨hfour, hone⟩ S hS
    have hsum := four_vertex_card_sum hG S hS
    constructor
    · intro hzero
      exact hfour ⟨S, hS, (complement_induced_zero_iff G S).mp hzero⟩
    · intro hthree
      exact hone S hS (by omega)
  · intro h
    constructor
    · rintro ⟨S, hS, hfull⟩
      exact (h S hS).1 ((complement_induced_zero_iff G S).mpr hfull)
    · intro S hS hone
      have hsum := four_vertex_card_sum hG S hS
      exact (h S hS).2 (by omega)

end Finite

/-- Transfer the asymptotic lower bound for the complementary family to the
upper bound for tetrahedron-free families that forbid a single induced triple. -/
theorem upper_of_lower
    (lower : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
      H ⊆ Finset.univ.powersetCard 3 → AvoidsZeroThree H →
        (4 / 9 - ε) * (n.choose 3 : ℝ) ≤ (H.card : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
      G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
        (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ) := by
  intro ε hε
  filter_upwards [lower ε hε] with n hn
  intro G hG hfour hone
  have hlow := hn (complement G) (complement_subset G) ((forbidden_iff hG).mp ⟨hfour, hone⟩)
  have hcard : (complement G).card + G.card = n.choose 3 := by
    simpa using card_complement_add_card hG
  have hcard' : ((complement G).card : ℝ) + (G.card : ℝ) = (n.choose 3 : ℝ) := by
    exact_mod_cast hcard
  nlinarith only [hlow, hcard']

end W251Complement
