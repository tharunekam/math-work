import Mathlib

namespace W57.AlternatingSeparators

variable {α : Type*} [DecidableEq α]

def Covers (E : α → α → Prop) (A H : Finset α) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, E a b → a ∈ H ∨ b ∈ H

def NoEdges (E : α → α → Prop) (R : Finset α) : Prop :=
  ∀ a ∈ R, ∀ b ∈ R, ¬ E a b

/-- Exact finite-set equivalence between a cover and its independent complement. -/
theorem complement_cover_iff (E : α → α → Prop) (A R : Finset α)
    (hR : R ⊆ A) : Covers E A (A \ R) ↔ NoEdges E R := by
  constructor
  · intro hc a ha b hb he
    rcases hc a (hR ha) b (hR hb) he with h | h
    · exact (Finset.mem_sdiff.mp h).2 ha
    · exact (Finset.mem_sdiff.mp h).2 hb
  · intro he a ha b hb hab
    by_cases har : a ∈ R
    · by_cases hbr : b ∈ R
      · exact False.elim (he a har b hbr hab)
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hb, hbr⟩)
    · exact Or.inl (Finset.mem_sdiff.mpr ⟨ha, har⟩)

/-- Lift a cover of the reachable induced graph by deleting the complement. -/
theorem lift_residual_cover (E : α → α → Prop) (A R C : Finset α)
    (hc : Covers E R C) : Covers E A ((A \ R) ∪ C) := by
  intro a ha b hb he
  by_cases har : a ∈ R
  · by_cases hbr : b ∈ R
    · rcases hc a har b hbr he with h | h
      · exact Or.inl (Finset.mem_union.mpr (Or.inr h))
      · exact Or.inr (Finset.mem_union.mpr (Or.inr h))
    · exact Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hb, hbr⟩)))
  · exact Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨ha, har⟩)))

/-- Exact budget equivalence. The two explicit cut/rank hypotheses are the
directed vertex-disjoint path and min-cut interfaces in the written proof.
This declaration does not formalize those graph-theoretic inputs. -/
theorem cover_rank_separator_iff (E : α → α → Prop) (A : Finset α)
    (reach : Finset α → Finset α) (rho : Finset α → ℕ)
    (hReach : ∀ Z, reach Z ⊆ A)
    (hcut : ∀ H Z, Disjoint H (reach Z) → rho H ≤ Z.card)
    (hsep : ∀ H ⊆ A, ∃ Z ⊆ A, Z.card = rho H ∧ Disjoint H (reach Z))
    (k : ℕ) :
    (∃ H ⊆ A, Covers E A H ∧ rho H ≤ k) ↔
      (∃ Z ⊆ A, Z.card ≤ k ∧ NoEdges E (reach Z)) := by
  constructor
  · rintro ⟨H, hH, hc, hk⟩
    obtain ⟨Z, hZ, hz, hd⟩ := hsep H hH
    refine ⟨Z, hZ, ?_, ?_⟩
    · omega
    · intro a ha b hb he
      rcases hc a (hReach Z ha) b (hReach Z hb) he with h | h
      · exact (Finset.disjoint_left.mp hd) h ha
      · exact (Finset.disjoint_left.mp hd) h hb
  · rintro ⟨Z, hZ, hk, he⟩
    have hd : Disjoint (A \ reach Z) (reach Z) := by
      apply Finset.disjoint_left.mpr
      intro a ha hb
      exact (Finset.mem_sdiff.mp ha).2 hb
    refine ⟨A \ reach Z, ?_, (complement_cover_iff E A (reach Z) (hReach Z)).mpr he,
      le_trans (hcut _ Z hd) hk⟩
    intro a ha
    exact (Finset.mem_sdiff.mp ha).1

/-- Residual-cover budget, with the path-count upper bound made explicit. -/
theorem localized_budget (E : α → α → Prop) (A : Finset α)
    (reach : Finset α → Finset α) (rho : Finset α → ℕ) (delta : ℕ)
    (hopt : ∀ H, Covers E A H → delta + 1 ≤ rho H)
    (hpath : ∀ Z C, rho ((A \ reach Z) ∪ C) ≤ Z.card + C.card)
    (Z C : Finset α) (hc : Covers E (reach Z) C) :
    delta + 1 ≤ Z.card + C.card :=
  le_trans (hopt _ (lift_residual_cover E A (reach Z) C hc)) (hpath Z C)

/-- A near-full candidate's selected unmatched sources must reach a
diameter edge. Reachability after deleting the other sources is abstract. -/
theorem source_subset_edge (E : α → α → Prop) (A U S : Finset α)
    (reach : Finset α → Finset α) (s delta : ℕ)
    (hUA : U ⊆ A) (hSU : S ⊆ U) (hU : U.card = s + delta)
    (hS : S.card = s)
    (hforbid : ∀ Z ⊆ A, Z.card ≤ delta → ¬ NoEdges E (reach Z)) :
    ∃ a ∈ reach (U \ S), ∃ b ∈ reach (U \ S), E a b := by
  classical
  have hsub : U \ S ⊆ A := by
    intro a ha
    exact hUA (Finset.mem_sdiff.mp ha).1
  have hcard : (U \ S).card = delta := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hSU]
    omega
  by_contra hn
  apply hforbid (U \ S) hsub (by omega)
  intro a ha b hb he
  exact hn ⟨a, ha, b, hb, he⟩

/-- Each collapsed alternating arc is shorter than two unit steps. -/
theorem transport_arc_lt_two {X : Type*} [PseudoMetricSpace X]
    (a b q : X) (ha : dist a q < 1) (hb : dist b q < 1) : dist a b < 2 := by
  have ht := dist_triangle a q b
  rw [dist_comm q b] at ht
  linarith

end W57.AlternatingSeparators
