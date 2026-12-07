import W868Draft.JohnsonGeometry

set_option autoImplicit false
set_option warningAsError true

namespace W868.JohnsonGeometry

universe u v w
open SimpleGraph

/-- The three supports in a triangle of single swaps have either a common union
on all three edges, or a common intersection on all three edges. -/
theorem common_top_or_star {α : Type u} {A B C : Set α}
    (ab : Swap A B) (ac : Swap A C) (bc : Swap B C) :
    (A ∪ B = A ∪ C ∧ A ∪ B = B ∪ C) ∨ (A ∩ B = A ∩ C ∧ A ∩ B = B ∩ C) := by
  classical
  by_cases inside : C ⊆ A ∪ B
  · left
    obtain ⟨b, bC, bn⟩ := ac.2.1
    obtain ⟨a, aC, an⟩ := bc.2.1
    have bB : b ∈ B := (inside bC).resolve_left bn
    have aA : a ∈ A := (inside aC).resolve_right an
    constructor
    · ext x
      change (x ∈ A ∨ x ∈ B) ↔ (x ∈ A ∨ x ∈ C)
      constructor
      · rintro (xa | xb)
        · exact Or.inl xa
        · by_cases xa : x ∈ A
          · exact Or.inl xa
          · exact Or.inr ((ab.2.2.2 xb xa bB bn).symm ▸ bC)
      · rintro (xa | xc)
        · exact Or.inl xa
        · exact inside xc
    · ext x
      change (x ∈ A ∨ x ∈ B) ↔ (x ∈ B ∨ x ∈ C)
      constructor
      · rintro (xa | xb)
        · by_cases xb : x ∈ B
          · exact Or.inl xb
          · exact Or.inr ((ab.2.2.1 xa xb aA an).symm ▸ aC)
        · exact Or.inl xb
      · rintro (xb | xc)
        · exact Or.inr xb
        · exact inside xc
  · right
    have escape : ∃ z, z ∈ C ∧ z ∉ A ∪ B := by
      by_contra none
      apply inside
      intro z zC
      by_contra outside
      exact none ⟨z, zC, outside⟩
    obtain ⟨z, zC, outside⟩ := escape
    have za : z ∉ A := fun h => outside (Or.inl h)
    have zb : z ∉ B := fun h => outside (Or.inr h)
    obtain ⟨_, _, _, _, hc, _, _, _⟩ := escape_forces_star ab ac bc zC za zb
    have inC (x : α) : x ∈ C ↔ x = z ∨ x ∈ A ∩ B := by
      change x ∈ C ↔ x ∈ insert z (A ∩ B)
      rw [hc]
    constructor
    · ext x
      constructor
      · intro h
        exact ⟨h.1, (inC x).2 (Or.inr h)⟩
      · intro h
        rcases (inC x).1 h.2 with rfl | h'
        · exact (za h.1).elim
        · exact h'
    · ext x
      constructor
      · intro h
        exact ⟨h.2, (inC x).2 (Or.inr h)⟩
      · intro h
        rcases (inC x).1 h.2 with rfl | h'
        · exact (zb h.1).elim
        · exact h'

/-- A countable union of triangle-free graphs, stated by its edge membership. -/
def CountablyCovered {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ H : ℕ → SimpleGraph V, (∀ i, (H i).CliqueFree 3) ∧
    ∀ x y, G.Adj x y ↔ ∃ i, (H i).Adj x y

/-- The edges with one fixed label, retaining isolated vertices. -/
def slice {V : Type u} {I : Type v} (G : SimpleGraph V) (p : V → V → I)
    (comm : ∀ x y, p x y = p y x) (i : I) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ p x y = i
  symm := ⟨fun x y h => ⟨h.1.symm, (comm x y).symm.trans h.2⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem covered_of_le {V : Type u} {G H : SimpleGraph V} (sub : G ≤ H)
    (covered : CountablyCovered H) : CountablyCovered G := by
  obtain ⟨L, free, all⟩ := covered
  refine ⟨fun i => G ⊓ L i, fun i => (free i).anti inf_le_right, ?_⟩
  intro x y
  constructor
  · intro xy
    obtain ⟨i, hi⟩ := (all x y).1 (sub xy)
    exact ⟨i, xy, hi⟩
  · rintro ⟨i, hi⟩
    exact hi.1

private def jointLayer {V : Type u} {I : Type v} {J : Type w} (G : SimpleGraph V)
    (p : V → V → I) (q : V → V → J)
    (pc : ∀ x y, p x y = p y x) (qc : ∀ x y, q x y = q y x)
    (H : I → SimpleGraph V) (K : J → SimpleGraph V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ (H (p x y)).Adj x y ∧ (K (q x y)).Adj x y
  symm := ⟨fun x y h => ⟨h.1.symm,
    by rw [← pc x y]; exact h.2.1.symm,
    by rw [← qc x y]; exact h.2.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private theorem three_edges_absurd {V : Type u} (G : SimpleGraph V) (free : G.CliqueFree 3)
    {a b c : V} (ab : G.Adj a b) (ac : G.Adj a c) (bc : G.Adj b c) : False := by
  classical
  have t : G.IsNClique 3 {a, b, c} := is3Clique_triple_iff.2 ⟨ab, ac, bc⟩
  exact t.not_cliqueFree free

/-- Two local systems suffice when every triangle has all its edges in one
member of at least one system. Their countable covers are paired edge-by-edge. -/
theorem covered_iff_slices {V : Type u} {I : Type v} {J : Type w} (G : SimpleGraph V)
    (p : V → V → I) (q : V → V → J)
    (pc : ∀ x y, p x y = p y x) (qc : ∀ x y, q x y = q y x)
    (localTriangle : ∀ a b c, G.Adj a b → G.Adj a c → G.Adj b c →
      (p a b = p a c ∧ p a b = p b c) ∨ (q a b = q a c ∧ q a b = q b c)) :
    CountablyCovered G ↔ (∀ i, CountablyCovered (slice G p pc i)) ∧
      (∀ j, CountablyCovered (slice G q qc j)) := by
  classical
  constructor
  · intro h
    exact ⟨fun _ => covered_of_le (fun ⦃_ _⦄ hadj => hadj.1) h,
           fun _ => covered_of_le (fun ⦃_ _⦄ hadj => hadj.1) h⟩
  · rintro ⟨left, right⟩
    choose H hf hh using left
    choose K kf kh using right
    let L (i j : ℕ) := jointLayer G p q pc qc (fun t => H t i) (fun t => K t j)
    refine ⟨fun n => L n.unpair.1 n.unpair.2, ?_, ?_⟩
    · intro n t tri
      obtain ⟨a, b, c, ab, ac, bc, _⟩ := is3Clique_iff.mp tri
      rcases localTriangle a b c ab.1 ac.1 bc.1 with ⟨e, f⟩ | ⟨e, f⟩
      · apply three_edges_absurd (H (p a b) n.unpair.1) (hf _ _) (c := c) ab.2.1
        · rw [e]
          exact ac.2.1
        · rw [f]
          exact bc.2.1
      · apply three_edges_absurd (K (q a b) n.unpair.2) (kf _ _) (c := c) ab.2.2
        · rw [e]
          exact ac.2.2
        · rw [f]
          exact bc.2.2
    · intro x y
      constructor
      · intro xy
        obtain ⟨i, hi⟩ := (hh (p x y) x y).1 ⟨xy, rfl⟩
        obtain ⟨j, hj⟩ := (kh (q x y) x y).1 ⟨xy, rfl⟩
        refine ⟨Nat.pair i j, ?_⟩
        simp only [Nat.unpair_pair]
        exact ⟨xy, hi, hj⟩
      · rintro ⟨_, h⟩
        exact h.1

/-- Exact criterion for arbitrary, even infinite, supports. No order, finite
rank, injectivity of support, or particular rule deciding adjacent swaps is assumed. -/
theorem single_swap_cover_iff {V : Type u} {α : Type v} (G : SimpleGraph V)
    (s : V → Set α) (moves : ∀ ⦃x y⦄, G.Adj x y → Swap (s x) (s y)) :
    CountablyCovered G ↔
      (∀ T, CountablyCovered (slice G (fun x y => s x ∪ s y)
        (fun x y => Set.union_comm (s x) (s y)) T)) ∧
      (∀ R, CountablyCovered (slice G (fun x y => s x ∩ s y)
        (fun x y => Set.inter_comm (s x) (s y)) R)) := by
  apply covered_iff_slices
  intro a b c ab ac bc
  exact common_top_or_star (moves ab) (moves ac) (moves bc)

end W868.JohnsonGeometry

#print axioms W868.JohnsonGeometry.common_top_or_star
#print axioms W868.JohnsonGeometry.covered_iff_slices
#print axioms W868.JohnsonGeometry.single_swap_cover_iff
