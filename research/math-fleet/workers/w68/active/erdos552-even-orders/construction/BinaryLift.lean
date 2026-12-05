import BinaryInsertions

/-! The regular affine base lift, with an optional internal perfect matching. -/

namespace W68BinaryLift

open SimpleGraph W68AffineHost W68BinaryMatching W68BinaryInsertions

variable {X F : Type*} [Field F] [CharP F 2]

def graph (H : SimpleGraph X) (col : X → F) (inner : Bool) : SimpleGraph (X × F) where
  Adj p q := p ≠ q ∧ (H.Adj p.1 q.1 ∨ (inner = true ∧ p.1 = q.1)) ∧
    p.2 + q.2 = col p.1 * col q.1
  symm.symm p q h := by
    refine ⟨h.1.symm, ?_, ?_⟩
    · rcases h.2.1 with h | ⟨hi, he⟩
      · exact Or.inl h.symm
      · exact Or.inr ⟨hi, he.symm⟩
    · simpa only [add_comm, mul_comm] using h.2.2
  loopless.irrefl _ h := h.1 rfl

variable [DecidableEq X] [DecidableEq F] (H : SimpleGraph X) [DecidableRel H.Adj]

instance (col : X → F) (inner : Bool) : DecidableRel (graph H col inner).Adj :=
  fun p q => inferInstanceAs (Decidable (p ≠ q ∧
    (H.Adj p.1 q.1 ∨ (inner = true ∧ p.1 = q.1)) ∧ p.2 + q.2 = col p.1 * col q.1))

theorem contains (col : X → F) (inner : Bool) : ContainsLift (graph H col inner) H col := by
  intro p q hpq he
  refine ⟨?_, Or.inl hpq, he⟩
  intro h
  subst q
  exact H.irrefl hpq

theorem embeds (col : X ↪ F) (inner : Bool) {p q : X × F}
    (h : (graph H col inner).Adj p q) :
    (host F).Adj (oldEmbedding col p) (oldEmbedding col q) :=
  ⟨fun he => h.1 ((oldEmbedding col).injective he), h.2.2⟩

variable [Fintype X] [Fintype F]

def columns (inner : Bool) (x : X) : Finset X :=
  if inner then insert x (H.neighborFinset x) else H.neighborFinset x

private theorem mem_columns (inner : Bool) (x u : X) :
    u ∈ columns H inner x ↔ H.Adj x u ∨ (inner = true ∧ x = u) := by
  cases inner <;> simp [columns, mem_neighborFinset, or_comm, eq_comm]

def neighbor (col : X → F) (p : X × F) (x : X) : X × F :=
  (x, col p.1 * col x + p.2)

theorem neighbors (col : X → F) (inner : Bool) (nz : inner = true → ∀ x, col x ≠ 0)
    (p : X × F) : (graph H col inner).neighborFinset p =
    (columns H inner p.1).image (neighbor col p) := by
  ext q
  constructor
  · intro hq
    have h := ((graph H col inner).mem_neighborFinset p q).mp hq
    refine Finset.mem_image.mpr ⟨q.1, (mem_columns H inner _ _).mpr h.2.1, ?_⟩
    apply Prod.ext rfl
    change col p.1 * col q.1 + p.2 = q.2
    calc
      _ = (p.2 + q.2) + p.2 := by rw [h.2.2]
      _ = q.2 + (p.2 + p.2) := by ring
      _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
  · intro hq
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hq
    have hal := (mem_columns H inner p.1 u).mp hu
    apply ((graph H col inner).mem_neighborFinset p _).mpr
    refine ⟨?_, hal, ?_⟩
    · intro he
      have hcol : p.1 = u := congrArg Prod.fst he
      have hs : p.2 = col p.1 * col u + p.2 := congrArg Prod.snd he
      subst u
      rcases hal with hadj | ⟨hi, _⟩
      · exact H.irrefl hadj
      · have hz : col p.1 * col p.1 = 0 := by linear_combination -hs
        exact (mul_ne_zero (nz hi p.1) (nz hi p.1)) hz
    · change p.2 + (col p.1 * col u + p.2) = col p.1 * col u
      rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]

theorem degree (col : X → F) (inner : Bool) (nz : inner = true → ∀ x, col x ≠ 0)
    (p : X × F) : (graph H col inner).degree p =
    H.degree p.1 + (if inner then 1 else 0) := by
  have hinj : Function.Injective (neighbor col p) := fun _ _ h => congrArg Prod.fst h
  rw [← card_neighborFinset_eq_degree, neighbors H col inner nz,
    Finset.card_image_of_injective _ hinj]
  cases inner <;> simp [columns, mem_neighborFinset, card_neighborFinset_eq_degree]

/-- The concrete affine base and all inserted labels, with only the
finite choice of columns and their smaller regular column graph as data. -/
theorem lift_and_insert (col : X ↪ F) (fresh : ∀ x, col x ≠ 1) (inner : Bool)
    (nz : inner = true → ∀ x, col x ≠ 0) (A : Finset X) (mate : X → X)
    (closed : ∀ x ∈ A, mate x ∈ A)
    (hp : ∀ x ∈ A, col (mate x) = W68BinarySwitch.partner (col x))
    (paired : ∀ x ∈ A, H.Adj x (mate x))
    (hdegree : ∀ x, H.degree x + (if inner then 1 else 0) = A.card)
    {r : ℕ} (labels : Fin r ↪ F) :
    Realized (Fintype.card X * Fintype.card F + r) A.card := by
  apply partial_column H (graph H col inner) col fresh A mate closed hp paired
    (contains H col inner) (embeds H col inner) _ labels
  intro p
  exact (degree H col inner nz p).trans (hdegree p.1)

#print axioms W68BinaryLift.contains
#print axioms W68BinaryLift.embeds
#print axioms W68BinaryLift.neighbors
#print axioms W68BinaryLift.degree
#print axioms W68BinaryLift.lift_and_insert

end W68BinaryLift
