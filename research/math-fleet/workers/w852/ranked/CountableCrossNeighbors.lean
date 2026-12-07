import WeightedRaylessRepresentatives
import CountableBucketCover
import Mathlib.Logic.Equiv.List

/-! A rayless graph with an uncountable left side and countable right side
has a full empty rectangle as soon as its left cross-neighborhoods are finite. -/

namespace OrdinalRay

open SimpleGraph Set Cardinal
open scoped Cardinal

/-- Classify left vertices by their actual neighbors on the countable side.
A full class can be used immediately. Otherwise, an infinite independent
subsequence of representatives can be inflated back into a full set. -/
theorem rectangle_from_countable_neighborhood_types {X : Type}
    (G : SimpleGraph (X ⊕ ℕ)) (rayless : ¬ HasRay G) (large : ℵ₀ < #X)
    (tag : X → ℕ) (same : ∀ x z, tag x = tag z → ∀ y,
      G.Adj (Sum.inl x) (Sum.inr y) ↔ G.Adj (Sum.inl z) (Sum.inr y))
    (finite : ∀ x : X, {y : ℕ | G.Adj (Sum.inl x) (Sum.inr y)}.Finite) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  let S (n : ℕ) : Set X := {x | tag x = n}
  have cover (x : X) : ∃ n, x ∈ S n := ⟨tag x, rfl⟩
  rcases full_piece_or_increasing_cover large S cover with full | sequence
  · obtain ⟨i, big⟩ := full
    have pos : 0 < #(S i) := lt_of_le_of_lt (show (0 : Cardinal) ≤ ℵ₀ from bot_le) (large.trans_le big)
    obtain ⟨z⟩ := Cardinal.mk_ne_zero_iff.mp pos.ne'
    let B := {y : ℕ | G.Adj (Sum.inl z.val) (Sum.inr y)}ᶜ
    exact ⟨S i, B, big, (finite z.val).infinite_compl, fun x hx y hy h =>
      hy ((same x z.val (Eq.trans (show tag x = i from hx) (show tag z.val = i from z.property).symm) y).mp h)⟩
  · obtain ⟨pick, occupied, _, cofinal⟩ := sequence
    let rep (n : ℕ) := (occupied n).choose
    have member (n : ℕ) : tag (rep n) = pick n := (occupied n).choose_spec
    let emb : ℕ ↪ X := ⟨rep, fun {i j} eq =>
      pick.injective ((member i).symm.trans ((congrArg tag eq).trans (member j)))⟩
    exact rectangle_from_weighted_representatives G rayless emb (Function.Embedding.refl ℕ)
      (fun n => S (pick n))
      (fun n x hx y => same x (rep n) (Eq.trans hx (member n).symm) y)
      (fun I hi => large_union_from_cofinal_bucket_sizes (fun n => S (pick n)) cofinal I hi)

/-- There are only countably many finite subsets of the right side. The
tag hypothesis above can therefore be discharged for every finite-neighborhood
rayless graph on an uncountable set and the natural numbers. -/
theorem rectangle_of_finite_left_cross_neighbors {X : Type}
    (G : SimpleGraph (X ⊕ ℕ)) (rayless : ¬ HasRay G) (large : ℵ₀ < #X)
    (finite : ∀ x : X, {y : ℕ | G.Adj (Sum.inl x) (Sum.inr y)}.Finite) :
    ∃ A : Set X, ∃ B : Set ℕ, #X ≤ #A ∧ B.Infinite ∧
      ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj (Sum.inl x) (Sum.inr y) := by
  classical
  obtain ⟨code, inj⟩ := Countable.exists_injective_nat (Finset ℕ)
  let neighbors (x : X) := (finite x).toFinset
  have mem (x : X) (y : ℕ) : y ∈ neighbors x ↔ G.Adj (Sum.inl x) (Sum.inr y) :=
    (finite x).mem_toFinset
  apply rectangle_from_countable_neighborhood_types G rayless large
    (fun x => code (neighbors x)) _ finite
  intro x z eq y
  have equal : neighbors x = neighbors z := inj eq
  calc
    G.Adj (Sum.inl x) (Sum.inr y) ↔ y ∈ neighbors x := (mem x y).symm
    _ ↔ y ∈ neighbors z := by rw [equal]
    _ ↔ G.Adj (Sum.inl z) (Sum.inr y) := mem z y

end OrdinalRay

#print axioms OrdinalRay.rectangle_from_countable_neighborhood_types
#print axioms OrdinalRay.rectangle_of_finite_left_cross_neighbors
