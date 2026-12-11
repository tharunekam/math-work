import Ray
import Mathlib.Data.Prod.Lex
import Mathlib.SetTheory.Cardinal.Pigeonhole

namespace OrdinalRay

open SimpleGraph Set

/-- Every leaf has at most one possible center. The guard chooses which branches to keep. -/
def guardedRowStars {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    SimpleGraph (I ×ₗ Option A) where
  Adj p q :=
    ((ofLex p).2 = none ∧ ∃ t, (ofLex q).2 = some t ∧ owner (ofLex q).1 t = (ofLex p).1 ∧ guard (ofLex p).1 (ofLex q).1) ∨
    ((ofLex q).2 = none ∧ ∃ t, (ofLex p).2 = some t ∧ owner (ofLex p).1 t = (ofLex q).1 ∧ guard (ofLex q).1 (ofLex p).1)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨noneAt,t,someAt,_,_⟩ | ⟨noneAt,t,someAt,_,_⟩ <;> cases noneAt.symm.trans someAt⟩

theorem guardedRowStars_rayless {I A : Type} (owner : I → A → I) (guard : I → I → Prop) :
    ¬ HasRay (guardedRowStars owner guard) := by
  let G := guardedRowStars owner guard
  have leaf {i : I} {n : A} {p : I ×ₗ Option A} (h : G.Adj (toLex (i,some n)) p) :
      p = toLex (owner i n,none) := by
    rcases h with ⟨bad,_⟩ | ⟨center,t,eq,tag,_⟩
    · cases bad
    · have ht : n = t := Option.some.inj eq
      subst t
      apply ofLex.injective
      exact Prod.ext tag.symm center
  rintro ⟨f,inj,edge⟩
  have center (k : ℕ) : (ofLex (f (k+1))).2 = none := by
    cases h : (ofLex (f (k+1))).2 with
    | none => rfl
    | some n =>
      have eq : f (k+1) = toLex ((ofLex (f (k+1))).1,some n) := by
        apply ofLex.injective
        exact Prod.ext rfl h
      have before := leaf (eq ▸ (edge k).symm)
      have after := leaf (eq ▸ edge (k+1))
      exact False.elim ((by omega : k ≠ k+2) (inj (before.trans after.symm)))
  have both := edge 1
  rcases both with ⟨_,t,h,_,_⟩ | ⟨_,t,h,_,_⟩
  · have no := (center 1).symm.trans h
    cases no
  · have no := (center 0).symm.trans h
    cases no

/-- Each owned address in a later row is eligible for its earlier row's star. -/
def earlierRowStars {I A : Type} [LinearOrder I] (owner : I → A → I) :
    SimpleGraph (I ×ₗ Option A) := guardedRowStars owner (· < ·)

theorem earlierRowStars_rayless {I A : Type} [LinearOrder I] (owner : I → A → I) :
    ¬ HasRay (earlierRowStars owner) := guardedRowStars_rayless owner (· < ·)

/-- A separate address for every predecessor suffices to realize all crossings. -/
theorem complete_interactions_of_predecessor_embeddings {I A : Type} [LinearOrder I]
    (encode : ∀ j : I, ∃ e : Set.Iio j → A, Function.Injective e) :
    ∃ G : SimpleGraph (I ×ₗ Option A), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
  classical
  choose e injective using encode
  let owner (j : I) (n : A) := if h : ∃ a : Set.Iio j, e j a = n then h.choose.val else j
  have hit {i j : I} (lt : i < j) : ∃ n : A, owner j n = i := by
    let a : Set.Iio j := ⟨i,lt⟩
    have h : ∃ b : Set.Iio j, e j b = e j a := ⟨a,rfl⟩
    refine ⟨e j a,?_⟩
    unfold owner
    split
    next h' => exact congrArg Subtype.val (injective j h'.choose_spec)
    next no => exact (no h).elim
  let G := earlierRowStars owner
  have joined (i j : I) (lt : i < j) : ∃ x y : Option A, G.Adj (toLex (i,x)) (toLex (j,y)) := by
    obtain ⟨n,hn⟩ := hit lt
    exact ⟨none,some n,Or.inl ⟨rfl,n,rfl,hn,lt⟩⟩
  refine ⟨G,earlierRowStars_rayless owner,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact joined i j lt
  · obtain ⟨x,y,h⟩ := joined j i gt
    exact ⟨y,x,h.symm⟩

/-- Countable predecessor sets suffice to build a rayless graph on countable rows. -/
theorem countable_row_complete_interactions {I : Type} [LinearOrder I]
    (small : ∀ i : I, Countable (Set.Iio i)) :
    ∃ G : SimpleGraph (I ×ₗ Option ℕ), ¬ HasRay G ∧
      ∀ i j : I, i ≠ j → ∃ x y : Option ℕ, G.Adj (toLex (i,x)) (toLex (j,y)) :=
  complete_interactions_of_predecessor_embeddings (fun j => (small j).exists_injective_nat)

end OrdinalRay

#print axioms OrdinalRay.guardedRowStars
#print axioms OrdinalRay.guardedRowStars_rayless
#print axioms OrdinalRay.earlierRowStars
#print axioms OrdinalRay.earlierRowStars_rayless
#print axioms OrdinalRay.complete_interactions_of_predecessor_embeddings
#print axioms OrdinalRay.countable_row_complete_interactions
