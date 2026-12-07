import W868Draft.OnlineHistories
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
The history amalgamation and fixed-play implication already appear in upstream
`OMA.R_Erdos595_erdos_595_R3` (`history_amalgamation`, `fixed_play`).
This module bounds the *legal* histories by cardinalities of initial segments,
so that the fixed play can be put on the original horizon itself.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

namespace W868.OnlineHistories
open SimpleGraph W868.TracePrecolouring
universe u
variable {I : Type u} [LinearOrder I]

def localEdges (i : I) (G : SimpleGraph I) : Set (Set.Iic i × Set.Iic i) :=
  {p | G.Adj p.1.val p.2.val}

theorem stage_pair_embedding (code : (i : I) → Set (Set.Iic i × Set.Iic i) ↪ I) :
    Nonempty (Stage I ↪ (I × I)) := by
  let f (s : Stage I) := (s.last, code s.last (localEdges s.last s.graph))
  refine ⟨⟨f,?_⟩⟩
  rintro ⟨i,G,free,fixed⟩ ⟨j,H,free',fixed'⟩ eq
  have ij : i = j := congrArg Prod.fst eq
  subst j
  have localEq : localEdges i G = localEdges i H := (code i).injective (congrArg Prod.snd eq)
  apply Stage.ext rfl
  ext x y
  constructor
  · intro h
    have bound : (initialGraph G i).Adj x y := by rwa [fixed]
    have le := Set.ext_iff.mp localEq (⟨x,bound.2.1⟩,⟨y,bound.2.2⟩)
    exact le.mp h
  · intro h
    have bound : (initialGraph H i).Adj x y := by rwa [fixed']
    have le := Set.ext_iff.mp localEq (⟨x,bound.2.1⟩,⟨y,bound.2.2⟩)
    exact le.mpr h

/-- At this cardinal closure scale the entire history graph fits the original
horizon. No regularity assumption on its cardinal is needed. -/
theorem stage_fits [Infinite I]
    (initial : ∀ i : I, Cardinal.mk (Set.Iic i) < Cardinal.mk I)
    (closed : ∀ k : Cardinal.{u}, k < Cardinal.mk I → 2 ^ k ≤ Cardinal.mk I) :
    Nonempty (Stage I ↪ I) := by
  classical
  have inf : Cardinal.aleph0 ≤ Cardinal.mk I := by simp
  have part (i : I) : Nonempty (Set (Set.Iic i × Set.Iic i) ↪ I) := by
    apply (Cardinal.le_def _ _).mp
    have h := closed _ (Cardinal.mul_lt_of_lt inf (initial i) (initial i))
    simpa using h
  obtain ⟨p : Stage I ↪ I × I⟩ := stage_pair_embedding (fun i => (part i).some)
  have pair : Nonempty ((I × I) ↪ I) := (Cardinal.le_def _ _).mp (by
    simpa using Cardinal.mul_le_of_le inf (le_rfl : Cardinal.mk I ≤ _) le_rfl)
  exact ⟨p.trans pair.some⟩

/-- Either a uniform Painter exists or Builder may precommit to a single
K4-free play on this very index, whenever the history graph fits. -/
theorem fixed_play_or_rule [Nonempty I] (fit : Nonempty (Stage I ↪ I)) :
    (∃ G : SimpleGraph I, G.CliqueFree 4 ∧ ¬ Covered G) ∨
    ∃ rule : Stage I → I → ℕ, Wins rule := by
  classical
  by_cases w : ∃ rule : Stage I → I → ℕ, Wins rule
  · exact Or.inr w
  · left
    obtain ⟨e⟩ := fit
    have botFree : (⊥ : SimpleGraph I).CliqueFree 4 := by simp
    let : Nonempty (Stage I) := ⟨point ⊥ botFree (Classical.choice inferInstance)⟩
    let G := (host I).map e
    have free : G.CliqueFree 4 := by
      change ((host I).map e).CliqueFree 4
      simpa using (host_free (I := I))
    refine ⟨G,free,?_⟩
    rintro ⟨col,hc⟩
    apply w
    apply covered_iff_winning_rule.mp
    let emb := SimpleGraph.Embedding.map e (host I)
    exact ⟨fun u v => col (emb u) (emb v),fun u v => hc.sym _ _,
      fun a b d n ab ad bd x y z => hc.noTri _ _ _ n
        (emb.toHom.map_rel ab) (emb.toHom.map_rel ad) (emb.toHom.map_rel bd) x y z⟩

theorem fixed_bad_iff_no_rule [Nonempty I] (fit : Nonempty (Stage I ↪ I)) :
    (∃ G : SimpleGraph I, G.CliqueFree 4 ∧ ¬ Covered G) ↔
    ¬ ∃ rule : Stage I → I → ℕ, Wins rule := by
  constructor
  · rintro ⟨G,hG,bad⟩ ⟨r,win⟩
    exact bad ⟨_,win G hG⟩
  · intro no
    exact (fixed_play_or_rule fit).resolve_right no

theorem determinacy_at_closed_horizon [Infinite I]
    (initial : ∀ i : I, Cardinal.mk (Set.Iic i) < Cardinal.mk I)
    (closed : ∀ k : Cardinal.{u}, k < Cardinal.mk I → 2 ^ k ≤ Cardinal.mk I) :
    (∃ G : SimpleGraph I, G.CliqueFree 4 ∧ ¬ Covered G) ∨
    ∃ rule : Stage I → I → ℕ, Wins rule :=
  fixed_play_or_rule (stage_fits initial closed)

#print axioms W868.OnlineHistories.stage_pair_embedding
#print axioms W868.OnlineHistories.stage_fits
#print axioms W868.OnlineHistories.fixed_play_or_rule
#print axioms W868.OnlineHistories.fixed_bad_iff_no_rule
#print axioms W868.OnlineHistories.determinacy_at_closed_horizon
end W868.OnlineHistories
