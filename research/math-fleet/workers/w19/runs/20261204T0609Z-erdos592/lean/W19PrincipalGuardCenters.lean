/- SPDX-License-Identifier: Apache-2.0 -/
import W19FiniteGuardGrid
import W19PrincipalCodegrees

/-! Hereditary finite-tuple laws on a countable double omega power and
the separated sequence of tuples used in the successor step. -/
namespace W19PrincipalGuardCenters
open Ordinal Set W19FiniteGuardGrid

def LawAt (α : Ordinal.{0}) (k : ℕ) : Prop :=
  ∀ {W : Type} [LinearOrder W] [WellFoundedLT W] (g : SimpleGraph W) (S : Set W),
    α ≤ typeLT S → (∀ I ⊆ S, g.IsIndepSet I → typeLT I ≠ α) →
    ∀ a < α, Rich g S k a

theorem transfer {V : Type} [LinearOrder V] [WellFoundedLT V] (k : ℕ)
    (core : ∀ g : SimpleGraph V, (∀ I : Set V, g.IsIndepSet I → typeLT I ≠ typeLT V) →
      ∀ a < typeLT V, Rich g univ k a) : LawAt (typeLT V) k := by
  intro W _ _ g S room no a ha
  obtain ⟨f⟩ := type_le_iff'.mp room
  let into : V ↪o S := OrderEmbedding.ofStrictMono f (fun _ _ h => f.map_rel_iff.mpr h)
  let e : V ↪o W := into.trans (OrderEmbedding.subtype (· ∈ S))
  let graph := g.comap e
  have noPull (J : Set V) (ind : graph.IsIndepSet J) : typeLT J ≠ typeLT V := by
    obtain ⟨hi,ht⟩ := W19OrdinalCoreNarrow.independent_image_of_comap e g ind
    intro eq
    apply no (e '' J) _ hi (ht.trans eq)
    rintro _ ⟨x,_,rfl⟩
    exact (into x).property
  obtain ⟨c,_,large⟩ := core graph noPull a ha
  let d := c.trans e.toEmbedding
  let embed (v : common graph univ c) : common g S d := ⟨e v.val,(into v.val).property,
    fun t => v.property.2 t⟩
  exact ⟨d,fun t => (into (c t)).property,
    large.trans_le (W19NeighborhoodPruning.monoBound embed (fun _ _ h => e.strictMono h))⟩

theorem zero (α : Ordinal.{0}) : LawAt α 0 := by
  intro V _ _ g S room _ a ha
  let c : Fin 0 ↪ V := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
  let emb (v : S) : common g S c := ⟨v.val,v.property,fun t => t.elim0⟩
  exact ⟨c,fun t => t.elim0,ha.trans_le (room.trans (W19NeighborhoodPruning.monoBound emb
    (fun _ _ h => h)))⟩

theorem separated {V : Type} [LinearOrder V] [WellFoundedLT V] [Nonempty V]
    {a : Ordinal.{0}} (hV : typeLT V = ω^a) [NoMaxOrder V] (k : ℕ) (previous : LawAt (typeLT V) k)
    (g : SimpleGraph V) (noFull : ∀ I : Set V, g.IsIndepSet I → typeLT I ≠ typeLT V)
    (need : ℕ → Ordinal.{0}) (fits : ∀ i, need i < typeLT V) :
    ∃ c : ℕ → Fin k ↪ V, (∀ t, StrictMono (fun i => c i t)) ∧
      ∀ i, need i ≤ typeLT (common g univ (c i)) := by
  classical
  have total : typeLT (univ : Set V) = ω^a := (OrderIso.Set.univ (α := V)).ordinalType_congr.trans hV
  have pick (i : ℕ) (z : V) :
      ∃ c : Fin k ↪ V, (∀ t, z < c t) ∧ need i ≤ typeLT (common g univ c) := by
    let S := (univ : Set V) \ Set.Iic z
    have full : typeLT S = ω^a := W19NeighborhoodPruning.delete_small hV _ total _
      ((W19NeighborhoodPruning.bounded_prefix_small z).trans_eq hV)
    obtain ⟨c,after,large⟩ := previous g S (hV.le.trans_eq full.symm) (fun I _ => noFull I) _ (fits i)
    let incl (v : common g S c) : common g univ c := ⟨v.val,mem_univ _,v.property.2⟩
    exact ⟨c,fun t => lt_of_not_ge (after t).2,large.le.trans
      (W19NeighborhoodPruning.monoBound incl (fun _ _ h => h))⟩
  choose chooseGuard after cap using pick
  have top (i : ℕ) (z : V) : ∃ b, ∀ t, chooseGuard i z t ≤ b := by
    obtain ⟨b,hb⟩ := (Set.finite_range (chooseGuard i z)).bddAbove
    exact ⟨b,fun t => hb (mem_range_self t)⟩
  choose bound high using top
  let cuts : ℕ → V := Nat.rec (Classical.choice ‹Nonempty V›) bound
  let c (i : ℕ) := chooseGuard i (cuts i)
  refine ⟨c,?_,fun i => cap i (cuts i)⟩
  intro t
  exact strictMono_nat_of_lt_succ (fun i => (high i (cuts i) t).trans_lt (after (i+1) (cuts (i+1)) t))
end W19PrincipalGuardCenters
