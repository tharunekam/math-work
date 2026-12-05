import FleetHelpers.BlowupDensity
import Mathlib.Data.Fintype.Option

namespace FleetHelpers.UniformityLift

open Finset Function

variable {V : Type*}

private theorem old_ne_new (s t : Finset V) :
    s.map Embedding.some ≠ insertNone t := by
  intro h
  have mem : (none : Option V) ∈ s.map Embedding.some := h.symm ▸ none_mem_insertNone
  obtain ⟨x,_,impossible⟩ := mem_map.mp mem
  cases impossible

variable [DecidableEq V]

/-- Put one family on the old vertices and use an independent family as the
link of the new vertex. -/
def apexFamily (A B : Finset (Finset V)) : Finset (Finset (Option V)) :=
  A.image (fun e => e.map Embedding.some) ∪ B.image (fun e => insertNone e)

theorem old_mem (A B : Finset (Finset V)) (s : Finset V) :
    s.map Embedding.some ∈ apexFamily A B ↔ s ∈ A := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact (map_injective _ eq) ▸ he
    · obtain ⟨e,_,eq⟩ := mem_image.mp h
      exact (old_ne_new s e eq.symm).elim
  · intro h
    exact mem_union_left _ (mem_image_of_mem _ h)

theorem linked_mem (A B : Finset (Finset V)) (s : Finset V) :
    insertNone s ∈ apexFamily A B ↔ s ∈ B := by
  constructor
  · intro h
    rcases mem_union.mp h with h | h
    · obtain ⟨e,_,eq⟩ := mem_image.mp h
      exact (old_ne_new e s eq).elim
    · obtain ⟨e,he,eq⟩ := mem_image.mp h
      exact (insertNone.injective eq) ▸ he
  · intro h
    exact mem_union_right _ (mem_image_of_mem _ h)

theorem card_apexFamily (A B : Finset (Finset V)) :
    (apexFamily A B).card = A.card + B.card := by
  unfold apexFamily
  rw [card_union_of_disjoint,card_image_of_injective _ (map_injective _),
    card_image_of_injective _ insertNone.injective]
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨s,_,hs⟩ := mem_image.mp hx
  obtain ⟨t,_,ht⟩ := mem_image.mp hy
  exact old_ne_new s t (hs.trans ht.symm)

theorem uniform {r : ℕ} {A B : Finset (Finset V)} (ha : A.IsUniform (r+1))
    (hb : B.IsUniform r) : (apexFamily A B).IsUniform (r+1) := by
  intro e he
  rcases mem_union.mp he with h | h
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    exact (card_map _).trans (ha s hs)
  · obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    rw [card_insertNone,hb s hs]

/-- A clique avoiding the new vertex lies in the old family. A clique using
it gives a one-smaller clique in its link. -/
theorem clique_free {r k : ℕ} {A B : Finset (Finset V)}
    (ha : ¬ A.ContainsCompleteHypergraph (r+1) (k+1))
    (hb : ¬ B.ContainsCompleteHypergraph r k) :
    ¬ (apexFamily A B).ContainsCompleteHypergraph (r+1) (k+1) := by
  rintro ⟨S,size,complete⟩
  by_cases apex : none ∈ S
  · apply hb
    refine ⟨S.eraseNone,(card_eraseNone_of_mem apex).trans (by omega),?_⟩
    intro e he
    obtain ⟨subset,card⟩ := mem_powersetCard.mp he
    apply (linked_mem A B e).mp
    apply complete (mem_powersetCard.mpr ⟨?_,by rw [card_insertNone,card]⟩)
    intro x hx
    cases x with
    | none => exact apex
    | some i => exact mem_eraseNone.mp (subset (some_mem_insertNone.mp hx))
  · apply ha
    refine ⟨S.eraseNone,(card_eraseNone_of_not_mem apex).trans size,?_⟩
    intro e he
    obtain ⟨subset,card⟩ := mem_powersetCard.mp he
    apply (old_mem A B e).mp
    apply complete (mem_powersetCard.mpr ⟨?_,by simpa only [card_map] using card⟩)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_eraseNone.mp (subset hi)

/-- Exact one-apex inequality for the registered extremal numbers. -/
theorem extremal_succ (n : ℕ) {r k : ℕ} (hrk : r ≤ k) :
    Hypergraph.cliqueExtremalNumber n (r+1) (k+1) + Hypergraph.cliqueExtremalNumber n r k ≤
      Hypergraph.cliqueExtremalNumber (n+1) (r+1) (k+1) := by
  obtain ⟨A,ua,fa,ca⟩ := exists_cliqueExtremalNumber_family n (Nat.succ_le_succ hrk)
  obtain ⟨B,ub,fb,cb⟩ := exists_cliqueExtremalNumber_family n hrk
  let e : Option (Fin n) ≃ Fin (n+1) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  have h := Blowup.card_le_extremal_of_equiv e (apexFamily A B) (uniform ua ub) (clique_free fa fb)
  simpa only [card_apexFamily,ca,cb] using h

#print axioms extremal_succ
end FleetHelpers.UniformityLift
