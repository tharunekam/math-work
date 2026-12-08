import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Finset.Card

/-! A coloring with fewer than thirteen colors supplies the matching witness
in the registered Erdős 19 full-support reduction for every subfamily. -/
namespace E19MatchingCertificate
open Finset

def HasWitness (L M : Finset (Finset (Fin 13))) : Prop :=
  ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k)
      (N : Fin k → Finset (Finset (Fin 13))),
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ (A : ↑(L.filter fun b => 3 ≤ b.card)) (e : Finset (Fin 13)),
      e ∈ N (c3 A) → Disjoint A.1 e) ∧
    (∀ v : Fin 13,
      k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
    ∀ B : Finset (Fin 13),
      B ⊆ Finset.univ.filter (fun v =>
        k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
      B.Nonempty →
      ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
        fun e => x ∈ e ∧ e ⊆ B).card ≤ 1

theorem of_coloring (L M : Finset (Finset (Fin 13))) (sub : M ⊆ L)
    {k : Nat} (small : k < 13) (color : L → Fin k)
    (proper : ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → color A ≠ color B) :
    HasWitness L M := by
  classical
  let large := L.filter (fun b => 3 ≤ b.card)
  let lift (b : large) : L := ⟨b.val,(Finset.mem_filter.mp b.property).1⟩
  let N (c : Fin k) := M.filter (fun e => e.card = 2 ∧ ∃ h : e ∈ L, color ⟨e,h⟩ = c)
  have residual (v : Fin 13) :
      (M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N = ∅ := by
    apply Finset.sdiff_eq_empty_iff_subset.mpr
    intro e he
    obtain ⟨hm,two,_⟩ := Finset.mem_filter.mp he
    have hl := sub hm
    exact Finset.mem_biUnion.mpr
      ⟨color ⟨e,hl⟩,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hm,two,hl,rfl⟩⟩
  have separate (a b : L) (ne : a.val ≠ b.val) (same : color a = color b) :
      Disjoint a.val b.val := by
    apply Finset.disjoint_left.mpr
    intro x ha hb
    exact proper a b (fun eq => ne (congrArg Subtype.val eq))
      ⟨x,Finset.mem_inter.mpr ⟨ha,hb⟩⟩ same
  refine ⟨k,fun b => color (lift b),N,?_,?_,?_,?_,?_⟩
  · intro a b ne meet
    exact proper (lift a) (lift b) (fun eq => ne (Subtype.ext (congrArg Subtype.val eq))) meet
  · intro c a ha b hb ne
    obtain ⟨_,_,hal,ca⟩ := Finset.mem_filter.mp ha
    obtain ⟨_,_,hbl,cb⟩ := Finset.mem_filter.mp hb
    exact separate ⟨a,hal⟩ ⟨b,hbl⟩ ne (ca.trans cb.symm)
  · intro a e he
    obtain ⟨_,two,hl,cEq⟩ := Finset.mem_filter.mp he
    have three := (Finset.mem_filter.mp a.property).2
    have ne : a.val ≠ e := by
      intro eq
      rw [eq,two] at three
      omega
    exact separate (lift a) ⟨e,hl⟩ ne cEq.symm
  · intro v
    simpa only [residual,Finset.card_empty,Nat.add_zero] using Nat.le_of_lt small
  · intro B tight inhabited
    obtain ⟨x,hx⟩ := inhabited
    have impossible := (Finset.mem_filter.mp (tight hx)).2
    rw [residual,Finset.card_empty,Nat.add_zero] at impossible
    omega

end E19MatchingCertificate
#print axioms E19MatchingCertificate.of_coloring
