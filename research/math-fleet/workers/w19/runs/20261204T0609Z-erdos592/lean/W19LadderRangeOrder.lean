/- SPDX-License-Identifier: Apache-2.0 -/
import W19SeparatedOrdinalLadder
import Mathlib.Data.Sum.Order
import Mathlib.Order.Hom.Set

namespace W19LadderRangeOrder
open Set Ordinal W19SeparatedOrdinalLadder W19InducedHalfGraph
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

theorem two_blocks (a b : ℕ→V) (ha : StrictMono a) (hb : StrictMono b)
    (sep : ∀ i j,a i<b j) : typeLT (range a ∪ range b : Set V)=ω+ω := by
  let f : ℕ ⊕ₗ ℕ → V := fun s=>Sum.elim a b (ofLex s)
  have mono : StrictMono f := by
    rintro (i|i) (j|j) lt
    · exact ha (Sum.Lex.inl_lt_inl_iff.mp lt)
    · exact sep i j
    · exact (Sum.Lex.not_inr_lt_inl lt).elim
    · exact hb (Sum.Lex.inr_lt_inr_iff.mp lt)
  have sets : range f=range a ∪ range b := by
    ext v
    constructor
    · rintro ⟨(i|i),rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨toLex (Sum.inl i),rfl⟩
      · exact ⟨toLex (Sum.inr i),rfl⟩
  rw [←sets]
  let _ : IsWellOrder (ℕ ⊕ₗ ℕ) (·<·) :=
    (Sum.Lex.toLexRelIsoLT (α:=ℕ) (β:=ℕ)).symm.toRelEmbedding.isWellOrder
  have dom : typeLT (ℕ ⊕ₗ ℕ)=ω+ω := by
    change typeLT ℕ + typeLT ℕ = _
    rw [type_nat_lt]
  have eq := (StrictMono.orderIso f mono).toRelIsoLT.ordinal_lift_type_eq
  simpa only [Ordinal.lift_uzero,dom,Ordinal.lift_add,Ordinal.lift_omega0] using eq.symm

theorem range_type {G : SimpleGraph V} (e : ladder ↪g G) (h : Ordered e) :
    typeLT (range e)=ω+ω := by
  let a (i : ℕ) := e (.inl i)
  let b (i : ℕ) := e (.inr i)
  have sets : range e=range a ∪ range b := by
    ext v
    constructor
    · rintro ⟨(i|i),rfl⟩
      · exact Or.inl ⟨i,rfl⟩
      · exact Or.inr ⟨i,rfl⟩
    · rintro (⟨i,rfl⟩|⟨i,rfl⟩)
      · exact ⟨.inl i,rfl⟩
      · exact ⟨.inr i,rfl⟩
  rw [sets]
  rcases h with ⟨ha,hb,sep|sep⟩
  · exact two_blocks a b ha hb sep
  · rw [Set.union_comm]
    exact two_blocks b a hb ha (fun i j=>sep j i)

end W19LadderRangeOrder
