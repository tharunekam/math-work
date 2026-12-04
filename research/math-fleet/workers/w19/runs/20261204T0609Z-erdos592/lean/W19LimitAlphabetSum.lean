/- SPDX-License-Identifier: Apache-2.0
The ordinal sum of a countable cofinal family of smaller ordinal powers
has precisely the limit power as its order type. The indexing sequence
may be in enumeration order rather than increasing order.
-/
import W19PrefixTree
import W19PinningSuccessor
namespace W19LimitAlphabetSum
open Ordinal Set Cardinal

theorem enumerate (r : Ordinal.{0}) (hr : 0<r) (hc : r.card ≤ ℵ₀) :
    ∃ s : ℕ → Ordinal.{0}, (∀ i, s i < r) ∧ ∀ b < r, ∃ i, s i=b := by
  have : Countable r.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using hc)
  have : Nonempty r.ToType := Ordinal.type_ne_zero_iff_nonempty.mp
    (by rw [Ordinal.type_toType]; exact hr.ne')
  obtain ⟨e,he⟩ := exists_surjective_nat r.ToType
  refine ⟨fun i => ((e i).toOrd).1,fun i => ((e i).toOrd).2,?_⟩
  intro b hb
  obtain ⟨i,hi⟩ := he (Ordinal.ToType.mk ⟨b,hb⟩)
  exact ⟨i,by change ((e i).toOrd).1=b; rw [hi]; simp [Ordinal.ToType.toOrd]⟩

def key {Z : ℕ → Type} (p : Σₗ i : ℕ, Z i) := (ofLex p).1

theorem fiber (Z : ℕ → Type) [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)] (i : ℕ) :
    typeLT {x : (Σₗ j : ℕ, Z j) | key x = i} = typeLT (Z i) := by
  let e : Z i ≃o {x : (Σₗ j : ℕ, Z j) | key x = i} :=
    { toFun := fun x => ⟨toLex ⟨i,x⟩,rfl⟩
      invFun := fun ⟨⟨j,x⟩,h⟩ => by change j=i at h; subst j; exact x
      left_inv := by intro x; rfl
      right_inv := by rintro ⟨⟨j,x⟩,h⟩; change j=i at h; subst j; rfl
      map_rel_iff' := by
        intro x y
        change toLex (⟨i,x⟩ : Sigma Z) ≤ toLex ⟨i,y⟩ ↔ x ≤ y
        constructor
        · intro h
          rcases Sigma.Lex.le_def.mp h with hl|⟨_,hy⟩
          · exact (lt_irrefl i hl).elim
          · exact hy
        · exact fun h => Sigma.Lex.le_def.mpr (Or.inr ⟨rfl,h⟩) }
  exact e.ordinalType_congr.symm

theorem cofinal_sum (Z : ℕ → Type) [∀ i,LinearOrder (Z i)] [∀ i,WellFoundedLT (Z i)]
    (a r : Ordinal.{0}) (ha : 1<a) (hr : Order.IsSuccLimit r)
    (pr : IsPrincipal (· + ·) (a^r)) (s : ℕ → Ordinal.{0})
    (small : ∀ i, s i<r) (cof : ∀ b<r, ∃ i, s i=b)
    (ty : ∀ i,typeLT (Z i)=a^(s i)) : typeLT (Σₗ i : ℕ, Z i) = a^r := by
  have ap : 0<a := lt_trans zero_lt_one ha
  apply le_antisymm
  · apply W19PinningSuccessor.type_le_of_monotone_small_fibers _ (Ordinal.opow_pos _ ap) pr key
    · intro x y h
      rcases Sigma.Lex.le_def.mp h with h|⟨h,_⟩
      · exact h.le
      · exact h.le
    · intro i
      rw [fiber,ty]
      exact (Ordinal.opow_lt_opow_iff_right ha).mpr (small i)
  · apply (Ordinal.opow_le_of_isSuccLimit ap.ne' hr).mpr
    intro b hb
    obtain ⟨i,rfl⟩ := cof _ hb
    rw [←ty,←fiber Z i]
    exact Ordinal.type_le_iff'.mpr ⟨(OrderEmbedding.subtype _).ltEmbedding⟩
end W19LimitAlphabetSum
