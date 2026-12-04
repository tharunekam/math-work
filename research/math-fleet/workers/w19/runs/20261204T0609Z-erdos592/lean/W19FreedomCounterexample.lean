/-
SPDX-License-Identifier: Apache-2.0

A counterexample to the unrestricted strict ordinal-sum estimate in the
archived TeX of Schipperus, Countable partition ordinals, Negative Results,
lines 2205–2208 (source SHA in FREEDOM_LEMMA_REVIEW.md). This module
concerns that auxiliary estimate only, not the published partition theorem.
-/
import W19PinningSuccessor
import W19PinningLimit

namespace W19FreedomCounterexample

open Ordinal Set

noncomputable section

abbrev alpha : Ordinal.{0} := ω ^ (ω : Ordinal.{0})
abbrev width (n : ℕ) : Ordinal.{0} := ω ^ (n : Ordinal.{0})

theorem width_lt_alpha (n : ℕ) : width n < alpha :=
  (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).2 (Ordinal.natCast_lt_omega0 n)

abbrev A := alpha.ToType
abbrev Row := {p : ℕ ×ₗ A // (ofLex p).2.toOrd.1 < width (ofLex p).1}

def rowKey (r : Row) : ℕ := (ofLex r.1).1

theorem rowKey_monotone : Monotone rowKey := by
  intro x y h
  rcases lt_or_eq_of_le h with h | rfl
  · change x.1 < y.1 at h
    rcases Prod.Lex.lt_iff.mp h with h | ⟨h, _⟩
    · exact h.le
    · exact h.le
  · exact le_rfl

/-- Relabeling one fixed first-coordinate fiber by its true ordinal value. -/
def rowFiberIso (n : ℕ) : {x : Row | rowKey x = n} ≃o (width n).ToType where
  toFun x := Ordinal.ToType.mk ⟨(ofLex x.1.1).2.toOrd.1, by
    have h : (ofLex x.1.1).2.toOrd.1 < width (rowKey x.1) := x.1.2
    have he : rowKey x.1 = n := x.2
    rwa [he] at h⟩
  invFun a := ⟨⟨toLex (n, Ordinal.ToType.mk (o := alpha) ⟨a.toOrd.1,
    (show a.toOrd.1 < width n from a.toOrd.2).trans (width_lt_alpha n)⟩), by
      simpa only [ofLex_toLex, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply] using
        (show a.toOrd.1 < width n from a.toOrd.2)⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨⟨m,a⟩,ha⟩,he⟩
    change m = n at he
    subst m
    apply Subtype.ext
    apply Subtype.ext
    change toLex (n, _) = toLex (n, a)
    congr 2
    apply (Ordinal.ToType.mk (o := alpha)).symm.injective
    apply Subtype.ext
    simp only [Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
    rfl
  right_inv a := by
    apply Ordinal.ToType.mk.symm.injective
    apply Subtype.ext
    simp only [ofLex_toLex, Ordinal.ToType.toOrd, OrderIso.symm_apply_apply]
  map_rel_iff' := by
    rintro ⟨⟨⟨m,a⟩,ha⟩,he⟩ ⟨⟨⟨k,b⟩,hb⟩,hf⟩
    change m = n at he
    change k = n at hf
    subst m
    subst k
    change Ordinal.ToType.mk _ ≤ Ordinal.ToType.mk _ ↔ toLex (n,a) ≤ toLex (n,b)
    rw [OrderIso.le_iff_le, Prod.Lex.toLex_le_toLex]
    change a.toOrd.1 ≤ b.toOrd.1 ↔ n < n ∨ n = n ∧ a ≤ b
    constructor
    · intro hab
      exact Or.inr ⟨rfl, Ordinal.ToType.mk.symm.le_iff_le.mp hab⟩
    · rintro (h | ⟨_, hab⟩)
      · exact (lt_irrefl _ h).elim
      · exact Ordinal.ToType.mk.symm.monotone hab

theorem rowFiber_type (n : ℕ) : typeLT {x : Row | rowKey x = n} = width n :=
  (rowFiberIso n).ordinalType_congr.trans (Ordinal.type_toType _)

/-- The lexicographic ordinal sum of ωⁿ over n<ω is exactly ω^ω. -/
theorem row_type : typeLT Row = alpha := by
  apply le_antisymm
  · apply W19PinningSuccessor.type_le_of_monotone_small_fibers alpha
      (Ordinal.opow_pos _ Ordinal.omega0_pos) (Ordinal.isPrincipal_add_omega0_opow _) rowKey rowKey_monotone
    exact fun n => (rowFiber_type n).trans_lt (width_lt_alpha n)
  · apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero Ordinal.isSuccLimit_omega0).2
    intro b hb
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hb
    exact (rowFiber_type n).symm.le.trans (Ordinal.type_set_le _)

abbrev Index := A ×ₗ ℕ
abbrev Total := A ×ₗ Row

def key (v : Total) : Index := toLex ((ofLex v).1, rowKey (ofLex v).2)

theorem key_monotone : Monotone key := by
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change toLex (i,x) ≤ toLex (j,y) at h
  change toLex (i,rowKey x) ≤ toLex (j,rowKey y)
  rw [Prod.Lex.le_iff] at h ⊢
  exact h.imp id fun ⟨e,h⟩ => ⟨e,rowKey_monotone h⟩

/-- Each outer fiber is exactly its matching inner row fiber. -/
def fiberIso (i : A) (n : ℕ) : {x : Total | key x = toLex (i,n)} ≃o
    {x : Row | rowKey x = n} where
  toFun x := ⟨(ofLex x.1).2, congrArg (fun t : Index => (ofLex t).2) x.2⟩
  invFun x := ⟨toLex (i,x.1), by change toLex (i, rowKey x.1) = toLex (i,n); rw [x.2]⟩
  left_inv := by
    rintro ⟨⟨j,x⟩,h⟩
    have he : j = i := congrArg (fun t : Index => (ofLex t).1) h
    subst j
    rfl
  right_inv _ := rfl
  map_rel_iff' := by
    rintro ⟨⟨j,x⟩,h⟩ ⟨⟨k,y⟩,h'⟩
    have hj : j = i := congrArg (fun t : Index => (ofLex t).1) h
    have hk : k = i := congrArg (fun t : Index => (ofLex t).1) h'
    subst j
    subst k
    change x ≤ y ↔ toLex (i,x) ≤ toLex (i,y)
    simp [Prod.Lex.toLex_le_toLex]

theorem fiber_type (i : A) (n : ℕ) : typeLT {x : Total | key x = toLex (i,n)} = width n :=
  (fiberIso i n).ordinalType_congr.trans (rowFiber_type n)

theorem index_type : typeLT Index = alpha := by
  rw [W19PinningLimit.type_lexProduct, Ordinal.type_nat_lt, Ordinal.type_toType]
  change ω * ω ^ (ω : Ordinal.{0}) = _
  conv_lhs => lhs; rw [← Ordinal.opow_one ω]
  rw [← Ordinal.opow_add, Ordinal.one_add_omega0]

theorem total_type : typeLT Total = alpha ^ 2 := by
  rw [W19PinningLimit.type_lexProduct, row_type, Ordinal.type_toType, pow_two]

/-- A monotone decomposition into α-indexed convex fibers, every fiber
strictly smaller than α, whose full lexicographic order type is α². -/
theorem strict_sum_counterexample : typeLT Index = alpha ∧ Monotone key ∧
    (∀ i : Index, typeLT {x : Total | key x = i} < alpha) ∧
    typeLT Total = alpha ^ 2 := by
  refine ⟨index_type, key_monotone, ?_, total_type⟩
  rintro ⟨i,n⟩
  exact (fiber_type i n).trans_lt (width_lt_alpha n)

end
end W19FreedomCounterexample
