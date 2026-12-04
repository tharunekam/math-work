/-
SPDX-License-Identifier: Apache-2.0

The finite tuple type computation and Word carrier/rank/order are retained
from @aliuyar1234, accepted OMA Erdos591.erdos_591, immutable commit
618a8ba165fb9d0097808c5bf546444d1790f289, source lines 378–467.
The actual-subset/slice adapters and bounded branching below are new.
-/
import W19NaturalFreedom
namespace W19ShortlexFreedom
open Ordinal Set W19BoundedFreedom

theorem tupleType (X : Type) [LinearOrder X] [WellFoundedLT X] (n : ℕ) :
    typeLT (Tuple X n) = (typeLT X) ^ n := by
  induction n with
  | zero => exact (type_eq_one_of_unique (α := PUnit.{1}) (· < ·)).trans (pow_zero _).symm
  | succ n ih =>
    let e : ((· < ·) : (X ×ₗ Tuple X n) → _ → Prop) ≃r
        Prod.Lex ((· < ·) : X → _ → Prop) ((· < ·) : Tuple X n → _ → Prop) := ⟨ofLex, Iff.rfl⟩
    change typeLT (X ×ₗ Tuple X n) = _
    rw [e.ordinalType_congr, type_prod_lex]
    change (typeLT (Tuple X n)) * (typeLT X) = _
    rw [ih, pow_succ]

structure Word (X : Type) where
  len : ℕ
  letters : Tuple X len

namespace Word
variable {X : Type} [LinearOrder X] [WellFoundedLT X]

-- The extra leading digit 1 separates words of different lengths.
noncomputable def rank (w : Word X) : Ordinal.{0} :=
  (typeLT X) ^ w.len + typein (α := Tuple X w.len) LT.lt w.letters

private theorem belowNext (hb : 2 ≤ typeLT X) (w : Word X) :
    w.rank < (typeLT X) ^ (w.len+1) := by
  have h := typein_lt_type (α := Tuple X w.len) LT.lt w.letters
  change _ < typeLT (Tuple X w.len) at h
  rw [tupleType] at h
  calc w.rank < (typeLT X) ^ w.len + (typeLT X) ^ w.len := add_lt_add_right h _
    _ = (typeLT X) ^ w.len * 2 := by rw [show (2 : Ordinal) = 1 + 1 by norm_num, mul_add_one, mul_one]
    _ ≤ (typeLT X) ^ (w.len+1) := by rw [pow_succ]; exact mul_le_mul_right hb _

private theorem lenRank (hb : 2 ≤ typeLT X) {u v : Word X} (h : u.len < v.len) :
    u.rank < v.rank := by
  refine (belowNext hb u).trans_le ((?_: (typeLT X) ^ (u.len+1) ≤ (typeLT X) ^ v.len).trans le_self_add)
  rw [← opow_natCast, ← opow_natCast]
  exact opow_le_opow_right (zero_lt_two.trans_le hb) (Nat.cast_le.mpr h)

private theorem rankInj (hb : 2 ≤ typeLT X) : Function.Injective (rank (X := X)) := by
  rintro ⟨n,x⟩ ⟨m,y⟩ h
  obtain hlt | rfl | hgt := lt_trichotomy n m
  · exact ((lenRank hb (u := ⟨n,x⟩) (v := ⟨m,y⟩) hlt).ne h).elim
  · unfold rank at h
    have hi : x = y := (typein_inj (α := Tuple X n) LT.lt).mp (add_left_cancel h)
    cases hi
    rfl
  · exact ((lenRank hb (u := ⟨m,y⟩) (v := ⟨n,x⟩) hgt).ne h.symm).elim

noncomputable instance wordOrder [Fact (2 ≤ typeLT X)] : LinearOrder (Word X) :=
  LinearOrder.lift' rank (rankInj Fact.out)

instance wordWF [Fact (2 ≤ typeLT X)] : WellFoundedLT (Word X) :=
  ⟨InvImage.wf rank wellFounded_lt⟩

theorem lt_iff [Fact (2 ≤ typeLT X)] (u v : Word X) :
    u < v ↔ u.len < v.len ∨ ∃ h : u.len = v.len, h ▸ u.letters < v.letters := by
  rcases u with ⟨n,x⟩
  rcases v with ⟨m,y⟩
  obtain h | rfl | h := lt_trichotomy n m
  · exact iff_of_true (lenRank Fact.out h) (Or.inl h)
  · change (typeLT X) ^ n + typein (α := Tuple X n) LT.lt x < (typeLT X) ^ n + typein (α := Tuple X n) LT.lt y ↔ _
    rw [add_lt_add_iff_left, typein_lt_typein]
    constructor
    · exact fun h => Or.inr ⟨rfl,h⟩
    · rintro (h | ⟨_,h⟩)
      · exact (lt_irrefl n h).elim
      · exact h
  · exact iff_of_false (not_lt_of_ge (lenRank Fact.out (u := ⟨m,y⟩) (v := ⟨n,x⟩) h).le)
      (by rintro (hl | ⟨he, _⟩); exact h.not_gt hl; exact h.ne he.symm)

theorem orderType [Fact (2 ≤ typeLT X)] : typeLT (Word X) = (typeLT X) ^ (ω : Ordinal) := by
  have hb : 1 < typeLT X := one_lt_two.trans_le Fact.out
  apply le_antisymm
  · let f (w : Word X) : ((typeLT X) ^ (ω : Ordinal)).ToType :=
      ToType.mk ⟨w.rank, (belowNext Fact.out w).trans (by
        rw [← opow_natCast]
        exact (opow_lt_opow_iff_right hb).mpr (natCast_lt_omega0 _))⟩
    have hf : StrictMono f := fun _ _ h => ToType.mk.strictMono h
    have hle := (RelEmbedding.ofMonotone f hf).ordinal_type_le
    simpa only [type_toType] using hle
  -- Every level embeds back, and their order types converge to the upper bound.
  · rw [(isNormal_opow hb).le_iff_forall_le isSuccLimit_omega0]
    intro d hd
    obtain ⟨n,rfl⟩ := lt_omega0.mp hd
    let f (x : Tuple X n) : Word X := ⟨n,x⟩
    have hf : StrictMono f := fun _ _ h => (lt_iff _ _).mpr (Or.inr ⟨rfl,h⟩)
    rw [opow_natCast, ← tupleType]
    exact (RelEmbedding.ofMonotone f hf).ordinal_type_le

end Word

namespace Word
variable {A : Type} [LinearOrder A] [WellFoundedLT A]

/-- Exact membership in one length fiber of an arbitrary family of words. -/
def slice (S : Set (Word A)) (n : ℕ) : Set (Tuple A n) := {t | (⟨n,t⟩ : Word A) ∈ S}

def view {S : Set (Word A)} {n : ℕ} (w : {w : S | w.1.len = n}) : slice S n := by
  rcases w with ⟨⟨⟨m,t⟩,ht⟩,he⟩
  change m = n at he
  subst m
  exact ⟨t,ht⟩

theorem view_strict [Fact (2 ≤ typeLT A)] {S : Set (Word A)} {n : ℕ} :
    StrictMono (view (S := S) (n := n)) := by
  rintro ⟨⟨⟨m,t⟩,ht⟩,hm⟩ ⟨⟨⟨j,u⟩,hu⟩,hj⟩ h
  change m = n at hm
  change j = n at hj
  subst m
  subst j
  change t < u
  change (Word.mk n t) < Word.mk n u at h
  rcases (Word.lt_iff _ _).mp h with h | ⟨_,h⟩
  · exact (lt_irrefl _ h).elim
  · exact h

theorem view_type_le [Fact (2 ≤ typeLT A)] (S : Set (Word A)) (n : ℕ) :
    typeLT {w : S | w.1.len = n} ≤ typeLT (slice S n) :=
  (RelEmbedding.ofMonotone view view_strict).ordinal_type_le

theorem len_monotone [Fact (2 ≤ typeLT A)] (S : Set (Word A)) :
    Monotone (fun w : S => w.1.len) := by
  intro x y h
  rcases lt_or_eq_of_le h with h | rfl
  · rcases (Word.lt_iff x.1 y.1).mp h with h | ⟨he,_⟩
    · exact h.le
    · exact he.le
  · exact le_rfl

/-- For a genuine length-first word family, all abstract length-fiber
comparison premises of the bounded extraction are discharged. -/
theorem bounded_freedom [Fact (2 ≤ typeLT A)] (a b : Ordinal.{0})
    (hA : typeLT A = ω ^ a) (hα : 1 < ω ^ a) (hβ : 1 < ω ^ b)
    (hβα : ω ^ b < ω ^ a) (hmul : IsPrincipal (· * ·) (ω ^ a))
    (S : Set (Word A)) (k : ℕ) (hlarge : (ω ^ a) ^ (k+1) < typeLT S) :
    ∃ n, Free (ω ^ b) n (k+1) (slice S n) :=
  exists_free_slice a b hA hα hβ hβα hmul _ (len_monotone S) (slice S) (view_type_le S) k hlarge

theorem bounded_freedom_of_full [Fact (2 ≤ typeLT A)] (a b : Ordinal.{0})
    (hA : typeLT A = ω ^ a) (hα : 1 < ω ^ a) (hβ : 1 < ω ^ b)
    (hβα : ω ^ b < ω ^ a) (hmul : IsPrincipal (· * ·) (ω ^ a))
    (S : Set (Word A)) (hS : typeLT S = typeLT (Word A)) (k : ℕ) :
    ∃ n, Free (ω ^ b) n (k+1) (slice S n) := by
  apply bounded_freedom a b hA hα hβ hβα hmul S k
  rw [hS,orderType,hA,← Ordinal.opow_natCast]
  exact (Ordinal.opow_lt_opow_iff_right hα).mpr (Ordinal.natCast_lt_omega0 _)

instance natFact : Fact (2 ≤ typeLT ℕ) := ⟨by rw [Ordinal.type_nat_lt]; exact (Ordinal.natCast_lt_omega0 2).le⟩

theorem natural_freedom (S : Set (Word ℕ)) (k : ℕ)
    (hlarge : (ω : Ordinal.{0}) ^ ((k+1 : ℕ) : Ordinal.{0}) < typeLT S) :
    ∃ n, Free ω n (k+1) (slice S n) :=
  W19NaturalFreedom.exists_nat_free_slice _ (len_monotone S) (slice S) (view_type_le S) k hlarge

theorem natural_freedom_of_full (S : Set (Word ℕ)) (hS : typeLT S = typeLT (Word ℕ)) (k : ℕ) :
    ∃ n, Free ω n (k+1) (slice S n) := by
  apply natural_freedom S k
  rw [hS,orderType,Ordinal.type_nat_lt]
  exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr (Ordinal.natCast_lt_omega0 _)

end Word
end W19ShortlexFreedom
