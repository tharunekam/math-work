/-
SPDX-License-Identifier: Apache-2.0

Ordinal estimates for bounded, below-alphabet branching in a shortlex
family. No extraction for the full alphabet is assumed. No ordinal
partition relation for pairs is concluded by this module.
-/
import W19PinningLimit
import W19PinningSuccessor

namespace W19FreedomBounds
open Ordinal Set
universe u

/-- A simultaneous restriction of the first-coordinate index set and of
the order type of each actual subset fiber. -/
theorem type_restricted_product_le {I A : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A]
    (S : Set (I ×ₗ A)) (J : Set I) (θ : Ordinal.{u})
    (hJ : ∀ x ∈ S, (ofLex x).1 ∈ J)
    (hf : ∀ i ∈ J, typeLT (W19PinningLimit.fiber S i) ≤ θ) :
    typeLT S ≤ θ * typeLT J := by
  classical
  have hfit (i : J) : ∃ f : W19PinningLimit.fiber S i.1 → θ.ToType, StrictMono f := by
    obtain ⟨f⟩ := Ordinal.type_le_iff'.mp ((hf i i.2).trans_eq (Ordinal.type_toType θ).symm)
    exact ⟨f, fun _ _ h => f.map_rel_iff.mpr h⟩
  choose e he using hfit
  let f : S → J ×ₗ θ.ToType := fun x =>
    toLex (⟨(ofLex x.1).1, hJ x.1 x.2⟩,
      e ⟨(ofLex x.1).1,hJ x.1 x.2⟩ ⟨(ofLex x.1).2,x.2⟩)
  have hm : StrictMono f := by
    rintro ⟨⟨i,a⟩,ha⟩ ⟨⟨j,b⟩,hb⟩ h
    change toLex (i,a) < toLex (j,b) at h
    change toLex ((⟨i,_⟩ : J), e ⟨i,_⟩ ⟨a,ha⟩) < toLex ((⟨j,_⟩ : J), e ⟨j,_⟩ ⟨b,hb⟩)
    rw [Prod.Lex.toLex_lt_toLex] at h ⊢
    rcases h with h | ⟨rfl,h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, he _ h⟩
  have h := Ordinal.type_le_iff'.mpr ⟨⟨⟨f,hm.injective⟩,hm.lt_iff_lt⟩⟩
  simpa only [W19PinningLimit.type_lexProduct,Ordinal.type_toType] using h

/-- Combining interleaved subsets uses vertex indivisibility at an omega
power; ordinal addition would only suffice for ordered cuts. -/
theorem type_lt_of_two_parts {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (P : V → Prop) (a : Ordinal.{u})
    (hyes : typeLT {x : V | x ∈ S ∧ P x} < ω ^ a)
    (hno : typeLT {x : V | x ∈ S ∧ ¬ P x} < ω ^ a) : typeLT S < ω ^ a := by
  classical
  by_contra! h
  let col : S → Bool := fun x => decide (P x.1)
  obtain ⟨b,hb⟩ := W19PrincipalPartition.vertexPartition a col h
  cases b with
  | false =>
    have he : {x : S | col x = false} = {x : S | ¬ P x.1} := by ext x; simp [col]
    change ω ^ a ≤ typeLT {x : S | col x = false} at hb
    rw [he, W19PinningLimit.type_subtype_filter S (fun x => ¬ P x)] at hb
    exact (not_le_of_gt hno) hb
  | true =>
    have he : {x : S | col x = true} = {x : S | P x.1} := by ext x; simp [col]
    change ω ^ a ≤ typeLT {x : S | col x = true} at hb
    rw [he, W19PinningLimit.type_subtype_filter S P] at hb
    exact (not_le_of_gt hyes) hb

def B (α β : Ordinal.{u}) (k n : ℕ) : Ordinal.{u} := α ^ k * β ^ (2*n+1)

theorem omegaPower_natPow (a : Ordinal.{u}) (n : ℕ) :
    (ω ^ a) ^ n = (ω : Ordinal.{u}) ^ (a * (n : Ordinal.{u})) := by
  rw [Ordinal.opow_mul,Ordinal.opow_natCast]

theorem B_is_omegaPower (a b : Ordinal.{u}) (k n : ℕ) :
    ∃ d : Ordinal.{u}, B (ω ^ a) (ω ^ b) k n = ω ^ d := by
  refine ⟨a * (k : Ordinal.{u}) + b * ((2*n+1 : ℕ) : Ordinal.{u}), ?_⟩
  rw [B, omegaPower_natPow, omegaPower_natPow, Ordinal.opow_add]

theorem natPow_lt_natPow {β : Ordinal.{u}} (hβ : 1 < β) {m n : ℕ} (hmn : m < n) :
    β ^ m < β ^ n := by
  rw [← Ordinal.opow_natCast, ← Ordinal.opow_natCast, Ordinal.opow_lt_opow_iff_right hβ]
  exact Nat.cast_lt.mpr hmn

theorem small_natPow {α β : Ordinal.{u}} (hα : 1 < α)
    (hpr : IsPrincipal (· * ·) α) (hβα : β < α) (n : ℕ) : β ^ n < α := by
  induction n with
  | zero => simpa only [pow_zero] using hα
  | succ n ih => simpa only [pow_succ] using hpr ih hβα

theorem B_above_base {α β : Ordinal.{u}} (hα : 0 < α) (hβ : 1 < β) (k n : ℕ) :
    α ^ k < B α β k n := by
  have h := natPow_lt_natPow hβ (by omega : 0 < 2*n+1)
  rw [pow_zero] at h
  simpa only [B,mul_one] using mul_lt_mul_of_pos_left h (pow_pos hα k)

theorem B_rich_lt {α β : Ordinal.{u}} (hα : 0 < α) (hβ : 1 < β) (k n : ℕ) :
    B α β k n * β < B α β k (n+1) := by
  rw [B,B,mul_assoc,← pow_succ]
  exact mul_lt_mul_of_pos_left (natPow_lt_natPow hβ (by omega)) (pow_pos hα k)

theorem B_absorb {α β : Ordinal.{u}} (hα : 1 < α) (hβ : 0 < β)
    (hpr : IsPrincipal (· * ·) α) (hβα : β < α) (k n : ℕ) :
    B α β k n * α = α ^ (k+1) := by
  rw [B,mul_assoc,Ordinal.isPrincipal_mul_iff_mul_left_eq.mp hpr _
    (pow_pos hβ _) (small_natPow hα hpr hβα _),pow_succ]

theorem B_below_next {α β : Ordinal.{u}} (hα : 1 < α)
    (hpr : IsPrincipal (· * ·) α) (hβα : β < α) (k n : ℕ) :
    B α β k n < α ^ (k+1) := by
  rw [B,pow_succ α k]
  exact mul_lt_mul_of_pos_left (small_natPow hα hpr hβα _) (pow_pos (zero_lt_one.trans hα) _)

end W19FreedomBounds
