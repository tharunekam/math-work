/-
SPDX-License-Identifier: Apache-2.0

All-universe adaptation of the vertex-partition proof in the accepted
Erdos591 submission, credited to @aliuyar1234. Exact upstream source:
lefttosolve2/open-math-agents at 618a8ba165fb9d0097808c5bf546444d1790f289,
proofs/Erdos591.erdos_591.lean. The original transfinite proof is retained;
natural-number rows are lifted to the carrier universe. The small-complement
corollary is an interface for the countable pinning construction.

These are vertex-coloring statements, not the unresolved edge-coloring
classification in Erdos592.
-/

import W19OrdinalCoreNarrow
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Prod.Lex
import Mathlib.Order.ULift
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Contrapose

namespace W19PrincipalPartition

open Ordinal Set
open scoped Classical

universe u

private theorem lexProductType {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] : typeLT (X ×ₗ Y) = (typeLT Y) * (typeLT X) := by
  let e : ((· < ·) : (X ×ₗ Y) → _ → Prop) ≃r Prod.Lex ((· < ·) : X → _ → Prop)
      ((· < ·) : Y → _ → Prop) := ⟨ofLex, Iff.rfl⟩
  rw [e.ordinalType_congr, type_prod_lex]

private theorem fit {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] (h : typeLT X ≤ typeLT Y) :
    ∃ f : X → Y, StrictMono f := by
  obtain ⟨f⟩ := type_le_iff'.mp h
  exact ⟨f, fun _ _ => f.map_rel_iff.mpr⟩

private theorem monoBound {X Y : Type u} [LinearOrder X] [WellFoundedLT X]
    [LinearOrder Y] [WellFoundedLT Y] {f : X → Y} (hf : StrictMono f) :
    typeLT X ≤ typeLT Y :=
  type_le_iff'.mpr ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

private theorem type_lifted_nat : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
  change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
  rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]

/-- Every two-coloring of an order containing omega to the power a has a
monochromatic suborder of that same prescribed type. -/
theorem vertexPartition (a : Ordinal.{u}) {X : Type u}
    [LinearOrder X] [WellFoundedLT X] (color : X → Bool)
    (h : ω ^ a ≤ typeLT X) : ∃ b, ω ^ a ≤ typeLT {x : X // color x = b} := by
  induction a using limitRecOn generalizing X with
  | zero =>
    have hx : Nonempty X := by
      apply (type_ne_zero_iff_nonempty (r := LT.lt)).mp
      intro he
      simp [he] at h
    obtain ⟨x⟩ := hx
    refine ⟨color x, ?_⟩
    rw [opow_zero, Order.one_le_iff_ne_zero, type_ne_zero_iff_nonempty]
    exact ⟨⟨x, rfl⟩⟩
  | add_one a ih =>
    let B := ((ω : Ordinal.{u}) ^ a).ToType
    have hB : typeLT B = ω ^ a := type_toType _
    have hprod : typeLT (ULift.{u} ℕ ×ₗ B) = ω ^ (a + 1) := by
      rw [lexProductType, hB, type_lifted_nat, opow_add_one]
    obtain ⟨e, he⟩ := fit (hprod.le.trans h)
    let col (n : ℕ) (x : B) := color (e (toLex (ULift.up n,x)))
    have row (n : ℕ) : ∃ b, ∃ f : B → {x : B // col n x = b}, StrictMono f := by
      obtain ⟨b, hb⟩ := ih (col n) hB.ge
      exact ⟨b, fit (hB.le.trans hb)⟩
    choose b rowEmbed hr using row
    obtain ⟨c, hcinf⟩ := Finite.exists_infinite_fiber b
    have hc : ({n | b n = c} : Set ℕ).Infinite := Set.infinite_coe_iff.mp hcinf
    let idx := Nat.nth (fun n => b n = c)
    have hi : StrictMono idx := Nat.nth_strictMono hc
    have hc' (n : ℕ) : b (idx n) = c := Nat.nth_mem_of_infinite hc n
    let f (p : ULift.{u} ℕ ×ₗ B) : {x : X // color x = c} :=
      ⟨e (toLex (ULift.up (idx (ofLex p).1.down),
        (rowEmbed (idx (ofLex p).1.down) (ofLex p).2).val)),
        ((rowEmbed _ _).property).trans (hc' _)⟩
    refine ⟨c, hprod.ge.trans (monoBound (f := f) ?_)⟩
    intro x y hxy
    apply he
    rw [Prod.Lex.lt_iff] at hxy ⊢
    rcases hxy with hlt | ⟨heq, hlt⟩
    · exact Or.inl (hi hlt)
    · apply Or.inr
      have hd : (ofLex x).1.down = (ofLex y).1.down := congrArg ULift.down heq
      refine ⟨congrArg (fun n => (ULift.up (idx n) : ULift.{u} ℕ)) hd, ?_⟩
      rw [hd]
      exact hr _ hlt
  | limit a ha ih =>
    let size (b : Bool) := typeLT {x : X // color x = b}
    by_contra! bad
    have hb : ∀ b, size b < ω ^ a := bad
    have hm := max_lt (hb false) (hb true)
    have norm := (isNormal_opow (a := (ω : Ordinal.{u})) one_lt_omega0).le_iff_forall_le
      (b := max (size false) (size true)) ha
    have small : ∃ d < a, max (size false) (size true) < ω ^ d := by
      by_contra! hn
      exact (not_le_of_gt hm) (norm.mpr hn)
    obtain ⟨d, hd, hs⟩ := small
    have hda : (ω : Ordinal.{u}) ^ d ≤ ω ^ a :=
      ((opow_lt_opow_iff_right one_lt_omega0).mpr hd).le
    obtain ⟨c, hc⟩ := ih d hd color (hda.trans h)
    have hc' : size c ≤ max (size false) (size true) := by cases c <;> simp
    exact (not_le_of_gt hs) (hc.trans hc')

/-- Removing a smaller suborder from an omega-power leaves the full type. -/
theorem type_compl_eq_of_small {a : Ordinal.{u}} {X : Type u}
    [LinearOrder X] [WellFoundedLT X]
    (hX : typeLT X = ω ^ a) (s : Set X) (hs : typeLT s < ω ^ a) :
    typeLT (sᶜ : Set X) = ω ^ a := by
  classical
  apply le_antisymm
  · exact (Ordinal.type_set_le (sᶜ : Set X)).trans hX.le
  · let col (x : X) : Bool := decide (x ∈ s)
    obtain ⟨b, hb⟩ := vertexPartition a col hX.ge
    cases b with
    | false =>
      have hset : {x : X | col x = false} = sᶜ := by
        ext x
        simp [col]
      change ω ^ a ≤ typeLT {x : X | col x = false} at hb
      rw [hset] at hb
      exact hb
    | true =>
      have hset : {x : X | col x = true} = s := by
        ext x
        simp [col]
      change ω ^ a ≤ typeLT {x : X | col x = true} at hb
      rw [hset] at hb
      exact False.elim ((not_le_of_gt hs) hb)

end W19PrincipalPartition
