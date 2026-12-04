/-
SPDX-License-Identifier: Apache-2.0

A constructive pinning lemma for countable additively indecomposable
ordinals above omega. This is the part of Specker's pinning lemma needed
in Galvin--Larson, Pinning countable ordinals, Lemma 4 (printed p358).
The proof here is written independently: a countable cofinal interval
partition, injective enumeration within each fiber, and an explicit
lexicographic embedding of the image of every full-type subset.

This proves actual pinning-map existence to omega squared. It does not
yet construct the successor-product pinning or the full ClassB theorem.
The ordered-cut estimate follows the elementary splitting construction
also used in the accepted OMA Specker negative proof, whose exact source
and Apache-2.0 license are retained in known-region-reference/.
-/

import W19PinningTransfer
import W19OrdinalFrontier
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Prod.Lex
import Mathlib.Order.ULift
import Mathlib.Tactic.SplitIfs

namespace W19PinningSquare

open Cardinal Ordinal Set W19PinningTransfer

universe u

/-- A monotone natural-valued rank with finite fibers gives order type
at most omega. No assumption about the cardinality alone is substituted
for this order-type conclusion. -/
theorem type_le_omega_of_monotone_finite_fibers {V : Type u}
    [LinearOrder V] [WellFoundedLT V] (key : V → ℕ)
    (hm : Monotone key) (hf : ∀ n, {x : V | key x = n}.Finite) :
    typeLT V ≤ ω := by
  classical
  have hfin (x : V) : (Iio x).Finite := by
    apply ((Set.finite_le_nat (key x)).biUnion (fun n _ => hf n)).subset
    intro y hy
    exact Set.mem_iUnion.mpr ⟨key y,
      Set.mem_iUnion.mpr ⟨hm (le_of_lt hy), rfl⟩⟩
  by_contra h
  have hw : (ω : Ordinal.{u}) < typeLT V := lt_of_not_ge h
  obtain ⟨x, hx⟩ := Ordinal.typein_surj ((· < ·) : V → V → Prop) hw
  have ht : typein ((· < ·) : V → V → Prop) x < ω := by
    apply Ordinal.card_lt_aleph0.mp
    rw [Ordinal.card_typein]
    exact (hfin x).lt_aleph0
  rw [hx] at ht
  exact (lt_irrefl _ ht)

/-- Splitting a well-order at a monotone natural-valued rank yields an
ordered sum bound. The monotonicity premise controls the cut order. -/
theorem type_split_key_le {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (key : V → ℕ) (hm : Monotone key) (N : ℕ) :
    typeLT S ≤ typeLT {x : V | x ∈ S ∧ key x < N} +
      typeLT {x : V | x ∈ S ∧ N ≤ key x} := by
  classical
  let P : Set V := {x | x ∈ S ∧ key x < N}
  let Q : Set V := {x | x ∈ S ∧ N ≤ key x}
  rw [← Ordinal.type_sum_lex]
  let f : S → P ⊕ Q := fun x =>
    if h : key x.1 < N then Sum.inl ⟨x.1, x.2, h⟩
    else Sum.inr ⟨x.1, x.2, Nat.le_of_not_lt h⟩
  have hf : ∀ {x y : S}, x < y →
      Sum.Lex ((· < ·) : P → P → Prop) ((· < ·) : Q → Q → Prop) (f x) (f y) := by
    intro x y hxy
    dsimp only [f]
    split_ifs with hx hy hy
    · exact Sum.Lex.inl hxy
    · exact Sum.Lex.sep _ _
    · have hle : key x.1 ≤ key y.1 := hm (le_of_lt hxy)
      omega
    · exact Sum.Lex.inr hxy
  have hi : Function.Injective f := by
    intro x y hxy
    dsimp only [f] at hxy
    split_ifs at hxy with hx hy hy
    · simp only [Sum.inl.injEq, Subtype.mk.injEq] at hxy
      exact Subtype.ext hxy
    · simp only [Sum.inr.injEq, Subtype.mk.injEq] at hxy
      exact Subtype.ext hxy
  refine Ordinal.type_le_iff'.mpr ⟨⟨⟨f, hi⟩, ?_⟩⟩
  intro x y
  constructor
  · intro h
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact hlt
    · exact (irrefl (f x) h).elim
    · exact (asymm h (hf hgt)).elim
  · exact hf

/-- In a principal order above omega, every full-type set has infinitely
many infinite fibers under a monotone, bounded-prefix natural rank. -/
theorem full_type_infinite_fibers {V : Type u}
    [LinearOrder V] [WellFoundedLT V] [NoMaxOrder V]
    (hpr : IsPrincipal (· + ·) (typeLT V)) (hw : ω < typeLT V)
    (key : V → ℕ) (hm : Monotone key)
    (bound : ℕ → V) (hb : Monotone bound)
    (hbound : ∀ x, x ≤ bound (key x))
    (S : Set V) (hS : typeLT S = typeLT V) :
    {n : ℕ | {x : V | x ∈ S ∧ key x = n}.Infinite}.Infinite := by
  classical
  intro hgood
  let N := hgood.toFinset.sup id + 1
  have htail (n : ℕ) (hn : N ≤ n) : {x : V | x ∈ S ∧ key x = n}.Finite := by
    by_contra hnf
    have hle := Finset.le_sup (f := id) (hgood.mem_toFinset.mpr hnf)
    change n ≤ hgood.toFinset.sup id at hle
    dsimp only [N] at hn
    omega
  let P : Set V := {x | x ∈ S ∧ key x < N}
  let Q : Set V := {x | x ∈ S ∧ N ≤ key x}
  obtain ⟨z, hz⟩ := exists_gt (bound N)
  have hp : typeLT P < typeLT V := by
    have hsub : P ⊆ Iio z := by
      intro x hx
      exact lt_of_le_of_lt ((hbound x).trans (hb (Nat.le_of_lt hx.2))) hz
    apply (Ordinal.type_mono hsub).trans_lt
    rw [Ordinal.type_Iio_lt]
    exact Ordinal.typein_lt_type _ _
  have hq : typeLT Q ≤ ω := by
    apply type_le_omega_of_monotone_finite_fibers (fun x : Q => key x.1)
      (fun _ _ h => hm h)
    intro n
    by_cases hn : N ≤ n
    · apply ((htail n hn).preimage Subtype.val_injective.injOn).subset
      intro x hx
      exact ⟨x.2.1, hx⟩
    · apply Set.finite_empty.subset
      intro x hx
      exact (hn (hx ▸ x.2.2)).elim
  have hlt : typeLT S < typeLT V :=
    (type_split_key_le S key hm N).trans_lt (hpr hp (hq.trans_lt hw))
  rw [hS] at hlt
  exact lt_irrefl _ hlt

abbrev NatSquare := ULift.{u} ℕ ×ₗ ULift.{u} ℕ

theorem type_natSquare : typeLT NatSquare.{u} = (ω : Ordinal.{u}) ^ 2 := by
  have e : ((· < ·) : NatSquare.{u} → NatSquare.{u} → Prop) ≃r
      Prod.Lex ((· < ·) : ULift.{u} ℕ → ULift.{u} ℕ → Prop)
        ((· < ·) : ULift.{u} ℕ → ULift.{u} ℕ → Prop) :=
    ⟨ofLex, Iff.rfl⟩
  have ht : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
    change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
    rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [e.ordinalType_congr, Ordinal.type_prod_lex, ht, pow_two]

/-- A concrete map into the lexicographic natural square. Its first
coordinate records a cofinal interval and its second is an injective
enumeration of the original carrier. -/
theorem exists_pinning_natSquare {V : Type u} [LinearOrder V] [WellFoundedLT V]
    [Countable V] (hpr : IsPrincipal (· + ·) (typeLT V)) (hw : ω < typeLT V) :
    ∃ f : V → NatSquare.{u}, IsPinning f := by
  classical
  have : Nonempty V := Ordinal.type_ne_zero_iff_nonempty.mp
    (ne_of_gt (Ordinal.omega0_pos.trans hw))
  have : NoMaxOrder V := Ordinal.isSuccPrelimit_type_lt_iff.mp
    (Ordinal.isSuccLimit_of_isPrincipal_add (Ordinal.one_lt_omega0.trans hw) hpr).isSuccPrelimit
  obtain ⟨enum, henum⟩ := exists_surjective_nat V
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat V
  let bound : ℕ → V := Nat.rec (enum 0) (fun n b => max b (enum (n + 1)))
  have hstep (n : ℕ) : bound (n + 1) = max (bound n) (enum (n + 1)) := rfl
  have hb : Monotone bound := monotone_nat_of_le_succ fun n => by
    rw [hstep]
    exact le_max_left _ _
  have he (n : ℕ) : enum n ≤ bound n := by
    cases n with
    | zero => exact le_refl _
    | succ n => exact le_max_right _ _
  have hcofinal (x : V) : ∃ n : ℕ, x ≤ bound n := by
    obtain ⟨n, rfl⟩ := henum x
    exact ⟨n, he n⟩
  let eligible (x : V) (n : ℕ) : Prop := x ≤ bound n
  let dec (x : V) : DecidablePred (eligible x) := Classical.decPred _
  let key : V → ℕ := fun x : V => @Nat.find (eligible x) (dec x) (hcofinal x)
  have hkey (x : V) : x ≤ bound (key x) :=
    @Nat.find_spec (eligible x) (dec x) (hcofinal x)
  have hm : Monotone key := fun x y hxy =>
    @Nat.find_min' (eligible x) (dec x) (hcofinal x) (key y) (hxy.trans (hkey y))
  let f : V → NatSquare.{u} := fun x => toLex (ULift.up (key x), ULift.up (code x))
  refine ⟨f, ?_⟩
  intro S hS
  have hgood := full_type_infinite_fibers hpr hw key hm bound hb hkey S hS
  let good : Set ℕ := {n | {x : V | x ∈ S ∧ key x = n}.Infinite}
  let rows : ℕ → ℕ := Nat.nth (· ∈ good)
  have hr : StrictMono rows := Nat.nth_strictMono hgood
  have hrow (i : ℕ) : {x : V | x ∈ S ∧ key x = rows i}.Infinite :=
    Nat.nth_mem_of_infinite hgood i
  let values (i : ℕ) : Set ℕ := code '' {x : V | x ∈ S ∧ key x = rows i}
  have hv (i : ℕ) : (values i).Infinite := (hrow i).image hcode.injOn
  let cols (i : ℕ) : ℕ → ℕ := Nat.nth (· ∈ values i)
  have hc (i : ℕ) : StrictMono (cols i) := Nat.nth_strictMono (hv i)
  have hcol (i j : ℕ) : cols i j ∈ values i := Nat.nth_mem_of_infinite (hv i) j
  let g : NatSquare.{u} → (f '' S : Set NatSquare.{u}) := fun p =>
    ⟨toLex (ULift.up (rows (ofLex p).1.down),
      ULift.up (cols (ofLex p).1.down (ofLex p).2.down)), by
      obtain ⟨x, ⟨hx, hk⟩, hc⟩ := hcol (ofLex p).1.down (ofLex p).2.down
      refine ⟨x, hx, ?_⟩
      dsimp only [f]
      rw [hk, hc]⟩
  have hg : StrictMono g := by
    intro p q hpq
    change toLex (ULift.up (rows (ofLex p).1.down),
        ULift.up (cols (ofLex p).1.down (ofLex p).2.down)) <
      toLex (ULift.up (rows (ofLex q).1.down),
        ULift.up (cols (ofLex q).1.down (ofLex q).2.down))
    rw [Prod.Lex.lt_iff] at hpq ⊢
    rcases hpq with h | ⟨heq, h⟩
    · exact Or.inl (hr h)
    · have hd : (ofLex p).1.down = (ofLex q).1.down := congrArg ULift.down heq
      refine Or.inr ⟨congrArg (fun n => ULift.up (rows n)) hd, ?_⟩
      rw [hd]
      exact hc _ h
  apply le_antisymm (Ordinal.type_set_le (f '' S))
  exact Ordinal.type_le_iff'.mpr ⟨⟨⟨g, hg.injective⟩, hg.lt_iff_lt⟩⟩

private theorem isPinning_orderIso {V W : Type u}
    [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]
    (e : V ≃o W) : IsPinning e := by
  intro S hS
  exact ((e.strictMono.strictMonoOn S).orderIso).ordinalType_congr.symm.trans
    (hS.trans e.ordinalType_congr)

/-- The exact ordinal pinning statement for every countable additive
principal ordinal strictly above omega. -/
theorem pins_omega_square_of_countable_principal (α : Ordinal.{u})
    (hα : α.card ≤ ℵ₀) (hpr : IsPrincipal (· + ·) α) (hw : ω < α) :
    Pins α ((ω : Ordinal.{u}) ^ 2) := by
  classical
  have : Countable α.ToType := Cardinal.mk_le_aleph0_iff.mp (by simpa using hα)
  obtain ⟨f, hf⟩ := exists_pinning_natSquare
    (V := α.ToType) (by simpa using hpr) (by simpa using hw)
  obtain ⟨e⟩ := Ordinal.type_eq.mp
    (type_natSquare.{u}.trans (Ordinal.type_toType ((ω : Ordinal.{u}) ^ 2)).symm)
  let iso := OrderIso.ofRelIsoLT e
  exact ⟨iso ∘ f, (isPinning_orderIso iso).comp hf⟩

/-- The form of the square-pinning lemma needed before applying the
successor-product step in Galvin--Larson. -/
theorem omega_power_pins_square (δ : Ordinal.{u})
    (hδ : δ.card ≤ ℵ₀) (hlarge : 2 ≤ δ) :
    Pins (ω ^ δ) ((ω : Ordinal.{u}) ^ 2) := by
  apply pins_omega_square_of_countable_principal
  · exact (W19OrdinalFrontier.countable_omega_power_iff δ).mpr hδ
  · exact Ordinal.isPrincipal_add_omega0_opow δ
  · calc
      (ω : Ordinal.{u}) = ω ^ (1 : Ordinal.{u}) := (Ordinal.opow_one _).symm
      _ < ω ^ δ := (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr
        (lt_of_lt_of_le (by norm_num : (1 : Ordinal.{u}) < 2) hlarge)

end W19PinningSquare
