/-
SPDX-License-Identifier: Apache-2.0

The block map used in the limit-exponent case of Galvin--Larson,
Pinning countable ordinals, Lemma 6, printed p359. Actual map existence
is proved using an index pinning map and an injective natural code on
each source block. The finite-fiber portion is bounded in order type,
and the accepted omega-power indivisibility proof retains the full
infinite-fiber portion.

This module treats explicit decompositions rho+sigma with
rho >= sigma >= omega. Arithmetic extraction of such a decomposition
from an arbitrary nonprincipal limit exponent is a separate obligation.
-/

import W19PinningSquare
import W19PrincipalPartition
import W19SpeckerNegative

namespace W19PinningLimit

open Cardinal Ordinal Set W19PinningTransfer W19PinningSquare

universe u

def fiber {I A : Type u} (S : Set (I ×ₗ A)) (i : I) : Set A :=
  {a | toLex (i, a) ∈ S}

theorem type_lexProduct (I A : Type u)
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A] :
    typeLT (I ×ₗ A) = (typeLT A) * typeLT I := by
  let e : ((· < ·) : (I ×ₗ A) → _ → Prop) ≃r
      Prod.Lex ((· < ·) : I → I → Prop) ((· < ·) : A → A → Prop) :=
    ⟨ofLex, Iff.rfl⟩
  rw [e.ordinalType_congr, Ordinal.type_prod_lex]

theorem type_subtype_filter {V : Type u} [LinearOrder V] [WellFoundedLT V]
    (S : Set V) (P : V → Prop) :
    typeLT {x : S | P x.1} = typeLT {x : V | x ∈ S ∧ P x} := by
  let e : {x : S | P x.1} ≃o {x : V | x ∈ S ∧ P x} :=
    { toEquiv :=
        { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
          invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr

/-- Pointwise fiber embeddings assemble into an embedding into the
corresponding lexicographic product. -/
theorem type_subset_product_le {I A : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A]
    (S : Set (I ×ₗ A)) (β : Ordinal.{u})
    (hf : ∀ i, typeLT (fiber S i) ≤ β) : typeLT S ≤ β * typeLT I := by
  classical
  have hfit (i : I) : ∃ f : fiber S i → β.ToType, StrictMono f := by
    obtain ⟨f⟩ := Ordinal.type_le_iff'.mp
      ((hf i).trans_eq (Ordinal.type_toType β).symm)
    exact ⟨f, fun _ _ h => f.map_rel_iff.mpr h⟩
  choose e he using hfit
  let f : S → I ×ₗ β.ToType := fun x =>
    toLex ((ofLex x.1).1, e (ofLex x.1).1 ⟨(ofLex x.1).2, x.2⟩)
  have hm : StrictMono f := by
    rintro ⟨⟨i, a⟩, ha⟩ ⟨⟨j, b⟩, hb⟩ hab
    change toLex (i, e i ⟨a, ha⟩) < toLex (j, e j ⟨b, hb⟩)
    change toLex (i, a) < toLex (j, b) at hab
    rw [Prod.Lex.lt_iff] at hab ⊢
    rcases hab with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, he _ h⟩
  have hbound : typeLT S ≤ typeLT (I ×ₗ β.ToType) :=
    Ordinal.type_le_iff'.mpr ⟨⟨⟨f, hm.injective⟩, hm.lt_iff_lt⟩⟩
  simpa only [type_lexProduct, Ordinal.type_toType] using hbound

/-- Restricting the first coordinates gives the matching product bound. -/
theorem type_subset_index_product_le {I A : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A]
    (S : Set (I ×ₗ A)) (N : Set I)
    (hN : ∀ x ∈ S, (ofLex x).1 ∈ N) : typeLT S ≤ (typeLT A) * typeLT N := by
  let f : S → N ×ₗ A := fun x =>
    toLex (⟨(ofLex x.1).1, hN x.1 x.2⟩, (ofLex x.1).2)
  have hm : StrictMono f := by
    intro x y hxy
    change Prod.Lex (· < ·) (· < ·) (ofLex (f x)) (ofLex (f y))
    rw [Prod.lex_def]
    change x.1 < y.1 at hxy
    rw [Prod.Lex.lt_iff] at hxy
    rcases hxy with h | ⟨h, hc⟩
    · exact Or.inl h
    · exact Or.inr ⟨Subtype.ext h, hc⟩
  have hbound : typeLT S ≤ typeLT (N ×ₗ A) :=
    Ordinal.type_le_iff'.mpr ⟨⟨⟨f, hm.injective⟩, hm.lt_iff_lt⟩⟩
  simpa only [type_lexProduct] using hbound

/-- In a full omega-power product, infinite fibers have a full-type set
of indices whenever the finite-fiber bound is strictly smaller. -/
theorem infinite_indices_full_type {I A : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A]
    (a : Ordinal.{u}) (hshape : typeLT (I ×ₗ A) = ω ^ a)
    (hsmall : ω * typeLT I < ω ^ a) (hA : 0 < typeLT A)
    (S : Set (I ×ₗ A)) (hS : typeLT S = typeLT (I ×ₗ A)) :
    typeLT {i : I | (fiber S i).Infinite} = typeLT I := by
  classical
  let Bad : Set (I ×ₗ A) := {p | p ∈ S ∧ (fiber S (ofLex p).1).Finite}
  have hbfin (i : I) : (fiber Bad i).Finite := by
    by_cases h : (fiber S i).Finite
    · exact h.subset (fun _ hp => hp.1)
    · apply Set.finite_empty.subset
      intro x hx
      exact (h hx.2).elim
  have hb : typeLT Bad ≤ ω * typeLT I := by
    apply type_subset_product_le Bad ω
    intro i
    apply le_of_lt
    apply Ordinal.card_lt_aleph0.mp
    rw [Ordinal.card_type]
    exact (hbfin i).lt_aleph0
  let T : Set S := {p | (fiber S (ofLex p.1).1).Finite}
  have heT : typeLT T = typeLT Bad :=
    type_subtype_filter S (fun p : I ×ₗ A => (fiber S (ofLex p).1).Finite)
  have ht : typeLT T < ω ^ a := heT.trans_lt (hb.trans_lt hsmall)
  have hrem := W19PrincipalPartition.type_compl_eq_of_small
    (hS.trans hshape) T ht
  let Good : Set (I ×ₗ A) := {p | p ∈ S ∧ (fiber S (ofLex p).1).Infinite}
  have heG : typeLT (Tᶜ : Set S) = typeLT Good :=
    type_subtype_filter S (fun p : I ×ₗ A => (fiber S (ofLex p).1).Infinite)
  have hg : typeLT Good = ω ^ a := heG.symm.trans hrem
  let N : Set I := {i | (fiber S i).Infinite}
  have hbound : (typeLT A) * typeLT I ≤ (typeLT A) * typeLT N := by
    rw [← type_lexProduct, hshape, ← hg]
    exact type_subset_index_product_le Good N (fun _ hp => hp.2)
  apply le_antisymm (Ordinal.type_set_le N)
  by_contra h
  exact (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left (lt_of_not_ge h) hA)

/-- An index pinning map and an injective natural code on blocks give
the actual product map. All auxiliary choices below concern witnesses
inside a given full-type subset; the map itself is fixed in advance. -/
theorem isPinning_index_code {I A J : Type u}
    [LinearOrder I] [WellFoundedLT I] [LinearOrder A] [WellFoundedLT A]
    [LinearOrder J] [WellFoundedLT J]
    (a : Ordinal.{u}) (hshape : typeLT (I ×ₗ A) = ω ^ a)
    (hsmall : ω * typeLT I < ω ^ a) (hA : 0 < typeLT A)
    (p : I → J) (hp : IsPinning p) (code : A → ℕ) (hc : Function.Injective code) :
    IsPinning (fun x : I ×ₗ A =>
      toLex (p (ofLex x).1, (ULift.up (code (ofLex x).2) : ULift.{u} ℕ))) := by
  classical
  let F : I ×ₗ A → J ×ₗ ULift.{u} ℕ :=
    fun x => toLex (p (ofLex x).1, ULift.up (code (ofLex x).2))
  intro S hS
  let N : Set I := {i | (fiber S i).Infinite}
  have hN : typeLT N = typeLT I := infinite_indices_full_type a hshape hsmall hA S hS
  have himage := hp N hN
  obtain ⟨e⟩ := Ordinal.type_le_iff'.mp himage.ge
  have he : StrictMono e := fun _ _ h => e.map_rel_iff.mpr h
  have hchoose (j : J) : ∃ i ∈ N, p i = (e j).1 := (e j).2
  choose pick hpick hpick_eq using hchoose
  let values (j : J) : Set ℕ := code '' fiber S (pick j)
  have hv (j : J) : (values j).Infinite := (hpick j).image hc.injOn
  let cols (j : J) : ℕ → ℕ := Nat.nth (· ∈ values j)
  have hcols (j : J) : StrictMono (cols j) := Nat.nth_strictMono (hv j)
  have hmem (j : J) (n : ℕ) : cols j n ∈ values j := Nat.nth_mem_of_infinite (hv j) n
  let g : J ×ₗ ULift.{u} ℕ → (F '' S : Set (J ×ₗ ULift.{u} ℕ)) := fun x =>
    ⟨toLex ((e (ofLex x).1).1, ULift.up (cols (ofLex x).1 (ofLex x).2.down)), by
      obtain ⟨b, hb, hcode⟩ := hmem (ofLex x).1 (ofLex x).2.down
      refine ⟨toLex (pick (ofLex x).1, b), hb, ?_⟩
      change toLex (p (pick (ofLex x).1), (ULift.up (code b) : ULift.{u} ℕ)) = _
      rw [hpick_eq, hcode]⟩
  have hg : StrictMono g := by
    intro x y hxy
    change toLex ((e (ofLex x).1).1, ULift.up (cols (ofLex x).1 (ofLex x).2.down)) <
      toLex ((e (ofLex y).1).1, ULift.up (cols (ofLex y).1 (ofLex y).2.down))
    rw [Prod.Lex.lt_iff] at hxy ⊢
    rcases hxy with h | ⟨h, hcol⟩
    · exact Or.inl (he h)
    · refine Or.inr ⟨congrArg (fun j => (e j).1) h, ?_⟩
      rw [h]
      exact hcols _ hcol
  apply le_antisymm (Ordinal.type_set_le (F '' S))
  exact Ordinal.type_le_iff'.mpr ⟨⟨⟨g, hg.injective⟩, hg.lt_iff_lt⟩⟩

private theorem isPinning_orderIso {V W : Type u}
    [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]
    (e : V ≃o W) : IsPinning e := by
  intro S hS
  exact ((e.strictMono.strictMonoOn S).orderIso).ordinalType_congr.symm.trans
    (hS.trans e.ordinalType_congr)

/-- Galvin--Larson's decomposed infinite-tail construction, with both
countability assumptions retained explicitly. -/
theorem omega_decomposed_pins_cube (ρ σ : Ordinal.{u})
    (hρ : ρ.card ≤ ℵ₀) (hσ : σ.card ≤ ℵ₀) (hle : σ ≤ ρ) (hw : ω ≤ σ) :
    Pins (ω ^ (ρ + σ)) ((ω : Ordinal.{u}) ^ 3) := by
  classical
  let I := ((ω : Ordinal.{u}) ^ σ).ToType
  let A := ((ω : Ordinal.{u}) ^ ρ).ToType
  let J := ((ω : Ordinal.{u}) ^ 2).ToType
  have hI : typeLT I = ω ^ σ := Ordinal.type_toType _
  have hA : typeLT A = ω ^ ρ := Ordinal.type_toType _
  have hJ : typeLT J = (ω : Ordinal.{u}) ^ 2 := Ordinal.type_toType _
  have hshape : typeLT (I ×ₗ A) = ω ^ (ρ + σ) := by
    rw [type_lexProduct, hA, hI, Ordinal.opow_add]
  have hσρ : σ < ρ + σ :=
    hle.trans_lt (lt_add_of_pos_right ρ (Ordinal.omega0_pos.trans_le hw))
  have hsmall : ω * typeLT I < ω ^ (ρ + σ) := by
    rw [hI, ← Ordinal.opow_one_add, Ordinal.one_add_of_omega0_le hw]
    exact (Ordinal.opow_lt_opow_iff_right Ordinal.one_lt_omega0).mpr hσρ
  have hpos : 0 < typeLT A := by rw [hA]; exact Ordinal.opow_pos _ Ordinal.omega0_pos
  have hcountA : Countable A := Cardinal.mk_le_aleph0_iff.mp (by
    simpa [A] using (W19OrdinalFrontier.countable_omega_power_iff ρ).mpr hρ)
  obtain ⟨p, hp⟩ := omega_power_pins_square σ hσ
    ((Ordinal.natCast_lt_omega0 2).le.trans hw)
  obtain ⟨code, hcode⟩ := Countable.exists_injective_nat A
  let F : I ×ₗ A → J ×ₗ ULift.{u} ℕ :=
    fun x => toLex (p (ofLex x).1, ULift.up (code (ofLex x).2))
  have hF : IsPinning F := isPinning_index_code (ρ + σ) hshape hsmall hpos p hp code hcode
  have htarget : typeLT (J ×ₗ ULift.{u} ℕ) = (ω : Ordinal.{u}) ^ 3 := by
    have hnat : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
      change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
      rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
    rw [type_lexProduct, hnat, hJ]
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  obtain ⟨s⟩ := Ordinal.type_eq.mp
    ((Ordinal.type_toType (ω ^ (ρ + σ))).trans hshape.symm)
  obtain ⟨t⟩ := Ordinal.type_eq.mp
    (htarget.trans (Ordinal.type_toType ((ω : Ordinal.{u}) ^ 3)).symm)
  let es := OrderIso.ofRelIsoLT s
  let et := OrderIso.ofRelIsoLT t
  exact ⟨et ∘ F ∘ es, (isPinning_orderIso et).comp (hF.comp (isPinning_orderIso es))⟩

/-- A canonical negative conclusion for explicit countable exponent
decompositions rho+sigma with rho >= sigma >= omega. -/
theorem not_Ramsey_decomposed (ρ σ : Ordinal.{u})
    (hρ : ρ.card ≤ ℵ₀) (hσ : σ.card ≤ ℵ₀) (hle : σ ≤ ρ) (hw : ω ≤ σ) :
    ¬ W19OrdinalFrontier.Ramsey (ρ + σ) := by
  exact (omega_decomposed_pins_cube ρ σ hρ hσ hle hw).negative 3
    (W19SpeckerNegative.ordinalCardinalRamsey_nat_ge_three_false (by omega : 3 ≤ 3))

end W19PinningLimit
