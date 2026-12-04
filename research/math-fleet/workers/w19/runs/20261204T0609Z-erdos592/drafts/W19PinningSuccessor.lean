/-
SPDX-License-Identifier: Apache-2.0

The successor-product pinning construction of Galvin--Larson,
Pinning countable ordinals, Lemma 5, printed p359. The proof is written
here using exact ordered-fiber bounds and explicit lexicographic maps.
Combined with the independently constructed square pinning, it gives
an actual negative partition relation for every countable successor
exponent delta+1 with delta >= 2. It does not settle decomposable limit
exponents or the full ClassB interface.
-/

import W19PinningSquare
import W19SpeckerNegative

namespace W19PinningSuccessor

open Cardinal Ordinal Set W19PinningTransfer W19PinningSquare

universe u

/-- A countable ordered sum of fibers strictly below an additive principal
ordinal has order type at most that ordinal. -/
theorem type_le_of_monotone_small_fibers {V : Type u}
    [LinearOrder V] [WellFoundedLT V] (α : Ordinal.{u})
    (hα : 0 < α) (hpr : IsPrincipal (· + ·) α)
    (key : V → ℕ) (hm : Monotone key)
    (hf : ∀ n, typeLT {x : V | key x = n} < α) : typeLT V ≤ α := by
  classical
  have hp : ∀ N : ℕ, typeLT {x : V | key x < N} < α := by
    intro N
    induction N with
    | zero =>
      have he : {x : V | key x < 0} = ∅ := by ext x; simp
      rw [he]
      simpa using hα
    | succ N ih =>
      have hs := type_split_key_le {x : V | key x < N + 1} key hm N
      have hl : {x : V | x ∈ {x : V | key x < N + 1} ∧ key x < N} =
          {x : V | key x < N} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        omega
      have hr : {x : V | x ∈ {x : V | key x < N + 1} ∧ N ≤ key x} =
          {x : V | key x = N} := by
        ext x
        simp only [Set.mem_ofPred_eq]
        omega
      rw [hl, hr] at hs
      exact hs.trans_lt (hpr ih (hf N))
  have hinit (x : V) : typein ((· < ·) : V → V → Prop) x < α := by
    rw [← Ordinal.type_Iio_lt]
    exact (Ordinal.type_mono (fun y hy => Nat.lt_succ_of_le (hm (le_of_lt hy)))).trans_lt
      (hp (key x + 1))
  by_contra h
  obtain ⟨x, hx⟩ := Ordinal.typein_surj ((· < ·) : V → V → Prop) (lt_of_not_ge h)
  have hxlt := hinit x
  rw [hx] at hxlt
  exact lt_irrefl _ hxlt

abbrev NatProduct (A : Type u) := ULift.{u} ℕ ×ₗ A

def row {A : Type u} (p : NatProduct A) : ℕ := (ofLex p).1.down

def fiber {A : Type u} (S : Set (NatProduct A)) (n : ℕ) : Set A :=
  {a | toLex (ULift.up n, a) ∈ S}

theorem row_monotone {A : Type u} [LinearOrder A] :
    Monotone (row : NatProduct A → ℕ) := by
  intro p q hpq
  rcases lt_or_eq_of_le hpq with h | rfl
  · rw [Prod.Lex.lt_iff] at h
    rcases h with h | ⟨h, _⟩
    · exact le_of_lt h
    · exact (congrArg ULift.down h).le
  · exact le_refl _

theorem type_natProduct (A : Type u) [LinearOrder A] [WellFoundedLT A] :
    typeLT (NatProduct A) = (typeLT A) * ω := by
  have e : ((· < ·) : NatProduct A → NatProduct A → Prop) ≃r
      Prod.Lex ((· < ·) : ULift.{u} ℕ → ULift.{u} ℕ → Prop)
        ((· < ·) : A → A → Prop) := ⟨ofLex, Iff.rfl⟩
  have ht : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
    change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _
    rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]
  rw [e.ordinalType_congr, Ordinal.type_prod_lex, ht]

/-- The fiber of the natural first coordinate has exactly the order of
the corresponding subset of the second-coordinate carrier. -/
theorem row_fiber_type {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (S : Set (NatProduct A)) (n : ℕ) :
    typeLT {p : S | row p.1 = n} = typeLT (fiber S n) := by
  let f : fiber S n → {p : S | row p.1 = n} :=
    fun a => ⟨⟨toLex (ULift.up n, a.1), a.2⟩, rfl⟩
  have hf : StrictMono f := by
    intro a b hab
    change toLex (ULift.up n, a.1) < toLex (ULift.up n, b.1)
    rw [Prod.Lex.lt_iff]
    exact Or.inr ⟨rfl, hab⟩
  have hs : Function.Surjective f := by
    rintro ⟨⟨p, hp⟩, hr⟩
    have he : toLex (ULift.up n, (ofLex p).2) = p := by
      rcases p with ⟨⟨i⟩, a⟩
      change i = n at hr
      subst i
      rfl
    refine ⟨⟨(ofLex p).2, ?_⟩, ?_⟩
    · change toLex (ULift.up n, (ofLex p).2) ∈ S
      rw [he]
      exact hp
    · apply Subtype.ext
      apply Subtype.ext
      exact he
  let e : ((· < ·) : fiber S n → fiber S n → Prop) ↪r
      ((· < ·) : {p : S | row p.1 = n} → _ → Prop) :=
    ⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩
  exact (RelIso.ofSurjective e hs).ordinalType_congr.symm

/-- The first N rows embed into N consecutive copies of the full column
order. This uses the inherited lexicographic order. -/
theorem prefix_type_le {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (S : Set (NatProduct A)) (N : ℕ) :
    typeLT {p : NatProduct A | p ∈ S ∧ row p < N} ≤ (typeLT A) * N := by
  have ht : typeLT (ULift.{u} (Fin N) ×ₗ A) = (typeLT A) * N := by
    have e : ((· < ·) : (ULift.{u} (Fin N) ×ₗ A) → _ → Prop) ≃r
        Prod.Lex ((· < ·) : ULift.{u} (Fin N) → _ → Prop)
          ((· < ·) : A → A → Prop) := ⟨ofLex, Iff.rfl⟩
    have hfin : typeLT (ULift.{u} (Fin N)) = (N : Ordinal.{u}) := by
      change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : Fin N → Fin N → Prop)) = _
      rw [Ordinal.type_ulift, Ordinal.type_fin, Ordinal.lift_natCast]
    rw [e.ordinalType_congr, Ordinal.type_prod_lex, hfin]
  rw [← ht]
  let f : {p : NatProduct A | p ∈ S ∧ row p < N} → ULift.{u} (Fin N) ×ₗ A :=
    fun p => toLex (ULift.up ⟨row p.1, p.2.2⟩, (ofLex p.1).2)
  have hf : StrictMono f := by
    intro p q hpq
    change Prod.Lex (· < ·) (· < ·) (ofLex (f p)) (ofLex (f q))
    rw [Prod.lex_def]
    change p.1 < q.1 at hpq
    rw [Prod.Lex.lt_iff] at hpq
    rcases hpq with h | ⟨h, hcol⟩
    · exact Or.inl h
    · refine Or.inr ⟨?_, hcol⟩
      apply ULift.ext
      apply Fin.ext
      exact congrArg ULift.down h
  exact Ordinal.type_le_iff'.mpr ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

/-- Full type alpha*omega forces infinitely many fibers of full type alpha
when alpha is additively indecomposable and nonzero. -/
theorem infinite_full_fibers {A : Type u} [LinearOrder A] [WellFoundedLT A]
    (hα : 0 < typeLT A) (hpr : IsPrincipal (· + ·) (typeLT A))
    (S : Set (NatProduct A)) (hS : typeLT S = typeLT (NatProduct A)) :
    {n : ℕ | typeLT (fiber S n) = typeLT A}.Infinite := by
  classical
  intro hgood
  let N := hgood.toFinset.sup id + 1
  have hsmall (n : ℕ) (hn : N ≤ n) : typeLT (fiber S n) < typeLT A := by
    apply lt_of_le_of_ne (Ordinal.type_set_le (fiber S n))
    intro heq
    have hle := Finset.le_sup (f := id) (hgood.mem_toFinset.mpr heq)
    change n ≤ hgood.toFinset.sup id at hle
    dsimp only [N] at hn
    omega
  let Q : Set (NatProduct A) := {p | p ∈ S ∧ N ≤ row p}
  have hQ : typeLT Q ≤ typeLT A := by
    apply type_le_of_monotone_small_fibers (typeLT A) hα hpr
      (fun p : Q => row p.1) (fun _ _ h => row_monotone h)
    intro n
    rw [row_fiber_type Q n]
    by_cases hn : N ≤ n
    · have heq : fiber Q n = fiber S n := by
        ext a
        simp only [fiber, Set.mem_ofPred_eq, Q, row]
        simp [hn]
      rw [heq]
      exact hsmall n hn
    · have heq : fiber Q n = ∅ := by
        ext a
        simp only [fiber, Set.mem_ofPred_eq, Q, row]
        simp [hn]
      rw [heq]
      simpa using hα
  have hbound : typeLT S ≤ (typeLT A) * N + typeLT A :=
    (type_split_key_le S row row_monotone N).trans
      (add_le_add (prefix_type_le S N) hQ)
  have hlt : (typeLT A) * N + typeLT A < typeLT (NatProduct A) := by
    rw [type_natProduct]
    calc
      (typeLT A) * N + typeLT A = (typeLT A) * ((N : Ordinal.{u}) + 1) := by
        rw [mul_add_one]
      _ < (typeLT A) * ω := mul_lt_mul_of_pos_left
        (by simpa using Ordinal.natCast_lt_omega0 (N + 1)) hα
  have hbad := hbound.trans_lt hlt
  rw [hS] at hbad
  exact lt_irrefl _ hbad

/-- The actual blockwise successor pinning map. -/
theorem isPinning_natProduct {A B : Type u}
    [LinearOrder A] [WellFoundedLT A] [LinearOrder B] [WellFoundedLT B]
    (hα : 0 < typeLT A) (hpr : IsPrincipal (· + ·) (typeLT A))
    (f : A → B) (hf : IsPinning f) :
    IsPinning (fun p : NatProduct A => toLex ((ofLex p).1, f (ofLex p).2)) := by
  classical
  let F : NatProduct A → NatProduct B :=
    fun p => toLex ((ofLex p).1, f (ofLex p).2)
  intro S hS
  have hgood := infinite_full_fibers hα hpr S hS
  let good : Set ℕ := {n | typeLT (fiber S n) = typeLT A}
  let rows : ℕ → ℕ := Nat.nth (· ∈ good)
  have hr : StrictMono rows := Nat.nth_strictMono hgood
  have hm (i : ℕ) : typeLT (fiber S (rows i)) = typeLT A :=
    Nat.nth_mem_of_infinite hgood i
  have hemb (i : ℕ) : ∃ e : B → (f '' fiber S (rows i) : Set B), StrictMono e := by
    obtain ⟨e⟩ := Ordinal.type_le_iff'.mp (hf (fiber S (rows i)) (hm i)).ge
    exact ⟨e, fun _ _ h => e.map_rel_iff.mpr h⟩
  choose e he using hemb
  let g : NatProduct B → (F '' S : Set (NatProduct B)) := fun p =>
    ⟨toLex (ULift.up (rows (row p)), (e (row p) (ofLex p).2).1), by
      obtain ⟨a, ha, hfa⟩ := (e (row p) (ofLex p).2).2
      refine ⟨toLex (ULift.up (rows (row p)), a), ha, ?_⟩
      change toLex ((ULift.up (rows (row p)) : ULift.{u} ℕ), f a) = _
      rw [hfa]⟩
  have hg : StrictMono g := by
    intro p q hpq
    change toLex (ULift.up (rows (row p)), (e (row p) (ofLex p).2).1) <
      toLex (ULift.up (rows (row q)), (e (row q) (ofLex q).2).1)
    rw [Prod.Lex.lt_iff] at hpq ⊢
    rcases hpq with h | ⟨heq, h⟩
    · exact Or.inl (hr h)
    · have hd : row p = row q := congrArg ULift.down heq
      refine Or.inr ⟨congrArg (fun n => ULift.up (rows n)) hd, ?_⟩
      rw [hd]
      exact he _ h
  apply le_antisymm (Ordinal.type_set_le (F '' S))
  exact Ordinal.type_le_iff'.mpr ⟨⟨⟨g, hg.injective⟩, hg.lt_iff_lt⟩⟩

private theorem isPinning_orderIso {V W : Type u}
    [LinearOrder V] [WellFoundedLT V] [LinearOrder W] [WellFoundedLT W]
    (e : V ≃o W) : IsPinning e := by
  intro S hS
  exact ((e.strictMono.strictMonoOn S).orderIso).ordinalType_congr.symm.trans
    (hS.trans e.ordinalType_congr)

/-- Galvin--Larson Lemma 5 in the canonical ordinal interface. -/
theorem pins_mul_omega {α β : Ordinal.{u}} (hα : 0 < α)
    (hpr : IsPrincipal (· + ·) α) (hpin : Pins α β) :
    Pins (α * ω) (β * ω) := by
  classical
  obtain ⟨f, hf⟩ := hpin
  have hs : typeLT (α * ω).ToType = typeLT (NatProduct α.ToType) := by
    rw [Ordinal.type_toType, type_natProduct, Ordinal.type_toType]
  have ht : typeLT (NatProduct β.ToType) = typeLT (β * ω).ToType := by
    rw [type_natProduct, Ordinal.type_toType, Ordinal.type_toType]
  obtain ⟨s⟩ := Ordinal.type_eq.mp hs
  obtain ⟨t⟩ := Ordinal.type_eq.mp ht
  let es := OrderIso.ofRelIsoLT s
  let et := OrderIso.ofRelIsoLT t
  let F : NatProduct α.ToType → NatProduct β.ToType :=
    fun p => toLex ((ofLex p).1, f (ofLex p).2)
  have hF : IsPinning F := isPinning_natProduct
    (by simpa using hα) (by simpa using hpr) f hf
  exact ⟨et ∘ F ∘ es, (isPinning_orderIso et).comp (hF.comp (isPinning_orderIso es))⟩

/-- A genuine transfinite successor subcase of the Galvin--Larson
pinning theorem. Countability is imposed on the arbitrary predecessor. -/
theorem omega_successor_pins_cube (δ : Ordinal.{u})
    (hδ : δ.card ≤ ℵ₀) (hlarge : 2 ≤ δ) :
    Pins (ω ^ (δ + 1)) ((ω : Ordinal.{u}) ^ 3) := by
  have h := pins_mul_omega (Ordinal.opow_pos δ Ordinal.omega0_pos)
    (Ordinal.isPrincipal_add_omega0_opow δ) (omega_power_pins_square δ hδ hlarge)
  simpa only [Ordinal.opow_add_one, pow_succ] using h

/-- The resulting negative relation for every countable successor
exponent at least three, using the accepted Specker cube countergraph. -/
theorem not_Ramsey_successor (δ : Ordinal.{u})
    (hδ : δ.card ≤ ℵ₀) (hlarge : 2 ≤ δ) :
    ¬ W19OrdinalFrontier.Ramsey (δ + 1) := by
  exact (omega_successor_pins_cube δ hδ hlarge).negative 3
    (W19SpeckerNegative.ordinalCardinalRamsey_nat_ge_three_false (by omega : 3 ≤ 3))

end W19PinningSuccessor
