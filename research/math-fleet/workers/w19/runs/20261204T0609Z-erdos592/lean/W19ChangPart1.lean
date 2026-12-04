/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19PrincipalPartition
import Mathlib.Data.List.Sort
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Erdos590Finite
open Cardinal Ordinal Filter Set
open scoped Classical

/- ### Section 1: `NatTuple` and Finite-Exponent Ordinal Ramsey -/

abbrev NatTuple : ℕ → Type
  | 0 => PUnit
  | n + 1 => ℕ ×ₗ NatTuple n

instance instLinearOrderNatTuple : ∀ n, LinearOrder (NatTuple n)
  | 0 => inferInstanceAs (LinearOrder PUnit)
  | n + 1 =>
    letI := instLinearOrderNatTuple n
    inferInstanceAs (LinearOrder (ℕ ×ₗ NatTuple n))

lemma wellFoundedLT_natTuple : ∀ n, WellFoundedLT (NatTuple n)
  | 0 => inferInstanceAs (WellFoundedLT PUnit)
  | n + 1 =>
    letI := wellFoundedLT_natTuple n
    inferInstanceAs (WellFoundedLT (ℕ ×ₗ NatTuple n))

instance instWellFoundedLTNatTuple (n : ℕ) : WellFoundedLT (NatTuple n) :=
  wellFoundedLT_natTuple n

lemma countable_natTuple : ∀ n, Countable (NatTuple n)
  | 0 => inferInstanceAs (Countable PUnit)
  | n + 1 =>
    letI := countable_natTuple n
    show Countable (ℕ × NatTuple n) from inferInstance

instance instCountableNatTuple (n : ℕ) : Countable (NatTuple n) :=
  countable_natTuple n

lemma typeLT_prodLex {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] :
    typeLT (α ×ₗ β) = (typeLT β) * (typeLT α) := by
  have e : ((· < ·) : (α ×ₗ β) → (α ×ₗ β) → Prop) ≃r
      Prod.Lex ((· < ·) : α → α → Prop) ((· < ·) : β → β → Prop) :=
    { toEquiv := ofLex
      map_rel_iff' := by intro _ _; rfl }
  rw [e.ordinalType_congr, Ordinal.type_prod_lex]

lemma typeLT_natTuple (n : ℕ) : typeLT (NatTuple n) = (ω : Ordinal.{0}) ^ n := by
  induction n with
  | zero =>
    change typeLT PUnit = 1
    exact Ordinal.type_eq_one_of_unique _
  | succ n ih =>
    change typeLT (ℕ ×ₗ NatTuple n) = (ω : Ordinal.{0}) ^ (n + 1)
    rw [typeLT_prodLex, ih, Ordinal.type_nat_lt, pow_succ]

def relEmbeddingOfStrictMono {α β : Type} [LinearOrder α] [LinearOrder β]
    (f : α → β) (hf : StrictMono f) :
    ((· < ·) : α → α → Prop) ↪r ((· < ·) : β → β → Prop) :=
  ⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩

lemma typeLT_le_of_strictMono {α β : Type} [LinearOrder α] [WellFoundedLT α]
    [LinearOrder β] [WellFoundedLT β] (f : α → β) (hf : StrictMono f) :
    typeLT α ≤ typeLT β :=
  Ordinal.type_le_iff'.2 ⟨relEmbeddingOfStrictMono f hf⟩

lemma typeLT_subsingleton_le_one {α : Type} [LinearOrder α] [WellFoundedLT α]
    (S : Set α) (hS : S.Subsingleton) : typeLT S ≤ 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨x, hx⟩ := hne
    have huniq : Unique S :=
      { default := ⟨x, hx⟩
        uniq := fun y => Subtype.ext (hS y.2 hx) }
    exact le_of_eq (Ordinal.type_eq_one_of_unique _)
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hempty : IsEmpty S := ⟨fun y => by rw [hne] at y; exact y.2⟩
    rw [Ordinal.type_eq_zero_of_empty]
    exact bot_le

lemma exists_not_mem_of_typeLT_lt :
    ∀ (A : ℕ) {r : ℕ} (Z : Fin r → Set (NatTuple A)),
      (∀ j, typeLT (Z j) < (ω : Ordinal.{0}) ^ A) →
      ∃ y : NatTuple A, ∀ j, y ∉ Z j
  | 0, r, Z, hZ => by
    refine ⟨PUnit.unit, fun j hmem => ?_⟩
    have h1 : (1 : Ordinal.{0}) ≤ typeLT (Z j) := by
      have hsub : typeLT PUnit ≤ typeLT (Z j) :=
        typeLT_le_of_strictMono (fun _ => ⟨PUnit.unit, hmem⟩) (fun _ _ h => (lt_irrefl _ h).elim)
      simpa [Ordinal.type_eq_one_of_unique] using hsub
    have hlt := hZ j
    rw [pow_zero] at hlt
    exact not_lt_of_ge h1 hlt
  | a + 1, r, Z, hZ => by
    let S : Fin r → Set ℕ := fun j =>
      { i : ℕ | (ω : Ordinal.{0}) ^ a ≤ typeLT ({ u : NatTuple a | toLex (i, u) ∈ Z j } : Set _) }
    have hSfin : ∀ j, (S j).Finite := by
      intro j
      by_contra hinf
      have hSinf : (S j).Infinite := hinf
      let p : ℕ → ℕ := Nat.nth (· ∈ S j)
      have hp_mono : StrictMono p := Nat.nth_strictMono hSinf
      have hp_mem : ∀ k, p k ∈ S j := fun k => Nat.nth_mem_of_infinite hSinf k
      have hφ : ∀ k, Nonempty (((· < ·) : NatTuple a → _ → Prop) ↪r
          ((· < ·) : ({ u : NatTuple a | toLex (p k, u) ∈ Z j } : Set _) → _ → Prop)) := by
        intro k
        have hle : typeLT (NatTuple a) ≤
            typeLT ({ u : NatTuple a | toLex (p k, u) ∈ Z j } : Set _) := by
          rw [typeLT_natTuple]
          exact hp_mem k
        exact Ordinal.type_le_iff'.1 hle
      let φ : ∀ k, ((· < ·) : NatTuple a → _ → Prop) ↪r
          ((· < ·) : ({ u : NatTuple a | toLex (p k, u) ∈ Z j } : Set _) → _ → Prop) :=
        fun k => Classical.choice (hφ k)
      let F : NatTuple (a + 1) → Z j := fun x =>
        ⟨toLex (p (ofLex x).1, (φ (ofLex x).1 (ofLex x).2).1),
         (φ (ofLex x).1 (ofLex x).2).2⟩
      have hF_mono : StrictMono F := by
        intro x y hxy
        change toLex (p (ofLex x).1, (φ (ofLex x).1 (ofLex x).2).1) <
          toLex (p (ofLex y).1, (φ (ofLex y).1 (ofLex y).2).1)
        rw [Prod.Lex.lt_iff] at hxy ⊢
        rcases hxy with hlt | ⟨heq, hlt⟩
        · exact Or.inl (hp_mono hlt)
        · refine Or.inr ⟨congrArg p heq, ?_⟩
          revert hlt
          rw [heq]
          intro hlt
          exact (φ (ofLex y).1).map_rel_iff.mpr hlt
      have hle : (ω : Ordinal.{0}) ^ (a + 1) ≤ typeLT (Z j) := by
        rw [← typeLT_natTuple (a + 1)]
        exact typeLT_le_of_strictMono F hF_mono
      exact not_lt_of_ge hle (hZ j)
    have hUfin : (⋃ j : Fin r, S j).Finite := Set.finite_iUnion hSfin
    obtain ⟨i, _, hi⟩ := (Set.infinite_univ.sdiff hUfin).nonempty
    have hlt_a : ∀ j : Fin r,
        typeLT ({ u : NatTuple a | toLex (i, u) ∈ Z j } : Set _) < (ω : Ordinal.{0}) ^ a := by
      intro j
      by_contra hge
      exact hi (Set.mem_iUnion.mpr ⟨j, not_lt.mp hge⟩)
    obtain ⟨u, hu⟩ := exists_not_mem_of_typeLT_lt a (fun j => { u | toLex (i, u) ∈ Z j }) hlt_a
    exact ⟨toLex (i, u), hu⟩

lemma nat_pair_strictMono_right (a : ℕ) : StrictMono (Nat.pair a) := by
  intro k₁ k₂ hk
  simp only [Nat.pair]
  split_ifs with h1 h2 h2
  · nlinarith
  · omega
  · nlinarith
  · omega

lemma one_lt_omega_pow {A : ℕ} (hA : 1 ≤ A) : (1 : Ordinal.{0}) < (ω : Ordinal.{0}) ^ A := by
  calc (1 : Ordinal.{0}) < ω := by simp
    _ = ω ^ (1 : ℕ) := (pow_one _).symm
    _ ≤ ω ^ A := by
      have h1 : (1 : Ordinal.{0}) ≤ ω := le_of_lt (by simp)
      exact pow_le_pow_right₀ h1 hA

lemma ramsey_natTuple (n : ℕ) (hn : 1 ≤ n) :
    ∀ m : ℕ, 1 ≤ m →
      ∀ (R B : SimpleGraph (NatTuple ((n - 1) * (m - 1) + 1))), IsCompl R B →
        (∃ s : Set (NatTuple ((n - 1) * (m - 1) + 1)), R.IsClique s ∧ typeLT s = (ω : Ordinal.{0}) ^ n) ∨
        (∃ s : Finset (NatTuple ((n - 1) * (m - 1) + 1)), B.IsClique (s : Set _) ∧ s.card = m) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ R B hcomp
    by_cases hm0 : m = 0
    · subst hm0
      right
      have hne : Nonempty (NatTuple ((n - 1) * 0 + 1)) := by
        simp only [mul_zero, zero_add]
        exact ⟨toLex (0, PUnit.unit)⟩
      obtain ⟨x⟩ := hne
      exact ⟨{x}, by simp [SimpleGraph.IsClique], by simp⟩
    by_cases hm1 : m = 1
    · subst hm1
      by_cases hblue : ∃ x y, B.Adj x y
      · right
        obtain ⟨x, y, hxy⟩ := hblue
        have hne : x ≠ y := B.ne_of_adj hxy
        refine ⟨{x, y}, ?_, by rw [Finset.card_pair hne]⟩
        intro u hu v hv huv
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · exact hxy
        · exact hxy.symm
        · exact (huv rfl).elim
      · left
        push Not at hblue
        refine ⟨Set.univ, ?_, ?_⟩
        · intro x _ y _ hxy
          have htop : (R ⊔ B).Adj x y := by
            rw [hcomp.codisjoint.eq_top]
            exact hxy
          exact htop.resolve_right (hblue x y)
        · have heq : (n - 1) * 1 + 1 = n := by omega
          have e : ((· < ·) : ↥(Set.univ : Set (NatTuple ((n - 1) * 1 + 1))) → _ → Prop) ≃r
              ((· < ·) : NatTuple ((n - 1) * 1 + 1) → _ → Prop) :=
            { toEquiv := Equiv.Set.univ _
              map_rel_iff' := by intro _ _; rfl }
          rw [e.ordinalType_congr, typeLT_natTuple, heq]
    have hm_ge : 1 ≤ m := by omega
    set A := (n - 1) * (m - 1) + 1 with hA_def
    have hA1 : 1 ≤ A := by omega
    have hE : (n - 1) * m + 1 = A + (n - 1) := by
      have : (n - 1) * m = (n - 1) * (m - 1) + (n - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega]
        ring
      omega
    by_contra hno
    push Not at hno
    obtain ⟨hnoR, hnoB⟩ := hno
    have hNB_lt : ∀ x : NatTuple ((n - 1) * m + 1),
        typeLT ({ y | B.Adj x y } : Set _) < (ω : Ordinal.{0}) ^ A := by
      intro x
      by_contra hge
      have hle : typeLT (NatTuple A) ≤ typeLT ({ y | B.Adj x y } : Set _) := by
        rw [typeLT_natTuple]
        exact not_lt.mp hge
      obtain ⟨emb⟩ := Ordinal.type_le_iff'.1 hle
      let f : NatTuple A → NatTuple ((n - 1) * m + 1) := fun a => (emb a).1
      have hf_mono : StrictMono f := fun a b hab => emb.map_rel_iff.mpr hab
      have hf_adj : ∀ a, B.Adj x (f a) := fun a => (emb a).2
      let R' : SimpleGraph (NatTuple A) := R.comap f
      let B' : SimpleGraph (NatTuple A) := B.comap f
      have hcomp' : IsCompl R' B' := by
        refine ⟨?_, ?_⟩
        · rw [disjoint_iff]
          ext a b
          simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false, not_and, R', B',
            SimpleGraph.comap_adj]
          intro hr hb
          have hbot : (R ⊓ B).Adj (f a) (f b) := ⟨hr, hb⟩
          rw [hcomp.disjoint.eq_bot] at hbot
          exact hbot
        · rw [codisjoint_iff]
          ext a b
          simp only [SimpleGraph.sup_adj, SimpleGraph.top_adj, R', B', SimpleGraph.comap_adj]
          constructor
          · rintro (hr | hb)
            · exact fun h => R.loopless.irrefl _ (h ▸ hr)
            · exact fun h => B.loopless.irrefl _ (h ▸ hb)
          · intro hne
            have htop : (R ⊔ B).Adj (f a) (f b) := by
              rw [hcomp.codisjoint.eq_top]
              exact hf_mono.injective.ne hne
            exact htop
      rcases ih hm_ge R' B' hcomp' with ⟨s, hsR, hstype⟩ | ⟨s, hsB, hscard⟩
      · refine hnoR (f '' s) ?_ ?_
        · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
          exact hsR ha hb (fun h => hne (congrArg f h))
        · let iso : ((· < ·) : s → s → Prop) ≃r ((· < ·) : (f '' s) → (f '' s) → Prop) :=
            { toEquiv := Equiv.ofBijective (fun a => ⟨f a.1, a.1, a.2, rfl⟩)
                ⟨fun a b h => Subtype.ext (hf_mono.injective (by simpa using congrArg Subtype.val h)),
                 fun ⟨_, a, ha, hfa⟩ => ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩
              map_rel_iff' := by intro _ _; exact hf_mono.lt_iff_lt }
          exact iso.symm.ordinalType_congr.trans hstype
      · have hx_not : x ∉ s.image f := by
          intro hxmem
          rcases Finset.mem_image.mp hxmem with ⟨a, _, ha⟩
          exact B.loopless.irrefl x (ha ▸ hf_adj a)
        refine hnoB (insert x (s.image f)) ?_ ?_
        · intro u hu v hv huv
          simp only [Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff,
            Set.mem_image] at hu hv
          rcases hu with rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | ⟨b, hb, rfl⟩
          · exact (huv rfl).elim
          · exact hf_adj b
          · exact (hf_adj a).symm
          · exact hsB ha hb (fun h => huv (congrArg f h))
        · rw [Finset.card_insert_of_notMem hx_not, Finset.card_image_of_injective s hf_mono.injective,
            hscard]
    -- Decompose `NatTuple ((n - 1) * m + 1)` as `NatTuple (n - 1) ×ₗ NatTuple A`.
    have htype_split :
        typeLT (NatTuple (n - 1) ×ₗ NatTuple A) = typeLT (NatTuple ((n - 1) * m + 1)) := by
      rw [typeLT_prodLex, typeLT_natTuple, typeLT_natTuple, typeLT_natTuple, ← pow_add, hE]
    obtain ⟨eSplit⟩ := Ordinal.type_eq.mp htype_split
    obtain ⟨enc, henc⟩ := Countable.exists_injective_nat (NatTuple (n - 1))
    let blockOf (t : ℕ) : NatTuple (n - 1) :=
      if h : (Nat.unpair t).1 ∈ Set.range enc then Classical.choose h
      else Classical.choice (by
        clear h
        induction (n - 1) with
        | zero => exact ⟨PUnit.unit⟩
        | succ k ihk => exact ⟨toLex (0, Classical.choice ihk)⟩)
    have hblockOf_eq : ∀ i k, blockOf (Nat.pair (enc i) k) = i := by
      intro i k
      have hmem : (Nat.unpair (Nat.pair (enc i) k)).1 ∈ Set.range enc := by
        rw [Nat.unpair_pair]
        exact ⟨i, rfl⟩
      dsimp only [blockOf]
      rw [dif_pos hmem]
      apply henc
      have hspec := Classical.choose_spec hmem
      exact hspec.trans (by rw [Nat.unpair_pair])
    -- Step lemma: given `f : Fin t → NatTuple A`, pick next `y : NatTuple A` in block `blockOf t`
    have hstep : ∀ (t : ℕ) (f : Fin t → NatTuple A),
        ∃ y : NatTuple A,
          (∀ s : Fin t, R.Adj (eSplit (toLex (blockOf s.1, f s)))
            (eSplit (toLex (blockOf t, y)))) ∧
          (∀ s : Fin t, blockOf s.1 = blockOf t → f s < y) := by
      intro t f
      let bt := blockOf t
      let Z : Fin (4 * t) → Set (NatTuple A) := fun idx =>
        let s : Fin t := ⟨idx.1 / 4, by omega⟩
        match idx.1 % 4 with
        | 0 => { y | B.Adj (eSplit (toLex (blockOf s.1, f s))) (eSplit (toLex (bt, y))) }
        | 1 => { y | eSplit (toLex (blockOf s.1, f s)) = eSplit (toLex (bt, y)) }
        | 2 => if blockOf s.1 = bt then { y | y < f s } else ∅
        | _ => { y | y = f s }
      have hZ_lt : ∀ idx : Fin (4 * t), typeLT (Z idx) < (ω : Ordinal.{0}) ^ A := by
        intro idx
        let s : Fin t := ⟨idx.1 / 4, by omega⟩
        have hm4 : idx.1 % 4 = 0 ∨ idx.1 % 4 = 1 ∨ idx.1 % 4 = 2 ∨ idx.1 % 4 = 3 := by omega
        rcases hm4 with h0 | h1 | h2 | h3
        · have hEq : Z idx = { y | B.Adj (eSplit (toLex (blockOf s.1, f s)))
              (eSplit (toLex (bt, y))) } := by simp [Z, s, h0]
          refine lt_of_eq_of_lt (congrArg (fun S : Set (NatTuple A) => typeLT S) hEq) ?_
          let emb : ({ y : NatTuple A | B.Adj (eSplit (toLex (blockOf s.1, f s)))
              (eSplit (toLex (bt, y))) } : Set _) →
              ({ z | B.Adj (eSplit (toLex (blockOf s.1, f s))) z } : Set _) :=
            fun y => ⟨eSplit (toLex (bt, y.1)), y.2⟩
          have hemb : StrictMono emb := by
            intro y₁ y₂ hy
            exact eSplit.map_rel_iff.mpr (Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, hy⟩))
          exact lt_of_le_of_lt (typeLT_le_of_strictMono emb hemb)
            (hNB_lt (eSplit (toLex (blockOf s.1, f s))))
        · have hEq : Z idx = { y | eSplit (toLex (blockOf s.1, f s)) = eSplit (toLex (bt, y)) } := by
            simp [Z, s, h1]
          refine lt_of_eq_of_lt (congrArg (fun S : Set (NatTuple A) => typeLT S) hEq) ?_
          refine lt_of_le_of_lt (typeLT_subsingleton_le_one _ ?_) (one_lt_omega_pow hA1)
          intro y₁ hy₁ y₂ hy₂
          have h := eSplit.injective (hy₁.symm.trans hy₂)
          exact congrArg Prod.snd (toLex.injective h)
        · by_cases hbeq : blockOf s.1 = bt
          · have hEq : Z idx = { y | y < f s } := by simp [Z, s, h2, hbeq]
            refine lt_of_eq_of_lt (congrArg (fun S : Set (NatTuple A) => typeLT S) hEq) ?_
            have hlt : typeLT ({ y : NatTuple A | y < f s } : Set _) < typeLT (NatTuple A) := by
              refine Ordinal.type_lt_iff.mpr ⟨{
                toFun := Subtype.val
                inj' := Subtype.val_injective
                map_rel_iff' := by intro _ _; rfl
                top := f s
                mem_range_iff_rel' := by
                  intro y
                  simp }⟩
            rwa [typeLT_natTuple] at hlt
          · have hEq : Z idx = ∅ := by simp [Z, s, h2, hbeq]
            refine lt_of_eq_of_lt (congrArg (fun S : Set (NatTuple A) => typeLT S) hEq) ?_
            rw [Ordinal.type_eq_zero_of_empty]
            exact lt_trans zero_lt_one (one_lt_omega_pow hA1)
        · have hEq : Z idx = { y | y = f s } := by simp [Z, s, h3]
          refine lt_of_eq_of_lt (congrArg (fun S : Set (NatTuple A) => typeLT S) hEq) ?_
          refine lt_of_le_of_lt (typeLT_subsingleton_le_one _ ?_) (one_lt_omega_pow hA1)
          intro y₁ hy₁ y₂ hy₂
          exact hy₁.trans hy₂.symm
      obtain ⟨y, hy⟩ := exists_not_mem_of_typeLT_lt A Z hZ_lt
      refine ⟨y, fun s => ?_, fun s hbeq => ?_⟩
      · have hnotB : ¬ B.Adj (eSplit (toLex (blockOf s.1, f s))) (eSplit (toLex (bt, y))) := by
          have := hy ⟨4 * s.1, by omega⟩
          simpa [Z, show (4 * s.1) / 4 = s.1 by omega] using this
        have hne : eSplit (toLex (blockOf s.1, f s)) ≠ eSplit (toLex (bt, y)) := by
          have := hy ⟨4 * s.1 + 1, by omega⟩
          simpa [Z, show (4 * s.1 + 1) / 4 = s.1 by omega,
            show (4 * s.1 + 1) % 4 = 1 by omega] using this
        have htop : (R ⊔ B).Adj (eSplit (toLex (blockOf s.1, f s))) (eSplit (toLex (bt, y))) := by
          rw [hcomp.codisjoint.eq_top]
          exact hne
        exact htop.resolve_right hnotB
      · have hnotlt : ¬ y < f s := by
          have := hy ⟨4 * s.1 + 2, by omega⟩
          have hbeq' : blockOf s.1 = bt := hbeq
          simpa [Z, show (4 * s.1 + 2) / 4 = s.1 by omega,
            show (4 * s.1 + 2) % 4 = 2 by omega, hbeq'] using this
        have hneq : y ≠ f s := by
          have := hy ⟨4 * s.1 + 3, by omega⟩
          simpa [Z, show (4 * s.1 + 3) / 4 = s.1 by omega,
            show (4 * s.1 + 3) % 4 = 3 by omega] using this
        exact lt_of_le_of_ne (not_lt.mp hnotlt) hneq.symm
    -- Build the infinite sequence `F : ℕ → NatTuple A` by prefix recursion
    let build : ∀ t : ℕ, { f : Fin t → NatTuple A //
        (∀ s₁ s₂ : Fin t, s₁ < s₂ → R.Adj (eSplit (toLex (blockOf s₁.1, f s₁)))
          (eSplit (toLex (blockOf s₂.1, f s₂)))) ∧
        (∀ s₁ s₂ : Fin t, s₁ < s₂ → blockOf s₁.1 = blockOf s₂.1 → f s₁ < f s₂) } :=
      Nat.rec ⟨Fin.elim0, fun s => s.elim0, fun s => s.elim0⟩ fun t prev =>
        let y := Classical.choose (hstep t prev.1)
        let hy := Classical.choose_spec (hstep t prev.1)
        ⟨Fin.snoc prev.1 y,
          by
            intro s₁ s₂
            refine Fin.lastCases ?_ (fun s₂' => ?_) s₂
            · refine Fin.lastCases ?_ (fun s₁' => ?_) s₁
              · intro hs; exact (lt_irrefl _ hs).elim
              · intro _
                simp only [Fin.snoc_last, Fin.snoc_castSucc]
                exact hy.1 s₁'
            · refine Fin.lastCases ?_ (fun s₁' => ?_) s₁
              · intro hs; exact (not_lt_of_ge (Fin.le_last _) hs).elim
              · intro hs
                simp only [Fin.snoc_castSucc]
                exact prev.2.1 s₁' s₂' (Fin.castSucc_lt_castSucc_iff.mp hs),
          by
            intro s₁ s₂
            refine Fin.lastCases ?_ (fun s₂' => ?_) s₂
            · refine Fin.lastCases ?_ (fun s₁' => ?_) s₁
              · intro hs _; exact (lt_irrefl _ hs).elim
              · intro _ hbeq
                simp only [Fin.snoc_last, Fin.snoc_castSucc] at hbeq ⊢
                exact hy.2 s₁' hbeq
            · refine Fin.lastCases ?_ (fun s₁' => ?_) s₁
              · intro hs _; exact (not_lt_of_ge (Fin.le_last _) hs).elim
              · intro hs hbeq
                simp only [Fin.snoc_castSucc] at hbeq ⊢
                exact prev.2.2 s₁' s₂' (Fin.castSucc_lt_castSucc_iff.mp hs) hbeq⟩
    have hagree : ∀ (t : ℕ) (i : Fin t), (build (t + 1)).1 i.castSucc = (build t).1 i := by
      intro t i
      dsimp only [build]
      exact Fin.snoc_castSucc _ _ i
    have hagree_le : ∀ {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (i : Fin t₁),
        (build t₂).1 (Fin.castLE h i) = (build t₁).1 i := by
      intro t₁ t₂ h
      induction t₂, h using Nat.le_induction with
      | base => intro i; rfl
      | succ t₂ h ih' => intro i; exact (hagree t₂ (Fin.castLE h i)).trans (ih' i)
    let F : ℕ → NatTuple A := fun t => (build (t + 1)).1 (Fin.last t)
    have hF_red : ∀ t₁ t₂, t₁ < t₂ →
        R.Adj (eSplit (toLex (blockOf t₁, F t₁))) (eSplit (toLex (blockOf t₂, F t₂))) := by
      intro t₁ t₂ hlt
      have h1 : F t₁ = (build (t₂ + 1)).1 ⟨t₁, by omega⟩ :=
        (hagree_le (by omega : t₁ + 1 ≤ t₂ + 1) (Fin.last t₁)).symm
      rw [h1]
      exact (build (t₂ + 1)).2.1 ⟨t₁, by omega⟩ (Fin.last t₂) (Fin.mk_lt_mk.mpr hlt)
    have hF_mono : ∀ t₁ t₂, t₁ < t₂ → blockOf t₁ = blockOf t₂ → F t₁ < F t₂ := by
      intro t₁ t₂ hlt hbeq
      have h1 : F t₁ = (build (t₂ + 1)).1 ⟨t₁, by omega⟩ :=
        (hagree_le (by omega : t₁ + 1 ≤ t₂ + 1) (Fin.last t₁)).symm
      rw [h1]
      exact (build (t₂ + 1)).2.2 ⟨t₁, by omega⟩ (Fin.last t₂) (Fin.mk_lt_mk.mpr hlt) hbeq
    let G : (NatTuple (n - 1) ×ₗ ℕ) → NatTuple ((n - 1) * m + 1) :=
      fun p => eSplit (toLex ((ofLex p).1, F (Nat.pair (enc (ofLex p).1) (ofLex p).2)))
    have hG_mono : StrictMono G := by
      intro p q hpq
      dsimp only [G]
      apply eSplit.map_rel_iff.mpr
      rw [Prod.Lex.lt_iff] at hpq ⊢
      rcases hpq with hlt | ⟨heq, hlt⟩
      · exact Or.inl hlt
      · refine Or.inr ⟨heq, ?_⟩
        rw [heq]
        exact hF_mono _ _ (nat_pair_strictMono_right (enc (ofLex q).1) hlt)
          (by rw [hblockOf_eq, hblockOf_eq])
    refine hnoR (Set.range G) ?_ ?_
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ hne
      have hpair_ne : Nat.pair (enc (ofLex p).1) (ofLex p).2 ≠
          Nat.pair (enc (ofLex q).1) (ofLex q).2 := by
        intro hpeq
        have hu := congrArg Nat.unpair hpeq
        simp only [Nat.unpair_pair] at hu
        have h1 : (ofLex p).1 = (ofLex q).1 := henc (Prod.mk.inj hu).1
        have h2 : (ofLex p).2 = (ofLex q).2 := (Prod.mk.inj hu).2
        have hpq : p = q := ofLex.injective (Prod.ext h1 h2)
        exact hne (congrArg G hpq)
      rcases lt_or_gt_of_ne hpair_ne with hlt | hgt
      · have h := hF_red _ _ hlt
        simpa [G, hblockOf_eq] using h
      · have h := (hF_red _ _ hgt).symm
        simpa [G, hblockOf_eq] using h
    · have htype_dom : typeLT (NatTuple (n - 1) ×ₗ ℕ) = (ω : Ordinal.{0}) ^ n := by
        rw [typeLT_prodLex, Ordinal.type_nat_lt, typeLT_natTuple, ← pow_succ']
        congr 1; omega
      let iso : ((· < ·) : (NatTuple (n - 1) ×ₗ ℕ) → _ → Prop) ≃r
          ((· < ·) : Set.range G → _ → Prop) :=
        { toEquiv := Equiv.ofBijective (fun p => ⟨G p, p, rfl⟩)
            ⟨fun p q h => hG_mono.injective (congrArg Subtype.val h),
             fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
          map_rel_iff' := by intro _ _; exact hG_mono.lt_iff_lt }
      exact iso.symm.ordinalType_congr.trans htype_dom

end Erdos590Finite
