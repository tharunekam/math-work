import OMAReductions.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1
import Mathlib

/-!
# Normal forms for the 35-point incidence geometry

The incidence and tree lemmas are adapted from Sean McLellan (@Oceanswave),
lefttosolve2/open-math-agents PR 216508, file blob
daeb332495de39f6241bc33248853cc65e0b3998. The finite reduction is due to
@animeinc and its parent to @lozeio. This module uses the general tree
normalization of that work with no designated excess point. It derives the
order-35 residual degree bound on both sides and transports both kinds of
model witness.
-/

namespace Erdos64Cage35

open Finset Matrix

/- ### Section 1: Incidence structure, forbidden short cycles, and duality -/

abbrev linked {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ∃ z : Fin n, R x z = true ∧ R y z = true

private abbrev exc {n : ℕ} (R : Fin n → Fin n → Bool) (x y : Fin n) : Prop :=
  x ≠ y ∧ ¬ linked R x y ∧ ∀ w : Fin n, ¬ (linked R x w ∧ linked R w y)

structure ValidInc (n : ℕ) (R : Fin n → Fin n → Bool) : Prop where
  rows : ∀ x : Fin n, (univ.filter (fun z => R x z = true)).card = 3
  cols : ∀ z : Fin n, (univ.filter (fun x => R x z = true)).card = 3
  pair : ∀ x y a b : Fin n, x ≠ y → R x a = true → R y a = true →
    R x b = true → R y b = true → a = b
  sq : ∀ x y a b : Fin n, x ≠ y → linked R x a → linked R y a →
    linked R x b → linked R y b → a = b

private lemma linked_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : linked R x y) : linked R y x :=
  ⟨h.1.symm, let ⟨z, hx, hy⟩ := h.2; ⟨z, hy, hx⟩⟩

private lemma exc_symm {n : ℕ} {R : Fin n → Fin n → Bool} {x y : Fin n}
    (h : exc R x y) : exc R y x :=
  ⟨h.1.symm, fun hxy => h.2.1 (linked_symm hxy),
    fun w hw => h.2.2 w ⟨linked_symm hw.2, linked_symm hw.1⟩⟩

private lemma card_filter_perm {n : ℕ} (ρ : Equiv.Perm (Fin n)) (b : Fin n → Bool) :
    (univ.filter (fun x => b (ρ x) = true)).card =
      (univ.filter (fun x => b x = true)).card := by
  have eq : (univ.filter (fun x => b (ρ x) = true)).map ρ.toEmbedding =
      univ.filter (fun x => b x = true) := by
    ext y
    simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      exact ⟨ρ.symm y, by simpa using hy, ρ.apply_symm_apply y⟩
  simpa using congrArg Finset.card eq

lemma ValidInc.perm {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (σ τ : Equiv.Perm (Fin n)) : ValidInc n (fun x z => R (σ x) (τ z)) where
  rows x := (card_filter_perm τ (R (σ x))).trans (h.rows (σ x))
  cols z := (card_filter_perm σ (fun v => R v (τ z))).trans (h.cols (τ z))
  pair x y a b hxy h1 h2 h3 h4 :=
    τ.injective (h.pair (σ x) (σ y) (τ a) (τ b) (fun e => hxy (σ.injective e)) h1 h2 h3 h4)
  sq x y a b hxy h1 h2 h3 h4 := by
    have lift : ∀ u v, linked (fun p q => R (σ p) (τ q)) u v → linked R (σ u) (σ v) := by
      rintro u v ⟨hne, z, hu, hv⟩
      exact ⟨fun e => hne (σ.injective e), τ z, hu, hv⟩
    exact σ.injective (h.sq (σ x) (σ y) (σ a) (σ b)
      (fun e => hxy (σ.injective e)) (lift _ _ h1) (lift _ _ h2) (lift _ _ h3) (lift _ _ h4))

lemma ValidInc.no_4cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a b : Fin n} (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true) (hxb : R x b = true) (hyb : R y b = true) :
    False :=
  hab (h.pair x y a b hxy hxa hya hxb hyb)

private lemma ValidInc.exists_third_point {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y a : Fin n} (hxy : x ≠ y) (hxa : R x a = true) (hya : R y a = true) :
    ∃ u : Fin n, u ≠ x ∧ u ≠ y ∧ R u a = true := by
  let s := ((univ.filter (fun p => R p a = true)).erase x).erase y
  have hx : x ∈ univ.filter (fun p => R p a = true) := mem_filter.mpr ⟨mem_univ _, hxa⟩
  have hy : y ∈ (univ.filter (fun p => R p a = true)).erase x :=
    mem_erase.mpr ⟨hxy.symm, mem_filter.mpr ⟨mem_univ _, hya⟩⟩
  have hcard : s.card = 1 := by
    dsimp [s]
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, h.cols a]
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hu1 := mem_erase.mp hu
  have hu2 := mem_erase.mp hu1.2
  exact ⟨u, hu2.1, hu1.1, (mem_filter.mp hu2.2).2⟩

lemma ValidInc.no_6cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y w a b c : Fin n}
    (hxy : x ≠ y) (hxw : x ≠ w) (hyw : y ≠ w)
    (hab : a ≠ b)
    (hxa : R x a = true) (hya : R y a = true)
    (hyb : R y b = true) (hwb : R w b = true)
    (hwc : R w c = true) (hxc : R x c = true) : False := by
  obtain ⟨u, hux, huy, hua⟩ := h.exists_third_point hxy hxa hya
  have huw : u ≠ w := by
    intro e
    subst e
    exact hab (h.pair u y a b hyw.symm hua hya hwb hyb)
  exact huw (h.sq x y u w hxy
    ⟨hux.symm, a, hxa, hua⟩ ⟨huy.symm, a, hya, hua⟩
    ⟨hxw, c, hxc, hwc⟩ ⟨hyw, b, hyb, hwb⟩)

lemma ValidInc.no_8cycle {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {x y u v a b c d : Fin n}
    (hxy : x ≠ y) (hxu : x ≠ u) (hyu : y ≠ u) (hxv : x ≠ v) (hyv : y ≠ v) (huv : u ≠ v)
    (hxa : R x a = true) (hua : R u a = true)
    (hub : R u b = true) (hyb : R y b = true)
    (hyc : R y c = true) (hvc : R v c = true)
    (hvd : R v d = true) (hxd : R x d = true) : False :=
  huv (h.sq x y u v hxy
    ⟨hxu, a, hxa, hua⟩ ⟨hyu, b, hyb, hub⟩
    ⟨hxv, d, hxd, hvd⟩ ⟨hyv, c, hyc, hvc⟩)

private lemma ValidInc.not_four_lines {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {p a b c d : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha : R p a = true) (hb : R p b = true) (hc : R p c = true) (hd : R p d = true) :
    False := by
  let s : Finset (Fin n) := {a, b, c, d}
  have hsub : s ⊆ univ.filter (fun z => R p z = true) := by
    intro z hz
    simp only [s, mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard : s.card = 4 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_insert_of_notMem (by simp [hcd]),
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  rw [hcard, h.rows p] at hle
  omega

lemma ValidInc.transpose {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R) :
    ValidInc n (fun z x => R x z) where
  rows := h.cols
  cols := h.rows
  pair a b x y hab h1 h2 h3 h4 := by
    by_contra hxy
    exact h.no_4cycle hxy hab h1 h3 h2 h4
  sq a b l1 l2 hab h1 h2 h3 h4 := by
    by_contra hl12
    rcases h1 with ⟨hal1, p1, hp1a, hp1l1⟩
    rcases h2 with ⟨hbl1, p2, hp2b, hp2l1⟩
    rcases h3 with ⟨hal2, p4, hp4a, hp4l2⟩
    rcases h4 with ⟨hbl2, p3, hp3b, hp3l2⟩
    have not4 : ∀ p, R p a = true → R p b = true → R p l1 = true → R p l2 = true → False :=
      fun p => h.not_four_lines hab hal1 hal2 hbl1 hbl2 hl12
    by_cases h12 : p1 = p2
    · subst h12
      by_cases h34 : p3 = p4
      · subst h34
        by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp2b hp1l1 hp3l2
        · exact h.no_4cycle h13 hab hp1a hp4a hp2b hp3b
      · have h13 : p1 ≠ p3 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp3l2
        have h14 : p1 ≠ p4 := fun e => by subst e; exact not4 p1 hp1a hp2b hp1l1 hp4l2
        exact h.no_6cycle h13 h14 h34 hbl2 hp2b hp3b hp3l2 hp4l2 hp4a hp1a
    · by_cases h34 : p3 = p4
      · subst h34
        have h31 : p3 ≠ p1 := fun e => by subst e; exact not4 p3 hp4a hp3b hp1l1 hp3l2
        have h32 : p3 ≠ p2 := fun e => by subst e; exact not4 p3 hp4a hp3b hp2l1 hp3l2
        exact h.no_6cycle h31 h32 h12 hal1 hp4a hp1a hp1l1 hp2l1 hp2b hp3b
      · by_cases h13 : p1 = p3
        · subst h13
          exact not4 p1 hp1a hp3b hp1l1 hp3l2
        · by_cases h24 : p2 = p4
          · subst h24
            exact not4 p2 hp4a hp2b hp2l1 hp4l2
          · by_cases h14 : p1 = p4
            · subst h14
              have h23 : p2 ≠ p3 := fun e => by
                subst e; exact h.no_4cycle h12 hl12 hp1l1 hp2l1 hp4l2 hp3l2
              exact h.no_6cycle h12 h13 h23 hbl1.symm hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2
            · by_cases h23 : p2 = p3
              · subst h23
                exact h.no_6cycle (Ne.symm h12) h24 h14 hal1.symm
                  hp2l1 hp1l1 hp1a hp4a hp4l2 hp3l2
              · exact h.no_8cycle h13 h12 (Ne.symm h23) h14 h34 h24
                  hp1l1 hp2l1 hp2b hp3b hp3l2 hp4l2 hp4a hp1a

def treeEdge (p l : ℕ) : Bool :=
  (p == 20 && (l == 26 || l == 24 || l == 25)) ||
  ((p == 16 || p == 17) && l == 24) ||
  ((p == 18 || p == 19) && l == 25) ||
  (decide (16 ≤ p ∧ p < 20) && (l == 16 + 2 * (p - 16) || l == 17 + 2 * (p - 16))) ||
  (decide (p < 16) && l == 16 + p / 2) ||
  ((p == 21 || p == 22) && l == 26) ||
  (p == 21 && (l == 27 || l == 28)) ||
  (p == 22 && (l == 29 || l == 30)) ||
  (decide (23 ≤ p ∧ p < 31) && l == 27 + (p - 23) / 2) ||
  (decide (l < 16) && p == 23 + l / 2)

private lemma treeEdge_cases {p l : ℕ} (h : treeEdge p l = true) :
    (p = 20 ∧ (l = 26 ∨ l = 24 ∨ l = 25)) ∨
    ((p = 16 ∨ p = 17) ∧ l = 24) ∨
    ((p = 18 ∨ p = 19) ∧ l = 25) ∨
    ((16 ≤ p ∧ p < 20) ∧ (l = 16 + 2 * (p - 16) ∨ l = 17 + 2 * (p - 16))) ∨
    (p < 16 ∧ l = 16 + p / 2) ∨
    ((p = 21 ∨ p = 22) ∧ l = 26) ∨
    (p = 21 ∧ (l = 27 ∨ l = 28)) ∨
    (p = 22 ∧ (l = 29 ∨ l = 30)) ∨
    ((23 ≤ p ∧ p < 31) ∧ l = 27 + (p - 23) / 2) ∨
    (l < 16 ∧ p = 23 + l / 2) := by
  unfold treeEdge at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc] at h
  exact h

private lemma treeEdge_lt_31 {p l : ℕ} (h : treeEdge p l = true) : p < 31 ∧ l < 31 := by
  have hc := treeEdge_cases h
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc | hc | hc <;> omega

def HasTree (n : ℕ) (R : Fin n → Fin n → Bool) : Prop :=
  ∀ p l : Fin n, treeEdge p.val l.val = true → R p l = true

private def ptIdx (v : Fin 31) : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) :=
  if h1 : v.val < 16 then
    some (Sum.inr (⟨v.val / 8, by omega⟩, ⟨(v.val / 4) % 2, by omega⟩,
      ⟨(v.val / 2) % 2, by omega⟩, ⟨v.val % 2, by omega⟩))
  else if h2 : v.val < 20 then
    let d := v.val - 16
    some (Sum.inl (⟨d / 2, by omega⟩, ⟨d % 2, by omega⟩))
  else if h3 : v.val = 20 then none
  else if h4 : v.val < 23 then
    some (Sum.inl (⟨2, by omega⟩, ⟨v.val - 21, by omega⟩))
  else
    let d := v.val - 23
    some (Sum.inr (⟨2, by omega⟩, ⟨d / 4, by omega⟩, ⟨(d / 2) % 2, by omega⟩, ⟨d % 2, by omega⟩))

private lemma ptIdx_injective : Function.Injective ptIdx := by
  intro a b eq
  revert a b eq
  decide

private def lnIdx (v : Fin 31) : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) :=
  if h1 : v.val < 16 then
    some (Sum.inr (⟨1 + v.val / 8, by omega⟩, ⟨(v.val / 4) % 2, by omega⟩,
      ⟨(v.val / 2) % 2, by omega⟩, ⟨v.val % 2, by omega⟩))
  else if h2 : v.val < 24 then
    let d := v.val - 16
    some (Sum.inr (⟨0, by omega⟩, ⟨d / 4, by omega⟩, ⟨(d / 2) % 2, by omega⟩, ⟨d % 2, by omega⟩))
  else if h3 : v.val < 26 then
    some (Sum.inl (⟨0, by omega⟩, ⟨v.val - 24, by omega⟩))
  else if h4 : v.val = 26 then none
  else
    let d := v.val - 27
    some (Sum.inl (⟨1 + d / 2, by omega⟩, ⟨d % 2, by omega⟩))

private lemma lnIdx_injective : Function.Injective lnIdx := by
  intro a b eq
  revert a b eq
  decide

private lemma two_others {n : ℕ} {P : Fin n → Bool} {r : Fin n}
    (hcard : (univ.filter (fun x => P x = true)).card = 3) (hr : P r = true) :
    ∃ a b : Fin n, a ≠ b ∧ a ≠ r ∧ b ≠ r ∧ P a = true ∧ P b = true := by
  let s := (univ.filter (fun x => P x = true)).erase r
  have hs : s.card = 2 := by
    dsimp [s]
    have hmem : r ∈ univ.filter (fun x => P x = true) := mem_filter.mpr ⟨mem_univ _, hr⟩
    rw [Finset.card_erase_of_mem hmem, hcard]
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hs' : (s.erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha, hs]
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (s.erase a).card by omega)
  have hb' := mem_erase.mp hb
  have ha' := mem_erase.mp ha
  have hb2 := mem_erase.mp hb'.2
  exact ⟨a, b, hb'.1.symm, ha'.1, hb2.1, (mem_filter.mp ha'.2).2, (mem_filter.mp hb2.2).2⟩

/-- Generic injectivity for a 3-layer BFS tree (`1 + 6 + 24 = 31` vertices) in a `ValidInc`. -/
private lemma three_layer_injective {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (r : Fin n) (L0 : Fin 3 → Fin n)
    (hL0_inj : Function.Injective L0)
    (hL0_inc : ∀ i, R r (L0 i) = true)
    (P1 : Fin 3 → Fin 2 → Fin n)
    (hP1_ne_r : ∀ i j, P1 i j ≠ r)
    (hP1_inj_j : ∀ i, P1 i 0 ≠ P1 i 1)
    (hP1_inc : ∀ i j, R (P1 i j) (L0 i) = true)
    (L1 : Fin 3 → Fin 2 → Fin 2 → Fin n)
    (hL1_ne : ∀ i j k, L1 i j k ≠ L0 i)
    (hL1_inj_k : ∀ i j, L1 i j 0 ≠ L1 i j 1)
    (hL1_inc : ∀ i j k, R (P1 i j) (L1 i j k) = true)
    (P2 : Fin 3 → Fin 2 → Fin 2 → Fin 2 → Fin n)
    (hP2_ne : ∀ i j k m, P2 i j k m ≠ P1 i j)
    (hP2_inj_m : ∀ i j k, P2 i j k 0 ≠ P2 i j k 1)
    (hP2_inc : ∀ i j k m, R (P2 i j k m) (L1 i j k) = true) :
    let f : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
      | none => r
      | some (Sum.inl (i, j)) => P1 i j
      | some (Sum.inr (i, j, k, m)) => P2 i j k m
    Function.Injective f := by
  intro f
  have hP1_inj : ∀ i1 j1 i2 j2, P1 i1 j1 = P1 i2 j2 → i1 = i2 ∧ j1 = j2 := by
    intro i1 j1 i2 j2 eq
    have hi : i1 = i2 := by
      apply hL0_inj
      exact h.pair r (P1 i1 j1) (L0 i1) (L0 i2) (hP1_ne_r i1 j1).symm
        (hL0_inc i1) (hP1_inc i1 j1) (hL0_inc i2) (eq.symm ▸ hP1_inc i2 j2)
    subst hi
    refine ⟨rfl, ?_⟩
    fin_cases j1 <;> fin_cases j2
    · rfl
    · exact (hP1_inj_j i1 eq).elim
    · exact (hP1_inj_j i1 eq.symm).elim
    · rfl
  have hP2_ne_r : ∀ i j k m, P2 i j k m ≠ r := by
    intro i j k m eq
    exact hL1_ne i j k (h.pair (P1 i j) r (L1 i j k) (L0 i) (hP1_ne_r i j)
      (hL1_inc i j k) (eq ▸ hP2_inc i j k m) (hP1_inc i j) (hL0_inc i))
  have hP2_ne_P1 : ∀ i j k m i' j', P2 i j k m ≠ P1 i' j' := by
    intro i j k m i' j' eq
    by_cases hsame : i = i' ∧ j = j'
    · rcases hsame with ⟨rfl, rfl⟩
      exact hP2_ne i j k m eq
    · have hne1 : P1 i j ≠ P1 i' j' := fun e => hsame (hP1_inj i j i' j' e)
      by_cases hi : i = i'
      · subst hi
        exact hL1_ne i j k (h.pair (P1 i j) (P1 i j') (L1 i j k) (L0 i) hne1
          (hL1_inc i j k) (eq ▸ hP2_inc i j k m) (hP1_inc i j) (hP1_inc i j'))
      · exact h.no_6cycle (hP1_ne_r i j).symm (hP1_ne_r i' j').symm hne1
          (hL1_ne i j k).symm (hL0_inc i) (hP1_inc i j) (hL1_inc i j k)
          (eq ▸ hP2_inc i j k m) (hP1_inc i' j') (hL0_inc i')
  have hP2_inj : ∀ i1 j1 k1 m1 i2 j2 k2 m2,
      P2 i1 j1 k1 m1 = P2 i2 j2 k2 m2 → i1 = i2 ∧ j1 = j2 ∧ k1 = k2 ∧ m1 = m2 := by
    intro i1 j1 k1 m1 i2 j2 k2 m2 eq
    have hp1 : P1 i1 j1 = P1 i2 j2 :=
      h.sq r (P2 i1 j1 k1 m1) (P1 i1 j1) (P1 i2 j2) (hP2_ne_r i1 j1 k1 m1).symm
        ⟨(hP1_ne_r i1 j1).symm, L0 i1, hL0_inc i1, hP1_inc i1 j1⟩
        ⟨hP2_ne i1 j1 k1 m1, L1 i1 j1 k1, hP2_inc i1 j1 k1 m1, hL1_inc i1 j1 k1⟩
        ⟨(hP1_ne_r i2 j2).symm, L0 i2, hL0_inc i2, hP1_inc i2 j2⟩
        ⟨eq.symm ▸ hP2_ne i2 j2 k2 m2, L1 i2 j2 k2, eq.symm ▸ hP2_inc i2 j2 k2 m2, hL1_inc i2 j2 k2⟩
    obtain ⟨rfl, rfl⟩ := hP1_inj i1 j1 i2 j2 hp1
    have hk : k1 = k2 := by
      have hl : L1 i1 j1 k1 = L1 i1 j1 k2 :=
        h.pair (P1 i1 j1) (P2 i1 j1 k1 m1) (L1 i1 j1 k1) (L1 i1 j1 k2)
          (hP2_ne i1 j1 k1 m1).symm (hL1_inc i1 j1 k1) (hP2_inc i1 j1 k1 m1)
          (hL1_inc i1 j1 k2) (eq.symm ▸ hP2_inc i1 j1 k2 m2)
      fin_cases k1 <;> fin_cases k2
      · rfl
      · exact (hL1_inj_k i1 j1 hl).elim
      · exact (hL1_inj_k i1 j1 hl.symm).elim
      · rfl
    subst hk
    refine ⟨rfl, rfl, rfl, ?_⟩
    fin_cases m1 <;> fin_cases m2
    · rfl
    · exact (hP2_inj_m i1 j1 k1 eq).elim
    · exact (hP2_inj_m i1 j1 k1 eq.symm).elim
    · rfl
  intro a b eq
  match a, b, eq with
  | none, none, _ => rfl
  | none, some (Sum.inl (i2, j2)), eq => exact (hP1_ne_r i2 j2 eq.symm).elim
  | none, some (Sum.inr (i2, j2, k2, m2)), eq => exact (hP2_ne_r i2 j2 k2 m2 eq.symm).elim
  | some (Sum.inl (i1, j1)), none, eq => exact (hP1_ne_r i1 j1 eq).elim
  | some (Sum.inl (i1, j1)), some (Sum.inl (i2, j2)), eq =>
    obtain ⟨rfl, rfl⟩ := hP1_inj i1 j1 i2 j2 eq; rfl
  | some (Sum.inl (i1, j1)), some (Sum.inr (i2, j2, k2, m2)), eq =>
    exact (hP2_ne_P1 i2 j2 k2 m2 i1 j1 eq.symm).elim
  | some (Sum.inr (i1, j1, k1, m1)), none, eq => exact (hP2_ne_r i1 j1 k1 m1 eq).elim
  | some (Sum.inr (i1, j1, k1, m1)), some (Sum.inl (i2, j2)), eq =>
    exact (hP2_ne_P1 i1 j1 k1 m1 i2 j2 eq).elim
  | some (Sum.inr (i1, j1, k1, m1)), some (Sum.inr (i2, j2, k2, m2)), eq =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hP2_inj i1 j1 k1 m1 i2 j2 k2 m2 eq; rfl

lemma normalize_edge_tree {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    (x₀ x₁ z₀ : Fin n) (hx01 : x₀ ≠ x₁) (hx0z : R x₀ z₀ = true) (hx1z : R x₁ z₀ = true)
    (pstar : Option (Fin n))
    (hpstar : ∀ p, pstar = some p → exc R x₀ p ∧ exc R x₁ p) :
    ∃ σ τ : Equiv.Perm (Fin n),
      let R' := fun x z => R (σ x) (τ z)
      ValidInc n R' ∧ HasTree n R' ∧
      (∀ p, pstar = some p → ∀ l : Fin n, l.val < 8 → R' ⟨31, by omega⟩ l = false) := by
  classical
  -- Choose the 2 other lines on x₀ besides z₀: l24, l25
  obtain ⟨l24, l25, hl24_25, hl24_26, hl25_26, hx0_24, hx0_25⟩ :=
    two_others (h.rows x₀) hx0z
  let L0 (i : Fin 3) : Fin n := match i.val with | 0 => l24 | 1 => l25 | _ => z₀
  have hL0_inj : Function.Injective L0 := by
    intro a b e
    fin_cases a <;> fin_cases b <;> dsimp [L0] at e
    · rfl
    · exact (hl24_25 e).elim
    · exact (hl24_26 e).elim
    · exact (hl24_25 e.symm).elim
    · rfl
    · exact (hl25_26 e).elim
    · exact (hl24_26 e.symm).elim
    · exact (hl25_26 e.symm).elim
    · rfl
  have hL0_inc : ∀ i, R x₀ (L0 i) = true := by
    intro i; fin_cases i
    · exact hx0_24
    · exact hx0_25
    · exact hx0z
  -- Choose the 2 other points on l24, l25, and the 3rd point on z₀ besides x₀, x₁
  obtain ⟨p16, p17, hp16_17, hp16_20, hp17_20, h16_24, h17_24⟩ :=
    two_others (h.cols l24) hx0_24
  obtain ⟨p18, p19, hp18_19, hp18_20, hp19_20, h18_25, h19_25⟩ :=
    two_others (h.cols l25) hx0_25
  obtain ⟨p22, hp22_20, hp22_21, h22_26⟩ := h.exists_third_point hx01 hx0z hx1z
  let P1 (i : Fin 3) (j : Fin 2) : Fin n :=
    match i.val, j.val with
    | 0, 0 => p16 | 0, _ => p17
    | 1, 0 => p18 | 1, _ => p19
    | _, 0 => x₁  | _, _ => p22
  have hP1_ne : ∀ i j, P1 i j ≠ x₀ := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hp16_20
    · exact hp17_20
    · exact hp18_20
    · exact hp19_20
    · exact hx01.symm
    · exact hp22_20
  have hP1_inj_j : ∀ i, P1 i 0 ≠ P1 i 1 := by
    intro i; fin_cases i
    · exact hp16_17
    · exact hp18_19
    · exact hp22_21.symm
  have hP1_inc : ∀ i j, R (P1 i j) (L0 i) = true := by
    intro i j; fin_cases i <;> fin_cases j
    · exact h16_24
    · exact h17_24
    · exact h18_25
    · exact h19_25
    · exact hx1z
    · exact h22_26
  -- For each P1 i j, pick 2 other lines L1 i j 0, L1 i j 1 besides L0 i
  have hL1_ex : ∀ i j, ∃ a b : Fin n, a ≠ b ∧ a ≠ L0 i ∧ b ≠ L0 i ∧
      R (P1 i j) a = true ∧ R (P1 i j) b = true :=
    fun i j => two_others (h.rows (P1 i j)) (hP1_inc i j)
  let L1a (i : Fin 3) (j : Fin 2) : Fin n := Classical.choose (hL1_ex i j)
  let L1b (i : Fin 3) (j : Fin 2) : Fin n := Classical.choose (Classical.choose_spec (hL1_ex i j))
  have hL1_spec (i : Fin 3) (j : Fin 2) :
      L1a i j ≠ L1b i j ∧ L1a i j ≠ L0 i ∧ L1b i j ≠ L0 i ∧
      R (P1 i j) (L1a i j) = true ∧ R (P1 i j) (L1b i j) = true :=
    Classical.choose_spec (Classical.choose_spec (hL1_ex i j))
  let L1 (i : Fin 3) (j : Fin 2) (k : Fin 2) : Fin n := match k.val with | 0 => L1a i j | _ => L1b i j
  have hL1_ne : ∀ i j k, L1 i j k ≠ L0 i := by
    intro i j k; fin_cases k
    · exact (hL1_spec i j).2.1
    · exact (hL1_spec i j).2.2.1
  have hL1_inj_k : ∀ i j, L1 i j 0 ≠ L1 i j 1 := fun i j => (hL1_spec i j).1
  have hL1_inc : ∀ i j k, R (P1 i j) (L1 i j k) = true := by
    intro i j k; fin_cases k
    · exact (hL1_spec i j).2.2.2.1
    · exact (hL1_spec i j).2.2.2.2
  -- For each L1 i j k, pick 2 other points P2 i j k 0, P2 i j k 1 besides P1 i j
  have hP2_ex : ∀ i j k, ∃ a b : Fin n, a ≠ b ∧ a ≠ P1 i j ∧ b ≠ P1 i j ∧
      R a (L1 i j k) = true ∧ R b (L1 i j k) = true :=
    fun i j k => two_others (h.cols (L1 i j k)) (hL1_inc i j k)
  let P2a (i : Fin 3) (j k : Fin 2) : Fin n := Classical.choose (hP2_ex i j k)
  let P2b (i : Fin 3) (j k : Fin 2) : Fin n :=
    Classical.choose (Classical.choose_spec (hP2_ex i j k))
  have hP2_spec (i : Fin 3) (j k : Fin 2) :
      P2a i j k ≠ P2b i j k ∧ P2a i j k ≠ P1 i j ∧ P2b i j k ≠ P1 i j ∧
      R (P2a i j k) (L1 i j k) = true ∧ R (P2b i j k) (L1 i j k) = true :=
    Classical.choose_spec (Classical.choose_spec (hP2_ex i j k))
  let P2 (i : Fin 3) (j k m : Fin 2) : Fin n := match m.val with | 0 => P2a i j k | _ => P2b i j k
  have hP2_ne : ∀ i j k m, P2 i j k m ≠ P1 i j := by
    intro i j k m; fin_cases m
    · exact (hP2_spec i j k).2.1
    · exact (hP2_spec i j k).2.2.1
  have hP2_inj_m : ∀ i j k, P2 i j k 0 ≠ P2 i j k 1 := fun i j k => (hP2_spec i j k).1
  have hP2_inc : ∀ i j k m, R (P2 i j k m) (L1 i j k) = true := by
    intro i j k m; fin_cases m
    · exact (hP2_spec i j k).2.2.2.1
    · exact (hP2_spec i j k).2.2.2.2
  -- For the 8 points P2 2 j k m (points 23..30), pick 2 other lines Bleaf j k m 0/1
  have hB_ex : ∀ j k m, ∃ a b : Fin n, a ≠ b ∧ a ≠ L1 2 j k ∧ b ≠ L1 2 j k ∧
      R (P2 2 j k m) a = true ∧ R (P2 2 j k m) b = true :=
    fun j k m => two_others (h.rows (P2 2 j k m)) (hP2_inc 2 j k m)
  let Ba (j k m : Fin 2) : Fin n := Classical.choose (hB_ex j k m)
  let Bb (j k m : Fin 2) : Fin n := Classical.choose (Classical.choose_spec (hB_ex j k m))
  have hB_spec (j k m : Fin 2) :
      Ba j k m ≠ Bb j k m ∧ Ba j k m ≠ L1 2 j k ∧ Bb j k m ≠ L1 2 j k ∧
      R (P2 2 j k m) (Ba j k m) = true ∧ R (P2 2 j k m) (Bb j k m) = true :=
    Classical.choose_spec (Classical.choose_spec (hB_ex j k m))
  let Bleaf (j k m t : Fin 2) : Fin n := match t.val with | 0 => Ba j k m | _ => Bb j k m
  have hB_ne : ∀ j k m t, Bleaf j k m t ≠ L1 2 j k := by
    intro j k m t; fin_cases t
    · exact (hB_spec j k m).2.1
    · exact (hB_spec j k m).2.2.1
  have hB_inj_t : ∀ j k m, Bleaf j k m 0 ≠ Bleaf j k m 1 := fun j k m => (hB_spec j k m).1
  have hB_inc : ∀ j k m t, R (P2 2 j k m) (Bleaf j k m t) = true := by
    intro j k m t; fin_cases t
    · exact (hB_spec j k m).2.2.2.1
    · exact (hB_spec j k m).2.2.2.2
  -- Point map on Fin 31
  let ptF : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
    | none => x₀
    | some (Sum.inl (i, j)) => P1 i j
    | some (Sum.inr (i, j, k, m)) => P2 i j k m
  have hptF_inj : Function.Injective ptF :=
    three_layer_injective h x₀ L0 hL0_inj hL0_inc P1 hP1_ne hP1_inj_j hP1_inc
      L1 hL1_ne hL1_inj_k hL1_inc P2 hP2_ne hP2_inj_m hP2_inc
  let pt31 : Fin 31 → Fin n := ptF ∘ ptIdx
  have hpt31_inj : Function.Injective pt31 := hptF_inj.comp ptIdx_injective
  -- Line map on Fin 31 via h.transpose rooted at z₀
  let Q0 (i : Fin 3) : Fin n := match i.val with | 0 => x₀ | 1 => x₁ | _ => p22
  have hQ0_inj : Function.Injective Q0 := by
    intro a b e
    fin_cases a <;> fin_cases b <;> dsimp [Q0] at e
    · rfl
    · exact (hx01 e).elim
    · exact (hp22_20 e.symm).elim
    · exact (hx01 e.symm).elim
    · rfl
    · exact (hp22_21 e.symm).elim
    · exact (hp22_20 e).elim
    · exact (hp22_21 e).elim
    · rfl
  have hQ0_inc : ∀ i, R (Q0 i) z₀ = true := by
    intro i; fin_cases i
    · exact hx0z
    · exact hx1z
    · exact h22_26
  let LL1 (i : Fin 3) (j : Fin 2) : Fin n :=
    match i.val with
    | 0 => match j.val with | 0 => l24 | _ => l25
    | 1 => L1 2 0 j
    | _ => L1 2 1 j
  have hLL1_ne : ∀ i j, LL1 i j ≠ z₀ := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hl24_26
    · exact hl25_26
    · exact hL1_ne 2 0 0
    · exact hL1_ne 2 0 1
    · exact hL1_ne 2 1 0
    · exact hL1_ne 2 1 1
  have hLL1_inj_j : ∀ i, LL1 i 0 ≠ LL1 i 1 := by
    intro i; fin_cases i
    · exact hl24_25
    · exact hL1_inj_k 2 0
    · exact hL1_inj_k 2 1
  have hLL1_inc : ∀ i j, R (Q0 i) (LL1 i j) = true := by
    intro i j; fin_cases i <;> fin_cases j
    · exact hx0_24
    · exact hx0_25
    · exact hL1_inc 2 0 0
    · exact hL1_inc 2 0 1
    · exact hL1_inc 2 1 0
    · exact hL1_inc 2 1 1
  let QQ1 (i : Fin 3) (j k : Fin 2) : Fin n :=
    match i.val with
    | 0 => P1 ⟨j.val, by omega⟩ k
    | 1 => P2 2 0 j k
    | _ => P2 2 1 j k
  have hQQ1_ne : ∀ i j k, QQ1 i j k ≠ Q0 i := by
    intro i j k; fin_cases i
    · exact hP1_ne ⟨j.val, by omega⟩ k
    · exact hP2_ne 2 0 j k
    · exact hP2_ne 2 1 j k
  have hQQ1_inj_k : ∀ i j, QQ1 i j 0 ≠ QQ1 i j 1 := by
    intro i j; fin_cases i
    · exact hP1_inj_j ⟨j.val, by omega⟩
    · exact hP2_inj_m 2 0 j
    · exact hP2_inj_m 2 1 j
  have hQQ1_inc : ∀ i j k, R (QQ1 i j k) (LL1 i j) = true := by
    intro i j k; fin_cases i
    · fin_cases j
      · exact hP1_inc 0 k
      · exact hP1_inc 1 k
    · exact hP2_inc 2 0 j k
    · exact hP2_inc 2 1 j k
  let LL2 (i : Fin 3) (j k m : Fin 2) : Fin n :=
    match i.val with
    | 0 => L1 ⟨j.val, by omega⟩ k m
    | 1 => Bleaf 0 j k m
    | _ => Bleaf 1 j k m
  have hLL2_ne : ∀ i j k m, LL2 i j k m ≠ LL1 i j := by
    intro i j k m; fin_cases i
    · fin_cases j
      · exact hL1_ne 0 k m
      · exact hL1_ne 1 k m
    · exact hB_ne 0 j k m
    · exact hB_ne 1 j k m
  have hLL2_inj_m : ∀ i j k, LL2 i j k 0 ≠ LL2 i j k 1 := by
    intro i j k; fin_cases i
    · exact hL1_inj_k ⟨j.val, by omega⟩ k
    · exact hB_inj_t 0 j k
    · exact hB_inj_t 1 j k
  have hLL2_inc : ∀ i j k m, R (QQ1 i j k) (LL2 i j k m) = true := by
    intro i j k m; fin_cases i
    · exact hL1_inc ⟨j.val, by omega⟩ k m
    · exact hB_inc 0 j k m
    · exact hB_inc 1 j k m
  let lnF : Option (Fin 3 × Fin 2 ⊕ Fin 3 × Fin 2 × Fin 2 × Fin 2) → Fin n
    | none => z₀
    | some (Sum.inl (i, j)) => LL1 i j
    | some (Sum.inr (i, j, k, m)) => LL2 i j k m
  have hlnF_inj : Function.Injective lnF :=
    three_layer_injective h.transpose z₀ Q0 hQ0_inj hQ0_inc LL1 hLL1_ne hLL1_inj_j hLL1_inc
      QQ1 hQQ1_ne hQQ1_inj_k hQQ1_inc LL2 hLL2_ne hLL2_inj_m hLL2_inc
  let ln31 : Fin 31 → Fin n := lnF ∘ lnIdx
  have hln31_inj : Function.Injective ln31 := hlnF_inj.comp lnIdx_injective
  -- Evaluation helpers for pt31 and ln31
  have hpt_lt16 : ∀ v (hv : v < 16), pt31 ⟨v, by omega⟩ =
      P2 ⟨v / 8, by omega⟩ ⟨(v / 4) % 2, by omega⟩ ⟨(v / 2) % 2, by omega⟩ ⟨v % 2, by omega⟩ := by
    intro v hv; simp [pt31, ptF, ptIdx, hv]
  have hpt_16_19 : ∀ v (h1 : 16 ≤ v) (h2 : v < 20), pt31 ⟨v, by omega⟩ =
      P1 ⟨(v - 16) / 2, by omega⟩ ⟨(v - 16) % 2, by omega⟩ := by
    intro v h1 h2; simp [pt31, ptF, ptIdx, show ¬ (v < 16) by omega, h2]
  have hpt_23_30 : ∀ v (h1 : 23 ≤ v) (h2 : v < 31), pt31 ⟨v, by omega⟩ =
      P2 2 ⟨(v - 23) / 4, by omega⟩ ⟨((v - 23) / 2) % 2, by omega⟩ ⟨(v - 23) % 2, by omega⟩ := by
    intro v h1 h2
    simp [pt31, ptF, ptIdx, show ¬ (v < 16) by omega, show ¬ (v < 20) by omega,
      show v ≠ 20 by omega, show ¬ (v < 23) by omega]
  have hln_lt16 : ∀ v (hv : v < 16), ln31 ⟨v, by omega⟩ =
      Bleaf ⟨v / 8, by omega⟩ ⟨(v / 4) % 2, by omega⟩ ⟨(v / 2) % 2, by omega⟩ ⟨v % 2, by omega⟩ := by
    intro v hv
    simp only [ln31, Function.comp_apply, lnIdx, hv, ↓reduceDIte, lnF, LL2]
    by_cases h8 : v < 8
    · have hq0 : v / 8 = 0 := by omega
      have hq1 : 1 + v / 8 = 1 := by omega
      have hf0 : (⟨v / 8, by omega⟩ : Fin 2) = 0 := Fin.ext hq0
      rw [hq1, hf0]; rfl
    · have hq1 : v / 8 = 1 := by omega
      have hq2 : 1 + v / 8 = 2 := by omega
      have hf1 : (⟨v / 8, by omega⟩ : Fin 2) = 1 := Fin.ext hq1
      rw [hq2, hf1]; rfl
  have hln_16_23 : ∀ v (h1 : 16 ≤ v) (h2 : v < 24), ln31 ⟨v, by omega⟩ =
      L1 ⟨(v - 16) / 4, by omega⟩ ⟨((v - 16) / 2) % 2, by omega⟩ ⟨(v - 16) % 2, by omega⟩ := by
    intro v h1 h2
    simp [ln31, lnF, lnIdx, LL2, show ¬ (v < 16) by omega, h2]
  have hln_27_30 : ∀ v (h1 : 27 ≤ v) (h2 : v < 31), ln31 ⟨v, by omega⟩ =
      L1 2 ⟨(v - 27) / 2, by omega⟩ ⟨(v - 27) % 2, by omega⟩ := by
    intro v h1 h2
    simp only [ln31, Function.comp_apply, lnIdx, show ¬ (v < 16) by omega,
      show ¬ (v < 24) by omega, show ¬ (v < 26) by omega, show v ≠ 26 by omega,
      ↓reduceDIte, lnF, LL1]
    by_cases h29 : v < 29
    · have hq0 : (v - 27) / 2 = 0 := by omega
      have hq1 : 1 + (v - 27) / 2 = 1 := by omega
      have hf0 : (⟨(v - 27) / 2, by omega⟩ : Fin 2) = 0 := Fin.ext hq0
      rw [hq1, hf0]; rfl
    · have hq1 : (v - 27) / 2 = 1 := by omega
      have hq2 : 1 + (v - 27) / 2 = 2 := by omega
      have hf1 : (⟨(v - 27) / 2, by omega⟩ : Fin 2) = 1 := Fin.ext hq1
      rw [hq2, hf1]; rfl
  -- Build τ extending (i : Fin 31) ↦ ln31 i
  let embed31 (i : Fin 31) : Fin n := ⟨i.val, by omega⟩
  have hembed31_inj : Function.Injective embed31 := fun a b e =>
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair embed31 ln31 hembed31_inj hln31_inj
  -- Build σ extending pt31 (and mapping 31 ↦ p when pstar = some p)
  have hσ_ex : ∃ σ : Equiv.Perm (Fin n),
      (∀ i : Fin 31, σ (embed31 i) = pt31 i) ∧
      (∀ p, pstar = some p → σ ⟨31, by omega⟩ = p) := by
    cases hp : pstar with
    | none =>
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair embed31 pt31 hembed31_inj hpt31_inj
      exact ⟨σ, hσ, fun _ he => by cases he⟩
    | some p =>
      have hp_spec := hpstar p hp
      have hp_not_tree : ∀ i : Fin 31, pt31 i ≠ p := by
        intro i eq
        have hreach : pt31 i = x₀ ∨ linked R x₀ (pt31 i) ∨
            ∃ w, linked R x₀ w ∧ linked R w (pt31 i) := by
          dsimp only [pt31, Function.comp_apply]
          cases hidx : ptIdx i with
          | none => exact Or.inl rfl
          | some s =>
            cases s with
            | inl ab =>
              rcases ab with ⟨a, b⟩
              exact Or.inr (Or.inl ⟨(hP1_ne a b).symm, L0 a, hL0_inc a, hP1_inc a b⟩)
            | inr abcd =>
              rcases abcd with ⟨a, b, c, d⟩
              exact Or.inr (Or.inr ⟨P1 a b,
                ⟨(hP1_ne a b).symm, L0 a, hL0_inc a, hP1_inc a b⟩,
                ⟨(hP2_ne a b c d).symm, L1 a b c, hL1_inc a b c, hP2_inc a b c d⟩⟩)
        rw [eq] at hreach
        rcases hreach with h0 | h1 | ⟨w, hw1, hw2⟩
        · exact hp_spec.1.1 h0.symm
        · exact hp_spec.1.2.1 h1
        · exact hp_spec.1.2.2 w ⟨hw1, hw2⟩
      let embed32 (i : Fin 32) : Fin n := ⟨i.val, by omega⟩
      have hembed32_inj : Function.Injective embed32 := fun a b e =>
        Fin.ext (congrArg (Fin.val : Fin n → ℕ) e)
      let pt32 (i : Fin 32) : Fin n :=
        if hi : i.val < 31 then pt31 ⟨i.val, hi⟩ else p
      have hpt32_inj : Function.Injective pt32 := by
        intro a b e
        dsimp [pt32] at e
        split_ifs at e with ha hb hb
        · exact Fin.ext (congrArg (Fin.val : Fin 31 → ℕ) (hpt31_inj e))
        · exact (hp_not_tree ⟨a.val, ha⟩ e).elim
        · exact (hp_not_tree ⟨b.val, hb⟩ e.symm).elim
        · exact Fin.ext (by omega)
      obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair embed32 pt32 hembed32_inj hpt32_inj
      refine ⟨σ, fun i => ?_, fun q hq => ?_⟩
      · have h1 := hσ ⟨i.val, by omega⟩
        simpa [embed32, embed31, pt32, i.isLt] using h1
      · cases hq
        have h1 := hσ ⟨31, by omega⟩
        simpa [embed32, pt32] using h1
  obtain ⟨σ, hσ, hσ31⟩ := hσ_ex
  refine ⟨σ, τ, h.perm σ τ, ?_, ?_⟩
  · -- Verify HasTree n (fun x z => R (σ x) (τ z))
    intro x z hte
    obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
    have hσx : σ x = pt31 ⟨x.val, hx31⟩ := by
      have hxe : embed31 ⟨x.val, hx31⟩ = x := Fin.ext rfl
      exact (congrArg σ hxe.symm).trans (hσ ⟨x.val, hx31⟩)
    have hτz : τ z = ln31 ⟨z.val, hz31⟩ := by
      have hze : embed31 ⟨z.val, hz31⟩ = z := Fin.ext rfl
      exact (congrArg τ hze.symm).trans (hτ ⟨z.val, hz31⟩)
    change R (σ x) (τ z) = true
    rw [hσx, hτz]
    rcases treeEdge_cases hte with
      ⟨hx, hz | hz | hz⟩ | ⟨hx | hx, hz⟩ | ⟨hx | hx, hz⟩ |
      ⟨⟨hx1, hx2⟩, hz | hz⟩ | ⟨hx, hz⟩ | ⟨hx | hx, hz⟩ | ⟨hx, hz | hz⟩ | ⟨hx, hz | hz⟩ |
      ⟨⟨hx1, hx2⟩, hz⟩ | ⟨hz, hx⟩
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact hx0z
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz]; exact hx0_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨20, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz]; exact hx0_25
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨16, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz,
          show pt31 ⟨16, by omega⟩ = p16 by simp [pt31, ptF, ptIdx, P1]]; exact h16_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨17, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨24, by omega⟩ from Fin.ext hz,
          show pt31 ⟨17, by omega⟩ = p17 by simp [pt31, ptF, ptIdx, P1]]; exact h17_24
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨18, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz,
          show pt31 ⟨18, by omega⟩ = p18 by simp [pt31, ptF, ptIdx, P1]]; exact h18_25
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨19, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨25, by omega⟩ from Fin.ext hz,
          show pt31 ⟨19, by omega⟩ = p19 by simp [pt31, ptF, ptIdx, P1]]; exact h19_25
    · rw [hpt_16_19 x.val hx1 hx2, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨(x.val - 16) / 2, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = (x.val - 16) / 2 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val - 16) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val - 16) % 2 by omega)]
      exact hL1_inc _ _ _
    · rw [hpt_16_19 x.val hx1 hx2, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨(x.val - 16) / 2, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = (x.val - 16) / 2 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val - 16) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val - 16) % 2 by omega)]
      exact hL1_inc _ _ _
    · rw [hpt_lt16 x.val hx, hln_16_23 z.val (by omega) (by omega),
          show (⟨(z.val - 16) / 4, by omega⟩ : Fin 3) = ⟨x.val / 8, by omega⟩ from
            Fin.ext (show (z.val - 16) / 4 = x.val / 8 by omega),
          show (⟨((z.val - 16) / 2) % 2, by omega⟩ : Fin 2) = ⟨(x.val / 4) % 2, by omega⟩ from
            Fin.ext (show ((z.val - 16) / 2) % 2 = (x.val / 4) % 2 by omega),
          show (⟨(z.val - 16) % 2, by omega⟩ : Fin 2) = ⟨(x.val / 2) % 2, by omega⟩ from
            Fin.ext (show (z.val - 16) % 2 = (x.val / 2) % 2 by omega)]
      exact hP2_inc _ _ _ _
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact hx1z
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨26, by omega⟩ from Fin.ext hz]; exact h22_26
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨27, by omega⟩ from Fin.ext hz,
          show ln31 ⟨27, by omega⟩ = L1 2 0 0 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 0 0
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨21, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨28, by omega⟩ from Fin.ext hz,
          show ln31 ⟨28, by omega⟩ = L1 2 0 1 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 0 1
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨29, by omega⟩ from Fin.ext hz,
          show ln31 ⟨29, by omega⟩ = L1 2 1 0 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 1 0
    · rw [show (⟨x.val, hx31⟩ : Fin 31) = ⟨22, by omega⟩ from Fin.ext hx,
          show (⟨z.val, hz31⟩ : Fin 31) = ⟨30, by omega⟩ from Fin.ext hz,
          show ln31 ⟨30, by omega⟩ = L1 2 1 1 by simp [ln31, lnF, lnIdx, LL1]]; exact hL1_inc 2 1 1
    · rw [hpt_23_30 x.val hx1 hx2, hln_27_30 z.val (by omega) (by omega),
          show (⟨(z.val - 27) / 2, by omega⟩ : Fin 2) = ⟨(x.val - 23) / 4, by omega⟩ from
            Fin.ext (show (z.val - 27) / 2 = (x.val - 23) / 4 by omega),
          show (⟨(z.val - 27) % 2, by omega⟩ : Fin 2) = ⟨((x.val - 23) / 2) % 2, by omega⟩ from
            Fin.ext (show (z.val - 27) % 2 = ((x.val - 23) / 2) % 2 by omega)]
      exact hP2_inc 2 _ _ _
    · rw [hpt_23_30 x.val (by omega) (by omega), hln_lt16 z.val hz,
          show (⟨(x.val - 23) / 4, by omega⟩ : Fin 2) = ⟨z.val / 8, by omega⟩ from
            Fin.ext (show (x.val - 23) / 4 = z.val / 8 by omega),
          show (⟨((x.val - 23) / 2) % 2, by omega⟩ : Fin 2) = ⟨(z.val / 4) % 2, by omega⟩ from
            Fin.ext (show ((x.val - 23) / 2) % 2 = (z.val / 4) % 2 by omega),
          show (⟨(x.val - 23) % 2, by omega⟩ : Fin 2) = ⟨(z.val / 2) % 2, by omega⟩ from
            Fin.ext (show (x.val - 23) % 2 = (z.val / 2) % 2 by omega)]
      exact hB_inc _ _ _ _
  · -- When pstar = some p, point 31 = p has no edge to B0 = {0..7}
    intro p hp l hl8
    have hsp : σ ⟨31, by omega⟩ = p := hσ31 p hp
    have hexc1 : exc R x₁ p := (hpstar p hp).2
    change R (σ ⟨31, by omega⟩) (τ l) = false
    cases hinc : R (σ ⟨31, by omega⟩) (τ l)
    · rfl
    · exfalso
      rw [hsp] at hinc
      have hl31 : l.val < 31 := by omega
      have hτl : τ l = ln31 ⟨l.val, hl31⟩ := by
        have hle : embed31 ⟨l.val, hl31⟩ = l := Fin.ext rfl
        exact (congrArg τ hle.symm).trans (hτ ⟨l.val, hl31⟩)
      rw [hτl] at hinc
      let w : Fin n := pt31 ⟨23 + l.val / 2, by omega⟩
      let par : Fin n := ln31 ⟨27 + l.val / 4, by omega⟩
      have hw_ne_x1 : x₁ ≠ w := by
        have h21 : pt31 ⟨21, by omega⟩ = x₁ := rfl
        rw [← h21]
        intro e
        have hfe := congrArg Fin.val (hpt31_inj e)
        dsimp at hfe
        omega
      have hw_eq : w = P2 2 0 ⟨l.val / 4, by omega⟩ ⟨(l.val / 2) % 2, by omega⟩ := by
        dsimp [w]
        rw [hpt_23_30 (23 + l.val / 2) (by omega) (by omega),
            show (⟨(23 + l.val / 2 - 23) / 4, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show (23 + l.val / 2 - 23) / 4 = 0 by omega),
            show (⟨((23 + l.val / 2 - 23) / 2) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show ((23 + l.val / 2 - 23) / 2) % 2 = l.val / 4 by omega),
            show (⟨(23 + l.val / 2 - 23) % 2, by omega⟩ : Fin 2) = ⟨(l.val / 2) % 2, by omega⟩ from
              Fin.ext (show (23 + l.val / 2 - 23) % 2 = (l.val / 2) % 2 by omega)]
      have hpar_eq : par = L1 2 0 ⟨l.val / 4, by omega⟩ := by
        dsimp [par]
        rw [hln_27_30 (27 + l.val / 4) (by omega) (by omega),
            show (⟨(27 + l.val / 4 - 27) / 2, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show (27 + l.val / 4 - 27) / 2 = 0 by omega),
            show (⟨(27 + l.val / 4 - 27) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show (27 + l.val / 4 - 27) % 2 = l.val / 4 by omega)]
      have hl_eq : ln31 ⟨l.val, hl31⟩ = Bleaf 0 ⟨l.val / 4, by omega⟩
          ⟨(l.val / 2) % 2, by omega⟩ ⟨l.val % 2, by omega⟩ := by
        rw [hln_lt16 l.val (by omega),
            show (⟨l.val / 8, by omega⟩ : Fin 2) = 0 from
              Fin.ext (show l.val / 8 = 0 by omega),
            show (⟨(l.val / 4) % 2, by omega⟩ : Fin 2) = ⟨l.val / 4, by omega⟩ from
              Fin.ext (show (l.val / 4) % 2 = l.val / 4 by omega)]
      have hw_on_par : R w par = true := by rw [hw_eq, hpar_eq]; exact hP2_inc 2 0 _ _
      have hx1_on_par : R x₁ par = true := by rw [hpar_eq]; exact hL1_inc 2 0 _
      have hw_on_l : R w (ln31 ⟨l.val, hl31⟩) = true := by rw [hw_eq, hl_eq]; exact hB_inc 0 _ _ _
      have hw_ne_p : w ≠ p := by
        intro e
        exact hexc1.2.1 ⟨hexc1.1, par, hx1_on_par, e ▸ hw_on_par⟩
      exact hexc1.2.2 w
        ⟨⟨hw_ne_x1, par, hx1_on_par, hw_on_par⟩,
         ⟨hw_ne_p, ln31 ⟨l.val, hl31⟩, hw_on_l, hinc⟩⟩

/- ### Section 4: Saturation, half-bounds, and tree duality -/

private def treeLinePts (l : ℕ) : ℕ × ℕ × ℕ :=
  if l < 24 then (16 + (l - 16) / 2, 2 * (l - 16), 2 * (l - 16) + 1)
  else if l = 24 then (20, 16, 17)
  else if l = 25 then (20, 18, 19)
  else if l = 26 then (20, 21, 22)
  else if l = 27 then (21, 23, 24)
  else if l = 28 then (21, 25, 26)
  else if l = 29 then (22, 27, 28)
  else (22, 29, 30)

private lemma treeLinePts_spec (l : Fin 31) (hl : 16 ≤ l.val) :
    let t := treeLinePts l.val
    t.1 < 31 ∧ t.2.1 < 31 ∧ t.2.2 < 31 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    treeEdge t.1 l.val = true ∧ treeEdge t.2.1 l.val = true ∧ treeEdge t.2.2 l.val = true := by
  revert l hl
  decide

private def treePtLines (p : ℕ) : ℕ × ℕ × ℕ :=
  if p < 20 then (24 + (p - 16) / 2, 16 + 2 * (p - 16), 17 + 2 * (p - 16))
  else if p = 20 then (24, 25, 26)
  else if p = 21 then (26, 27, 28)
  else if p = 22 then (26, 29, 30)
  else (27 + (p - 23) / 2, 2 * (p - 23), 2 * (p - 23) + 1)

private lemma treePtLines_spec (p : Fin 31) (hp : 16 ≤ p.val) :
    let t := treePtLines p.val
    t.1 < 31 ∧ t.2.1 < 31 ∧ t.2.2 < 31 ∧
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    treeEdge p.val t.1 = true ∧ treeEdge p.val t.2.1 = true ∧ treeEdge p.val t.2.2 = true := by
  revert p hp
  decide

lemma internal_line_full {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l : Fin n} (hl1 : 16 ≤ l.val) (hl2 : l.val < 31) (hinc : R p l = true) :
    treeEdge p.val l.val = true := by
  have hsp := treeLinePts_spec ⟨l.val, hl2⟩ hl1
  dsimp only at hsp
  let a' : Fin n := ⟨(treeLinePts l.val).1, lt_of_lt_of_le hsp.1 (by omega)⟩
  let b' : Fin n := ⟨(treeLinePts l.val).2.1, lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c' : Fin n := ⟨(treeLinePts l.val).2.2, lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab' : a' ≠ b' := fun e => hsp.2.2.2.1 (congrArg Fin.val e)
  have hac' : a' ≠ c' := fun e => hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc' : b' ≠ c' := fun e => hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s : Finset (Fin n) := {a', b', c'}
  have hsub : s ⊆ univ.filter (fun x => R x l = true) := by
    intro x hx
    simp only [s, mem_insert, mem_singleton] at hx
    simp only [mem_filter, mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · exact ht a' l hsp.2.2.2.2.2.2.1
    · exact ht b' l hsp.2.2.2.2.2.2.2.1
    · exact ht c' l hsp.2.2.2.2.2.2.2.2
  have hcard : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
      Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  have heq : s = univ.filter (fun x => R x l = true) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h.cols l])
  have hp : p ∈ s := by rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hinc⟩
  simp only [s, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2

lemma internal_point_full {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l : Fin n} (hp1 : 16 ≤ p.val) (hp2 : p.val < 31) (hinc : R p l = true) :
    treeEdge p.val l.val = true := by
  have hsp := treePtLines_spec ⟨p.val, hp2⟩ hp1
  dsimp only at hsp
  let a' : Fin n := ⟨(treePtLines p.val).1, lt_of_lt_of_le hsp.1 (by omega)⟩
  let b' : Fin n := ⟨(treePtLines p.val).2.1, lt_of_lt_of_le hsp.2.1 (by omega)⟩
  let c' : Fin n := ⟨(treePtLines p.val).2.2, lt_of_lt_of_le hsp.2.2.1 (by omega)⟩
  have hab' : a' ≠ b' := fun e => hsp.2.2.2.1 (congrArg Fin.val e)
  have hac' : a' ≠ c' := fun e => hsp.2.2.2.2.1 (congrArg Fin.val e)
  have hbc' : b' ≠ c' := fun e => hsp.2.2.2.2.2.1 (congrArg Fin.val e)
  let s : Finset (Fin n) := {a', b', c'}
  have hsub : s ⊆ univ.filter (fun z => R p z = true) := by
    intro z hz
    simp only [s, mem_insert, mem_singleton] at hz
    simp only [mem_filter, mem_univ, true_and]
    rcases hz with rfl | rfl | rfl
    · exact ht p a' hsp.2.2.2.2.2.2.1
    · exact ht p b' hsp.2.2.2.2.2.2.2.1
    · exact ht p c' hsp.2.2.2.2.2.2.2.2
  have hcard : s.card = 3 := by
    dsimp [s]
    rw [Finset.card_insert_of_notMem (by simp [hab', hac']),
      Finset.card_insert_of_notMem (by simp [hbc']), Finset.card_singleton]
  have heq : s = univ.filter (fun z => R p z = true) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard, h.rows p])
  have hl : l ∈ s := by rw [heq]; exact mem_filter.mpr ⟨mem_univ _, hinc⟩
  simp only [s, mem_insert, mem_singleton] at hl
  rcases hl with rfl | rfl | rfl
  · exact hsp.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.1
  · exact hsp.2.2.2.2.2.2.2.2

lemma half_bound_L {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {p l1 l2 : Fin n} (hp : p.val < 16 ∨ 31 ≤ p.val)
    (hl1 : l1.val < 16) (hl2 : l2.val < 16) (hsame : l1.val / 8 = l2.val / 8)
    (h1 : R p l1 = true) (h2 : R p l2 = true) : l1 = l2 := by
  by_contra hne
  let q1 : Fin n := ⟨23 + l1.val / 2, by omega⟩
  let q2 : Fin n := ⟨23 + l2.val / 2, by omega⟩
  let m1 : Fin n := ⟨27 + l1.val / 4, by omega⟩
  let m2 : Fin n := ⟨27 + l2.val / 4, by omega⟩
  let r0 : Fin n := ⟨21 + l1.val / 8, by omega⟩
  have hq1l1 : R q1 l1 = true := ht q1 l1 (by unfold treeEdge; simp [q1, hl1])
  have hq2l2 : R q2 l2 = true := ht q2 l2 (by unfold treeEdge; simp [q2, hl2])
  have hq1m1 : R q1 m1 = true := ht q1 m1 (by
    unfold treeEdge
    have h1' : 23 ≤ q1.val ∧ q1.val < 31 := by dsimp [q1]; omega
    have h2' : m1.val = 27 + (q1.val - 23) / 2 := by dsimp [q1, m1]; omega
    simp [h1', h2'])
  have hq2m2 : R q2 m2 = true := ht q2 m2 (by
    unfold treeEdge
    have h1' : 23 ≤ q2.val ∧ q2.val < 31 := by dsimp [q2]; omega
    have h2' : m2.val = 27 + (q2.val - 23) / 2 := by dsimp [q2, m2]; omega
    simp [h1', h2'])
  have hr0m1 : R r0 m1 = true := ht r0 m1 (by
    unfold treeEdge
    have hr : (r0.val = 21 ∧ (m1.val = 27 ∨ m1.val = 28)) ∨
        (r0.val = 22 ∧ (m1.val = 29 ∨ m1.val = 30)) := by dsimp [r0, m1]; omega
    rcases hr with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ <;> simp [h1', h2'])
  have hr0m2 : R r0 m2 = true := ht r0 m2 (by
    unfold treeEdge
    have hr : (r0.val = 21 ∧ (m2.val = 27 ∨ m2.val = 28)) ∨
        (r0.val = 22 ∧ (m2.val = 29 ∨ m2.val = 30)) := by dsimp [r0, m2]; omega
    rcases hr with ⟨h1', h2' | h2'⟩ | ⟨h1', h2' | h2'⟩ <;> simp [h1', h2'])
  have hpq1 : p ≠ q1 := fun e => by have := congrArg Fin.val e; dsimp [q1] at this; omega
  have hpq2 : p ≠ q2 := fun e => by have := congrArg Fin.val e; dsimp [q2] at this; omega
  have hpr0 : p ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [r0] at this; omega
  have hq1r0 : q1 ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [q1, r0] at this; omega
  have hq2r0 : q2 ≠ r0 := fun e => by have := congrArg Fin.val e; dsimp [q2, r0] at this; omega
  by_cases hq : q1 = q2
  · exact h.no_4cycle hpq1 hne h1 hq1l1 h2 (hq.symm ▸ hq2l2)
  · by_cases hm : m1 = m2
    · have hl1m1 : l1 ≠ m1 := fun e => by have := congrArg Fin.val e; dsimp [m1] at this; omega
      exact h.no_6cycle hpq1 hpq2 hq hl1m1 h1 hq1l1 hq1m1 (hm.symm ▸ hq2m2) hq2l2 h2
    · exact h.no_8cycle hpr0 hpq1 hq1r0.symm hpq2 hq2r0.symm hq
        h1 hq1l1 hq1m1 hr0m1 hr0m2 hq2m2 hq2l2 h2

private def dualPVal (x : ℕ) : ℕ :=
  if x < 16 ∨ 31 ≤ x then x
  else if x = 20 then 26
  else if x ≤ 19 then x + 11
  else if x ≤ 22 then x + 3
  else x - 7

private def dualLVal (z : ℕ) : ℕ :=
  if z < 16 ∨ 31 ≤ z then z
  else if z = 26 then 20
  else if z ≤ 23 then z + 7
  else if z ≤ 25 then z - 3
  else z - 11

private def dualPEquiv (n : ℕ) (hn : 32 ≤ n) : Equiv.Perm (Fin n) where
  toFun x := ⟨dualPVal x.val, by dsimp [dualPVal]; split_ifs <;> omega⟩
  invFun z := ⟨dualLVal z.val, by dsimp [dualLVal]; split_ifs <;> omega⟩
  left_inv x := by
    apply Fin.ext
    dsimp [dualPVal, dualLVal]
    split_ifs <;> omega
  right_inv z := by
    apply Fin.ext
    dsimp [dualPVal, dualLVal]
    split_ifs <;> omega

private lemma dualPEquiv_fix {n : ℕ} (hn : 32 ≤ n) (x : Fin n) (hx : x.val < 16 ∨ 31 ≤ x.val) :
    dualPEquiv n hn x = x := by
  apply Fin.ext
  change dualPVal x.val = x.val
  unfold dualPVal
  exact if_pos hx

private lemma dualPEquiv_symm_fix {n : ℕ} (hn : 32 ≤ n) (z : Fin n) (hz : z.val < 16 ∨ 31 ≤ z.val) :
    (dualPEquiv n hn).symm z = z := by
  apply Fin.ext
  change dualLVal z.val = z.val
  unfold dualLVal
  exact if_pos hz

private lemma dual_treeEdge (x z : Fin 31) :
    treeEdge (dualLVal z.val) (dualPVal x.val) = treeEdge x.val z.val := by
  revert x z
  decide

private lemma ValidInc.dual_tree {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R) :
    let d := dualPEquiv n hn
    let R' := fun x z => R (d.symm z) (d x)
    ValidInc n R' ∧ HasTree n R' := by
  let d := dualPEquiv n hn
  refine ⟨(h.transpose).perm d d.symm, ?_⟩
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
  apply ht (d.symm z) (d x)
  exact (dual_treeEdge ⟨x.val, hx31⟩ ⟨z.val, hz31⟩).trans hte

lemma half_bound_P {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    {l p1 p2 : Fin n} (hl : l.val < 16 ∨ 31 ≤ l.val)
    (hp1 : p1.val < 16) (hp2 : p2.val < 16) (hsame : p1.val / 8 = p2.val / 8)
    (h1 : R p1 l = true) (h2 : R p2 l = true) : p1 = p2 := by
  obtain ⟨hdv, hdt⟩ := h.dual_tree hn ht
  have hdl := dualPEquiv_fix hn l hl
  have hdp1 := dualPEquiv_symm_fix hn p1 (Or.inl hp1)
  have hdp2 := dualPEquiv_symm_fix hn p2 (Or.inl hp2)
  exact half_bound_L hn hdv hdt hl hp1 hp2 hsame
    (by rw [hdp1, hdl]; exact h1) (by rw [hdp2, hdl]; exact h2)

lemma excess_deg_ge {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R) (ht : HasTree n R)
    (p : Fin n) (hp : 31 ≤ p.val) :
    1 ≤ (univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R p l = true)).card := by
  let S := univ.filter (fun l : Fin n => R p l = true)
  let S0 := S.filter (fun l => l.val < 8)
  let S1 := S.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
  let SE := univ.filter (fun l : Fin n => 31 ≤ l.val ∧ R p l = true)
  have hsub : S ⊆ S0 ∪ (S1 ∪ SE) := by
    intro l hl
    have hRl : R p l = true := (mem_filter.mp hl).2
    by_cases hl16 : l.val < 16
    · by_cases hl8 : l.val < 8
      · exact mem_union_left _ (mem_filter.mpr ⟨hl, hl8⟩)
      · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩))
    · by_cases hl31 : l.val < 31
      · have ⟨hp31, _⟩ := treeEdge_lt_31 (internal_line_full hn h ht (by omega) hl31 hRl)
        omega
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by omega, hRl⟩))
  have hS0 : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact half_bound_L hn h ht (Or.inr hp) (by omega) (by omega) (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
    have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
    exact half_bound_L hn h ht (Or.inr hp) ha'.2.2 hb'.2.2 (by omega)
      (mem_filter.mp ha'.1).2 (mem_filter.mp hb'.1).2
  have hle : 3 ≤ S0.card + S1.card + SE.card := by
    calc 3 = S.card := (h.rows p).symm
      _ ≤ (S0 ∪ (S1 ∪ SE)).card := Finset.card_le_card hsub
      _ ≤ S0.card + (S1 ∪ SE).card := Finset.card_union_le _ _
      _ ≤ S0.card + (S1.card + SE.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ = S0.card + S1.card + SE.card := by omega
  change 1 ≤ SE.card
  omega

def liftTail4 (ρ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 35) where
  toFun x := if hx : 31 ≤ x.val then ⟨31 + (ρ ⟨x.val - 31, by omega⟩).val, by omega⟩ else x
  invFun x := if hx : 31 ≤ x.val then ⟨31 + (ρ.symm ⟨x.val - 31, by omega⟩).val, by omega⟩ else x
  left_inv x := by
    apply Fin.ext
    by_cases hx : 31 ≤ x.val
    · have h1 : 31 ≤ 31 + (ρ ⟨x.val - 31, by omega⟩).val := by omega
      simp only [hx, ↓reduceDIte, h1]
      have h2 : (⟨31 + (ρ ⟨x.val - 31, by omega⟩).val - 31, by omega⟩ : Fin 4) =
          ρ ⟨x.val - 31, by omega⟩ :=
        Fin.ext (show 31 + (ρ ⟨x.val - 31, by omega⟩).val - 31 = (ρ ⟨x.val - 31, by omega⟩).val by omega)
      rw [h2, ρ.symm_apply_apply]
      dsimp; omega
    · simp [hx]
  right_inv x := by
    apply Fin.ext
    by_cases hx : 31 ≤ x.val
    · have h1 : 31 ≤ 31 + (ρ.symm ⟨x.val - 31, by omega⟩).val := by omega
      simp only [hx, ↓reduceDIte, h1]
      have h2 : (⟨31 + (ρ.symm ⟨x.val - 31, by omega⟩).val - 31, by omega⟩ : Fin 4) =
          ρ.symm ⟨x.val - 31, by omega⟩ :=
        Fin.ext (show 31 + (ρ.symm ⟨x.val - 31, by omega⟩).val - 31 = (ρ.symm ⟨x.val - 31, by omega⟩).val by omega)
      rw [h2, ρ.apply_symm_apply]
      dsimp; omega
    · simp [hx]

lemma liftTail4_lt (ρ : Equiv.Perm (Fin 4)) (x : Fin 35) (hx : x.val < 31) :
    liftTail4 ρ x = x := by
  apply Fin.ext
  dsimp [liftTail4]
  simp [show ¬ (31 ≤ x.val) by omega]

lemma liftTail4_ge (ρ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    liftTail4 ρ ⟨31 + i.val, by omega⟩ = ⟨31 + (ρ i).val, by omega⟩ := by
  apply Fin.ext
  dsimp [liftTail4]
  have h31 : 31 ≤ 31 + i.val := by omega
  simp only [h31, ↓reduceDIte]
  have hi : (⟨31 + i.val - 31, by omega⟩ : Fin 4) = i :=
    Fin.ext (show 31 + i.val - 31 = i.val by omega)
  rw [hi]

lemma hasTree_liftTail4 {R : Fin 35 → Fin 35 → Bool} (ht : HasTree 35 R)
    (σ τ : Equiv.Perm (Fin 4)) :
    HasTree 35 (fun x z => R (liftTail4 σ x) (liftTail4 τ z)) := by
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeEdge_lt_31 hte
  change R (liftTail4 σ x) (liftTail4 τ z) = true
  rw [liftTail4_lt σ x hx31, liftTail4_lt τ z hz31]
  exact ht x z hte

/-- Every leftover line of a normalized tree meets at least one leftover point.
The row version is the generic half-tree bound of Oceanswave. -/
theorem excessLinePositive {R : Fin 35 → Fin 35 → Bool}
    (h : ValidInc 35 R) (ht : HasTree 35 R) (z : Fin 35) (hz : 31 ≤ z.val) :
    1 ≤ (univ.filter (fun x : Fin 35 => 31 ≤ x.val ∧ R x z = true)).card := by
  have hn : 32 ≤ 35 := by decide
  obtain ⟨hd, hdt⟩ := h.dual_tree hn ht
  have pos := excess_deg_ge hn hd hdt z hz
  have eq :
      (univ.filter (fun x : Fin 35 => 31 ≤ x.val ∧
        R ((dualPEquiv 35 hn).symm x) (dualPEquiv 35 hn z) = true)) =
      (univ.filter (fun x : Fin 35 => 31 ≤ x.val ∧ R x z = true)) := by
    ext x
    by_cases hx : 31 ≤ x.val
    · simp [hx, dualPEquiv_symm_fix hn x (Or.inr hx), dualPEquiv_fix hn z (Or.inr hz)]
    · simp [hx]
  exact eq ▸ pos

/-- A labeling of the 31+31 edge tree leaving four points and four lines.
It retains the two permutations, which are needed to return a model witness
to the original incidence matrix. -/
theorem normalize35 {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R) :
    ∃ σ τ : Equiv.Perm (Fin 35),
      let S := fun x z => R (σ x) (τ z)
      ValidInc 35 S ∧ HasTree 35 S ∧
      (∀ x : Fin 35, 31 ≤ x.val →
        1 ≤ (univ.filter (fun z : Fin 35 => 31 ≤ z.val ∧ S x z = true)).card) ∧
      (∀ z : Fin 35, 31 ≤ z.val →
        1 ≤ (univ.filter (fun x : Fin 35 => 31 ≤ x.val ∧ S x z = true)).card) := by
  have hex : ∃ z : Fin 35, R 0 z = true := by
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [h.rows 0]; decide)
    exact ⟨z, (Finset.mem_filter.mp hz).2⟩
  obtain ⟨z, hz⟩ := hex
  obtain ⟨x, _, _, hx, _, hxz, _⟩ := two_others (h.cols z) hz
  obtain ⟨σ, τ, hs, ht, _⟩ := normalize_edge_tree (by decide) h 0 x z hx.symm hz hxz none
    (fun _ he => by cases he)
  exact ⟨σ, τ, hs, ht, excess_deg_ge (by decide) hs ht, excessLinePositive hs ht⟩

/-- Three listed incidences in every row of one model, allowing independent
point/line permutations and the bipartition interchange of the registered goal. -/
def Supports (b c : Fin 3 → Vector (Fin 35) 35) (R : Fin 35 → Fin 35 → Bool) : Prop :=
  ∃ t : Fin 3, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin 35), ∀ x y : Fin 35,
    y = x ∨ y = (b t).get x ∨ y = (c t).get x →
      (if flip then R (p y) (l x) else R (p x) (l y)) = true

theorem supports_of_relabel {b c : Fin 3 → Vector (Fin 35) 35} {R : Fin 35 → Fin 35 → Bool}
    (σ τ : Equiv.Perm (Fin 35)) (hs : Supports b c (fun x z => R (σ x) (τ z))) :
    Supports b c R := by
  obtain ⟨t, flip, p, l, h⟩ := hs
  exact ⟨t, flip, p.trans σ, l.trans τ, fun x y hxy => h x y hxy⟩

theorem supports_of_transpose {b c : Fin 3 → Vector (Fin 35) 35} {R : Fin 35 → Fin 35 → Bool}
    (hs : Supports b c (fun x z => R z x)) : Supports b c R := by
  obtain ⟨t, flip, p, l, h⟩ := hs
  cases flip with
  | false => exact ⟨t, true, l, p, fun x y hxy => h x y hxy⟩
  | true => exact ⟨t, false, l, p, fun x y hxy => h x y hxy⟩

/-- The four excess coordinates in the canonical 35-by-35 incidence matrix. -/
def excessIndex (i : Fin 4) : Fin 35 := ⟨31 + i.val, by omega⟩

theorem excessIndex_injective : Function.Injective excessIndex := by
  intro i j e
  have k := congrArg Fin.val e
  apply Fin.ext
  change 31 + i.val = 31 + j.val at k
  omega

private theorem excessIndex_ne {i j : Fin 4} (h : i ≠ j) : excessIndex i ≠ excessIndex j :=
  fun eq => h (excessIndex_injective eq)

private theorem excessIndex_ge (i : Fin 4) : 31 ≤ (excessIndex i).val := by
  dsimp [excessIndex]
  omega

private theorem exists_excessIndex {x : Fin 35} (hx : 31 ≤ x.val) :
    ∃ i : Fin 4, excessIndex i = x := by
  refine ⟨⟨x.val - 31, by omega⟩, Fin.ext ?_⟩
  change 31 + (x.val - 31) = x.val
  omega

/-- Entry (i,j) is bit 4*i+j in the enumerator's 16-bit mask. -/
def tailBlock (R : Fin 35 → Fin 35 → Bool) (i j : Fin 4) : Bool :=
  R (excessIndex i) (excessIndex j)

theorem tailBlock_relabel (R : Fin 35 → Fin 35 → Bool) (σ τ : Equiv.Perm (Fin 4))
    (i j : Fin 4) :
    tailBlock (fun x z => R (liftTail4 σ x) (liftTail4 τ z)) i j =
      tailBlock R (σ i) (τ j) := by
  exact congrArg₂ R (liftTail4_ge σ i) (liftTail4_ge τ j)

/-- Finite conditions on a normalized excess matrix. Rows and columns have
degree between one and three. The other fields forbid 4-, 6- and 8-cycles. -/
structure TailLaws (M : Fin 4 → Fin 4 → Bool) : Prop where
  rows : ∀ x, ∃ z, M x z = true
  cols : ∀ z, ∃ x, M x z = true
  rowMissing : ∀ x, ¬ (M x 0 = true ∧ M x 1 = true ∧ M x 2 = true ∧ M x 3 = true)
  colMissing : ∀ z, ¬ (M 0 z = true ∧ M 1 z = true ∧ M 2 z = true ∧ M 3 z = true)
  no4 : ∀ {x y a b}, x ≠ y → a ≠ b →
    M x a = true → M y a = true → M x b = true → M y b = true → False
  no6 : ∀ {x y w a b c}, x ≠ y → x ≠ w → y ≠ w → a ≠ b →
    M x a = true → M y a = true → M y b = true → M w b = true →
    M w c = true → M x c = true → False
  no8 : ∀ {x y u v a b c d}, x ≠ y → x ≠ u → y ≠ u → x ≠ v → y ≠ v → u ≠ v →
    M x a = true → M u a = true → M u b = true → M y b = true →
    M y c = true → M v c = true → M v d = true → M x d = true → False

private theorem tailRowMissing {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R)
    (x : Fin 35) : ¬ (R x (excessIndex 0) = true ∧ R x (excessIndex 1) = true ∧
      R x (excessIndex 2) = true ∧ R x (excessIndex 3) = true) := by
  rintro ⟨a, b, c, d⟩
  exact h.not_four_lines (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) a b c d

theorem tailLaws {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R) (ht : HasTree 35 R) :
    TailLaws (tailBlock R) where
  rows i := by
    have deg := excess_deg_ge (by decide : 32 ≤ 35) h ht (excessIndex i) (excessIndex_ge i)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one deg)
    obtain ⟨hz', hR⟩ := (mem_filter.mp hz).2
    obtain ⟨j, rfl⟩ := exists_excessIndex hz'
    exact ⟨j, hR⟩
  cols j := by
    have deg := excessLinePositive h ht (excessIndex j) (excessIndex_ge j)
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one deg)
    obtain ⟨hx', hR⟩ := (mem_filter.mp hx).2
    obtain ⟨i, rfl⟩ := exists_excessIndex hx'
    exact ⟨i, hR⟩
  rowMissing i := tailRowMissing h (excessIndex i)
  colMissing j := tailRowMissing h.transpose (excessIndex j)
  no4 hxy hab e1 e2 e3 e4 := h.no_4cycle
    (excessIndex_ne hxy) (excessIndex_ne hab) e1 e2 e3 e4
  no6 hxy hxw hyw hab e1 e2 e3 e4 e5 e6 := h.no_6cycle
    (excessIndex_ne hxy) (excessIndex_ne hxw) (excessIndex_ne hyw) (excessIndex_ne hab)
    e1 e2 e3 e4 e5 e6
  no8 hxy hxu hyu hxv hyv huv e1 e2 e3 e4 e5 e6 e7 e8 := h.no_8cycle
    (excessIndex_ne hxy) (excessIndex_ne hxu) (excessIndex_ne hyu)
    (excessIndex_ne hxv) (excessIndex_ne hyv) (excessIndex_ne huv)
    e1 e2 e3 e4 e5 e6 e7 e8

end Erdos64Cage35

/-!
# The 22 residual incidence masks for the 70-vertex cage problem

Coordinates match the canonical edge tree. For each of the 65,536 labelled
four-by-four masks a small certificate gives either a forbidden configuration
or a pair of permutations explicitly exhibiting its representative.
-/

namespace Erdos64Cage35.TailCatalogue


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
abbrev Block := Fin 4 → Fin 4 → Bool

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def maskBlock (m : Nat) : Block := fun i j => m.testBit (4 * i.val + j.val)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def rowCode (r : Fin 4 → Bool) : Fin 16 :=
  ⟨(if r 0 then 1 else 0) + (if r 1 then 2 else 0) +
   (if r 2 then 4 else 0) + (if r 3 then 8 else 0), by split_ifs <;> decide⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def readRows (a b c d : Fin 16) : Block :=
  fun i j => ( (![a, b, c, d] i : Fin 16).val).testBit j.val

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem readCode (r : Fin 4 → Bool) (j : Fin 4) :
    (rowCode r).val.testBit j.val = r j := by
  have bits : ∀ (a b c d : Bool) (k : Fin 4),
      (rowCode (![a,b,c,d] : Fin 4 → Bool)).val.testBit k.val =
        (![a,b,c,d] : Fin 4 → Bool) k := by decide
  calc
    _ = (![r 0,r 1,r 2,r 3] : Fin 4 → Bool) j := bits _ _ _ _ j
    _ = r j := by fin_cases j <;> rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem readRows_exact (M : Block) :
    readRows (rowCode (M 0)) (rowCode (M 1)) (rowCode (M 2)) (rowCode (M 3)) = M := by
  funext i j
  fin_cases i <;> exact readCode _ j


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def images : Vector (Vector (Fin 4) 4) 24 :=
  #v[#v[0,1,2,3],#v[0,1,3,2],#v[0,2,1,3],#v[0,2,3,1],#v[0,3,1,2],#v[0,3,2,1],#v[1,0,2,3],#v[1,0,3,2],#v[1,2,0,3],#v[1,2,3,0],#v[1,3,0,2],#v[1,3,2,0],#v[2,0,1,3],#v[2,0,3,1],#v[2,1,0,3],#v[2,1,3,0],#v[2,3,0,1],#v[2,3,1,0],#v[3,0,1,2],#v[3,0,2,1],#v[3,1,0,2],#v[3,1,2,0],#v[3,2,0,1],#v[3,2,1,0]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def image (p : Fin 24) (i : Fin 4) : Fin 4 := (images.get p).get i

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def invIndex (p : Fin 24) : Fin 24 := (#v[0,1,2,4,3,5,6,7,12,18,13,19,8,10,14,20,16,22,9,11,15,21,17,23] : Vector (Fin 24) 24).get p

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem image_inverses : ∀ (p : Fin 24) (i : Fin 4),
  image (invIndex p) (image p i) = i ∧ image p (image (invIndex p) i) = i := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def representatives : Vector Nat 22 := #v[4382,4396,4397,4398,4412,4414,4458,4459,4668,4669,4680,4681,4683,4697,4698,4699,4700,4702,4732,4954,4970,4972]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def rep (k : Fin 22) : Nat := representatives.get k

/- Every row and column reordering is a concrete permutation, certified
using its inverse in the lexicographic list of four-symbol permutations. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def perm (k : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := image k
  invFun := image (invIndex k)
  left_inv := fun i => (image_inverses k i).1
  right_inv := fun i => (image_inverses k i).2

/- A canonical representative with explicit isomorphisms of both colors. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def InCatalogue (M : Block) : Prop :=
  ∃ p q : Equiv.Perm (Fin 4), ∃ k : Fin 22, ∀ i j, M (p i) (q j) = maskBlock (rep k) i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private inductive Rule
  | emptyR (x : Fin 4)
  | emptyC (z : Fin 4)
  | fullR (x : Fin 4)
  | fullC (z : Fin 4)
  | cycle4 (x y a b : Fin 4)
  | cycle6 (x y w a b c : Fin 4)
  | cycle8 (x y u v a b c d : Fin 4)
  | model (p q : Fin 24) (k : Fin 22)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def Matches (M : Block) : Rule → Prop
  | .emptyR x => ∀ j, M x j = false
  | .emptyC z => ∀ i, M i z = false
  | .fullR x => M x 0 = true ∧ M x 1 = true ∧ M x 2 = true ∧ M x 3 = true
  | .fullC z => M 0 z = true ∧ M 1 z = true ∧ M 2 z = true ∧ M 3 z = true
  | .cycle4 x y a b => x ≠ y ∧ a ≠ b ∧ M x a = true ∧ M y a = true ∧
      M x b = true ∧ M y b = true
  | .cycle6 x y w a b c => x ≠ y ∧ x ≠ w ∧ y ≠ w ∧ a ≠ b ∧
      M x a = true ∧ M y a = true ∧ M y b = true ∧ M w b = true ∧
      M w c = true ∧ M x c = true
  | .cycle8 x y u v a b c d => x ≠ y ∧ x ≠ u ∧ y ≠ u ∧ x ≠ v ∧ y ≠ v ∧ u ≠ v ∧
      M x a = true ∧ M u a = true ∧ M u b = true ∧ M y b = true ∧
      M y c = true ∧ M v c = true ∧ M v d = true ∧ M x d = true
  | .model p q k => ∀ i j, M (image p i) (image q j) = maskBlock (rep k) i j

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private instance (M : Block) (r : Rule) : Decidable (Matches M r) := by
  cases r <;> unfold Matches <;> infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem matched {M : Block} (h : TailLaws M) (r : Rule) (ok : Matches M r) :
    InCatalogue M := by
  cases r with
  | emptyR x =>
    obtain ⟨j, hj⟩ := h.rows x
    have hf := ok j
    rw [hj] at hf
    contradiction
  | emptyC z =>
    obtain ⟨i, hi⟩ := h.cols z
    have hf := ok i
    rw [hi] at hf
    contradiction
  | fullR x => exact (h.rowMissing x ok).elim
  | fullC z => exact (h.colMissing z ok).elim
  | cycle4 x y a b =>
    obtain ⟨ne1, ne2, e1, e2, e3, e4⟩ := ok
    exact (h.no4 ne1 ne2 e1 e2 e3 e4).elim
  | cycle6 x y w a b c =>
    obtain ⟨ne1, ne2, ne3, ne4, e1, e2, e3, e4, e5, e6⟩ := ok
    exact (h.no6 ne1 ne2 ne3 ne4 e1 e2 e3 e4 e5 e6).elim
  | cycle8 x y u v a b c d =>
    obtain ⟨ne1, ne2, ne3, ne4, ne5, ne6, e1, e2, e3, e4, e5, e6, e7, e8⟩ := ok
    exact (h.no8 ne1 ne2 ne3 ne4 ne5 ne6 e1 e2 e3 e4 e5 e6 e7 e8).elim
  | model p q k => exact ⟨perm p, perm q, k, ok⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def badRules : Array Rule :=
  #[.emptyR 0,
    .emptyC 0,
    .fullR 0,
    .fullC 0,
    .emptyR 1,
    .emptyC 1,
    .fullR 1,
    .fullC 1,
    .emptyR 2,
    .emptyC 2,
    .fullR 2,
    .fullC 2,
    .emptyR 3,
    .emptyC 3,
    .fullR 3,
    .fullC 3,
    .cycle4 0 1 0 1,
    .cycle4 0 1 0 2,
    .cycle4 0 1 0 3,
    .cycle4 0 1 1 2,
    .cycle4 0 1 1 3,
    .cycle4 0 1 2 3,
    .cycle4 0 2 0 1,
    .cycle4 0 2 0 2,
    .cycle4 0 2 0 3,
    .cycle4 0 2 1 2,
    .cycle4 0 2 1 3,
    .cycle4 0 2 2 3,
    .cycle4 0 3 0 1,
    .cycle4 0 3 0 2,
    .cycle4 0 3 0 3,
    .cycle4 0 3 1 2,
    .cycle4 0 3 1 3,
    .cycle4 0 3 2 3,
    .cycle4 1 2 0 1,
    .cycle4 1 2 0 2,
    .cycle4 1 2 0 3,
    .cycle4 1 2 1 2,
    .cycle4 1 2 1 3,
    .cycle4 1 2 2 3,
    .cycle4 1 3 0 1,
    .cycle4 1 3 0 2,
    .cycle4 1 3 0 3,
    .cycle4 1 3 1 2,
    .cycle4 1 3 1 3,
    .cycle4 1 3 2 3,
    .cycle4 2 3 0 1,
    .cycle4 2 3 0 2,
    .cycle4 2 3 0 3,
    .cycle4 2 3 1 2,
    .cycle4 2 3 1 3,
    .cycle4 2 3 2 3,
    .cycle6 0 1 2 0 1 2,
    .cycle6 0 1 2 0 1 3,
    .cycle6 0 1 2 0 2 1,
    .cycle6 0 1 2 0 2 3,
    .cycle6 0 1 2 0 3 1,
    .cycle6 0 1 2 0 3 2,
    .cycle6 0 1 2 1 0 2,
    .cycle6 0 1 2 1 0 3,
    .cycle6 0 1 2 1 2 0,
    .cycle6 0 1 2 1 2 3,
    .cycle6 0 1 2 1 3 0,
    .cycle6 0 1 2 1 3 2,
    .cycle6 0 1 2 2 0 1,
    .cycle6 0 1 2 2 0 3,
    .cycle6 0 1 2 2 1 0,
    .cycle6 0 1 2 2 1 3,
    .cycle6 0 1 2 2 3 0,
    .cycle6 0 1 2 2 3 1,
    .cycle6 0 1 2 3 0 1,
    .cycle6 0 1 2 3 0 2,
    .cycle6 0 1 2 3 1 0,
    .cycle6 0 1 2 3 1 2,
    .cycle6 0 1 2 3 2 0,
    .cycle6 0 1 2 3 2 1,
    .cycle6 0 1 3 0 1 2,
    .cycle6 0 1 3 0 1 3,
    .cycle6 0 1 3 0 2 1,
    .cycle6 0 1 3 0 2 3,
    .cycle6 0 1 3 0 3 1,
    .cycle6 0 1 3 0 3 2,
    .cycle6 0 1 3 1 0 2,
    .cycle6 0 1 3 1 0 3,
    .cycle6 0 1 3 1 2 0,
    .cycle6 0 1 3 1 2 3,
    .cycle6 0 1 3 1 3 0,
    .cycle6 0 1 3 1 3 2,
    .cycle6 0 1 3 2 0 1,
    .cycle6 0 1 3 2 0 3,
    .cycle6 0 1 3 2 1 0,
    .cycle6 0 1 3 2 1 3,
    .cycle6 0 1 3 2 3 0,
    .cycle6 0 1 3 2 3 1,
    .cycle6 0 1 3 3 0 1,
    .cycle6 0 1 3 3 0 2,
    .cycle6 0 1 3 3 1 0,
    .cycle6 0 1 3 3 1 2,
    .cycle6 0 1 3 3 2 0,
    .cycle6 0 1 3 3 2 1,
    .cycle6 0 2 3 0 1 2,
    .cycle6 0 2 3 0 1 3,
    .cycle6 0 2 3 0 2 1,
    .cycle6 0 2 3 0 2 3,
    .cycle6 0 2 3 0 3 1,
    .cycle6 0 2 3 0 3 2,
    .cycle6 0 2 3 1 0 2,
    .cycle6 0 2 3 1 0 3,
    .cycle6 0 2 3 1 2 0,
    .cycle6 0 2 3 1 2 3,
    .cycle6 0 2 3 1 3 0,
    .cycle6 0 2 3 1 3 2,
    .cycle6 0 2 3 2 0 1,
    .cycle6 0 2 3 2 0 3,
    .cycle6 0 2 3 2 1 0,
    .cycle6 0 2 3 2 1 3,
    .cycle6 0 2 3 2 3 0,
    .cycle6 0 2 3 2 3 1,
    .cycle6 0 2 3 3 0 1,
    .cycle6 0 2 3 3 0 2,
    .cycle6 0 2 3 3 1 0,
    .cycle6 0 2 3 3 1 2,
    .cycle6 0 2 3 3 2 0,
    .cycle6 0 2 3 3 2 1,
    .cycle6 1 2 3 0 1 2,
    .cycle6 1 2 3 0 1 3,
    .cycle6 1 2 3 0 2 1,
    .cycle6 1 2 3 0 2 3,
    .cycle6 1 2 3 0 3 1,
    .cycle6 1 2 3 0 3 2,
    .cycle6 1 2 3 1 0 2,
    .cycle6 1 2 3 1 0 3,
    .cycle6 1 2 3 1 2 0,
    .cycle6 1 2 3 1 2 3,
    .cycle6 1 2 3 1 3 0,
    .cycle6 1 2 3 1 3 2,
    .cycle6 1 2 3 2 0 1,
    .cycle6 1 2 3 2 0 3,
    .cycle6 1 2 3 2 1 0,
    .cycle6 1 2 3 2 1 3,
    .cycle6 1 2 3 2 3 0,
    .cycle6 1 2 3 2 3 1,
    .cycle6 1 2 3 3 0 1,
    .cycle6 1 2 3 3 0 2,
    .cycle6 1 2 3 3 1 0,
    .cycle6 1 2 3 3 1 2,
    .cycle6 1 2 3 3 2 0,
    .cycle6 1 2 3 3 2 1,
    .cycle8 0 2 1 3 0 1 2 3,
    .cycle8 0 2 1 3 0 1 3 2,
    .cycle8 0 2 1 3 0 2 1 3,
    .cycle8 0 2 1 3 0 2 3 1,
    .cycle8 0 2 1 3 0 3 1 2,
    .cycle8 0 2 1 3 0 3 2 1,
    .cycle8 0 2 1 3 1 0 2 3,
    .cycle8 0 2 1 3 1 0 3 2,
    .cycle8 0 2 1 3 1 2 0 3,
    .cycle8 0 2 1 3 1 2 3 0,
    .cycle8 0 2 1 3 1 3 0 2,
    .cycle8 0 2 1 3 1 3 2 0,
    .cycle8 0 2 1 3 2 0 1 3,
    .cycle8 0 2 1 3 2 0 3 1,
    .cycle8 0 2 1 3 2 1 0 3,
    .cycle8 0 2 1 3 2 1 3 0,
    .cycle8 0 2 1 3 2 3 0 1,
    .cycle8 0 2 1 3 2 3 1 0,
    .cycle8 0 2 1 3 3 0 1 2,
    .cycle8 0 2 1 3 3 0 2 1,
    .cycle8 0 2 1 3 3 1 0 2,
    .cycle8 0 2 1 3 3 1 2 0,
    .cycle8 0 2 1 3 3 2 0 1,
    .cycle8 0 2 1 3 3 2 1 0,
    .cycle8 0 3 1 2 0 1 2 3,
    .cycle8 0 3 1 2 0 1 3 2,
    .cycle8 0 3 1 2 0 2 1 3,
    .cycle8 0 3 1 2 0 2 3 1,
    .cycle8 0 3 1 2 0 3 1 2,
    .cycle8 0 3 1 2 0 3 2 1,
    .cycle8 0 3 1 2 1 0 2 3,
    .cycle8 0 3 1 2 1 0 3 2,
    .cycle8 0 3 1 2 1 2 0 3,
    .cycle8 0 3 1 2 1 2 3 0,
    .cycle8 0 3 1 2 1 3 0 2,
    .cycle8 0 3 1 2 1 3 2 0,
    .cycle8 0 3 1 2 2 0 1 3,
    .cycle8 0 3 1 2 2 0 3 1,
    .cycle8 0 3 1 2 2 1 0 3,
    .cycle8 0 3 1 2 2 1 3 0,
    .cycle8 0 3 1 2 2 3 0 1,
    .cycle8 0 3 1 2 2 3 1 0,
    .cycle8 0 3 1 2 3 0 1 2,
    .cycle8 0 3 1 2 3 0 2 1,
    .cycle8 0 3 1 2 3 1 0 2,
    .cycle8 0 3 1 2 3 1 2 0,
    .cycle8 0 3 1 2 3 2 0 1,
    .cycle8 0 3 1 2 3 2 1 0,
    .cycle8 0 1 2 3 0 1 2 3,
    .cycle8 0 1 2 3 0 1 3 2,
    .cycle8 0 1 2 3 0 2 1 3,
    .cycle8 0 1 2 3 0 2 3 1,
    .cycle8 0 1 2 3 0 3 1 2,
    .cycle8 0 1 2 3 0 3 2 1,
    .cycle8 0 1 2 3 1 0 2 3,
    .cycle8 0 1 2 3 1 0 3 2,
    .cycle8 0 1 2 3 1 2 0 3,
    .cycle8 0 1 2 3 1 2 3 0,
    .cycle8 0 1 2 3 1 3 0 2,
    .cycle8 0 1 2 3 1 3 2 0,
    .cycle8 0 1 2 3 2 0 1 3,
    .cycle8 0 1 2 3 2 0 3 1,
    .cycle8 0 1 2 3 2 1 0 3,
    .cycle8 0 1 2 3 2 1 3 0,
    .cycle8 0 1 2 3 2 3 0 1,
    .cycle8 0 1 2 3 2 3 1 0,
    .cycle8 0 1 2 3 3 0 1 2,
    .cycle8 0 1 2 3 3 0 2 1,
    .cycle8 0 1 2 3 3 1 0 2,
    .cycle8 0 1 2 3 3 1 2 0,
    .cycle8 0 1 2 3 3 2 0 1,
    .cycle8 0 1 2 3 3 2 1 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def decodeRule (v : Nat) : Rule :=
  if v < 220 then badRules[v]?.getD (.emptyR 0) else
    let n := v - 220
    .model ⟨(n / 24) % 24, Nat.mod_lt _ (by decide)⟩ ⟨n % 24, Nat.mod_lt _ (by decide)⟩
      ⟨(n / 576) % 22, Nat.mod_lt _ (by decide)⟩

/- Each block stores eight rule numbers of equal bit width. The low four bits record that width. -/

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords0 : Array Nat := #[0x8618603,0x4618613,0x885588504,0x285588554,0x818181804,0x218181814,0x888888804,0x288888884,0x815181504,0x215181514,0xdb6db03,0x5b6db63,0x9249203,0x5249243,0xcc5599504,0x2c5599554,0xcccc99904,0x2ccc99994,0xcc55cc504,0x2c55cc554,0xccccccc04,0x2ccccccc4,0xc1c191904,0x21c191914,0xc1c1c1c04,0x21c1c1c14,0xc151c1504,0x2151c1514,0xc15191504,0x215191514,0xaaaaaaa04,0x2aaaaaaa4,0x3d3539304,0x2dc0305030903058,0xdddd99904,0x5e72ae31c01202404809b,0x3d3d39304,0x2c1c0039dc003009003009c,0xdd55dd504,0x5e7802805abcc7802805b,0x3d353d304,0x2c1e0030050039de003005c,0xddddddd04,0x1004e13ce5e84e39714e03b0d,0x3d3d3d304,0x1004c00712f001c4b40065f0d,0xac0c800280501202402800b,0x5e800280501202402805b,0x39e0003005003009003000c,0x2c20003005003009003005c,0x84eb9754dc3ae0048024012000d,0x10052140e600048024012009d,0x1c4b00065ee0018024006000d,0x100500071310018024006009d,0x84fb97c00a0055360eb000a000d,0x1005400a005850b98400a005d,0x1c4b800600500197b0006000d,0x10054006005001c4c0006005d,0x13013cae82ecac82c16c000c,0x2013015015014014cb0830c,0x79e7983,0x59e79e3,0x5f32c634c01202404809b,0x25c2802382009009009009c]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords1 : Array Nat := #[0x154eaa392dc0048024012009d,0x1711381d9f0dee66eb33975cd,0xa71c00464dc8a7205c7871a2de,0x80139cea4fa8ae9e3a81e9a4be,0x8013004695c004234b8cb5c6de,0xdeee6ef33b75d0048024012000d,0x1711b8219f60048024012009d,0x8a7605d7875a2c00240090024000e,0xa71d004a4dd00240090024009e,0x8aede3b81eda4a00240090024000e,0x80149cee4fb00240090024009e,0x4234a8cb1c6c00240090024000e,0x8014004a95d00240090024009e,0xa7b258a95b1a804db04120f70000e,0x80150054015a7b658b95b5a86e,0x467ca0045c9e56b08921870000e,0x80150044015004a7cb0049ca0e,0x4c0139eb1cd457286522170000e,0x8013005401500500149eb5cd6e,0x2c4c003a0c003009003009c,0x155aaa9930c0048024012009d,0xa20e20c90c96,0xa74e8b3a08e005a50e7939abfe,0x8040000ebce000eb9c000dee0e,0x8013010b01c005addcb0b65a0e,0x930e20e20e26,0x5a5107941ac100240090024000e,0xa7508b4209000240090024009e,0xeb9d000dede000c009000c000e,0x8046000ebd0000c009000c009e,0x5adddb0b259e00240090024000e,0x8014012301d00240090024009e,0xe20e20c90c06,0x940e20c90c96,0x5b0acb17a11e005939c2a70000e,0x80150054015005b0adb182120e,0xc040000e35e000d5dc000c000e,0x8015000c015000c046000e360e,0x4c013010a7de00595fa3370000e,0x80130054015005001401227e0e,0x5f3802805b1cd3802805b,0x1712b7bd9c0e0667ab33d75ed,0xa71e8a7a05e00424de7879a2fe,0x25c8005005808388005005c,0x1550000a005a8f4b7800a005d,0x80138b01e409d025008201a51e,0x80130046351004295e8cbdc6fe,0xdefe70400a005ccfdd7c00a000d,0x1713000a005e08e7dc00a005d,0x8a7e05f0014005787da2e0014000e,0xa71f0014005004a4df0014005e,0xa7ba5904db841895b9a7a0f78000e,0x8014a7be591005001495bda87e,0x427d056b88980041c9c1878000e,0x8014004a7d100400140049ca1e,0x8b05e4100140058205a500014000e,0x801500140059d065010014005e,0x4635000140058cb9c6e0014000e,0x80150014005004a95f0014005e,0x4c01357406589eb9cda2178000e,0x8013005401500500149ebdcdce,0x2c4e003005003a0e003005c,0xa74c005e50c8b3208c7931abde,0x803a000eb9e000ebcc000dee1e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords2 : Array Nat := #[0x155c000a005aa74c3800a005d,0xa30c50e30c56,0x8013005edde00f301eb0be5a1e,0x930e30e30e36,0x5e51100140057945ac00014000e,0xa75100140058b460910014005e,0xeb9f000c005000dedc000c000e,0x8047000c005000ebd1000c005e,0x5f0ae005d39eb17211c2a78000e,0x8014005f0af0050014b186121e,0xc03a000d5de000e35c000c000e,0x8014000c047000c014000e361e,0x5eddf0014005b0ba59c0014000e,0x80150014005012b01f0014005e,0xe30c50e30c06,0x950c50e30c56,0x4c013005d60000f27dc3378000e,0x801300540150050014012a7e1e,0x1006619ce8e8663a31600440d,0x80199daa52a8ba9e6a82a9adbe,0x801900d304c0042e0cb2f6630e,0x80198bc1e709dc253082c1ae1e,0x80190046e0e00db04eb2fe631e,0x939659659656,0x934654259656,0x640199805b119801b0b11c0000e,0x8019aa06627aa0262650004aee,0x64019b3be140b3b613a2cc0000e,0x8019004b141004b1400049430e,0x64019c37a5c0ba71efa3c70000e,0x801401240490050014c5c2656e,0x4001900d2800004237a4570000e,0x801400480490040014004aab0e,0x64019ba79f00c3725ba3c78000e,0x80150054015012c04bc5c6657e,0x44019004638000da7fa4578000e,0x80150044015004804b004aab1e,0x4d39659659406,0x935555149656,0x100640071bf001c6f4006680d,0x8019005e98c005a3db8ef5cfde,0x990e20e20e26,0x8019005e3e1005a98e8efdcffe,0x990e30e30e36,0x935e55a59656,0xb006402fd2f00b74b4d60000d,0x8019005e867005a866590092ee,0xc019000e3ef000e3ed000c000e,0x100640060470018118007670d,0x58019005ea1e005a40b47b4000e,0x8014005c04900500140122896e,0xd90e20e20c06,0x940e20d40e26,0x58019005e411005aa1c47bc000e,0x80150054015005804b012a897e,0xd90e30e30c06,0x950d50e30e36,0x4d35e55a59406,0xb20d400280501202402800b,0x5f400280501202402805b,0xe06e7af3417600048024012000d,0x171437c19c60048024012009d,0x424e07881a3100240090024000e,0xa7208a8206000240090024009e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords3 : Array Nat := #[0xe07e7c400a005cd0dd8400a000d,0x1714800a005df0e71c00a005d,0x464e100140057885a300014000e,0xa72100140058a860610014005e,0x4c01395c5a8195c1a7b0f80000e,0x8013a7c6597a7c25964dc041ee,0x8004c023c9f0087274c40000d,0x801300467d700427d656c089ee,0x80e38e005005009009005000c,0x57380280501202402805b,0xa904b8000a005004802400a000d,0x1551800a005004802400a005d,0x9d1a5068219a5700240090024000e,0x80148b19e4600240090024009e,0x429608cc5c7100240090024000e,0x8014004a35700240090024009e,0x9d1e5070014005821da560014000e,0x801500140058b1de470014005e,0x4696100140058cc1c700014000e,0x80150014005004a3560014005e,0x4c0139ec5ce29ec1ce02180000e,0x1004c02a01500a0052bac65ed,0x3a10003005003009003000c,0x2c50003005003009003005c,0x8b3608d7935abc00240090024000e,0xa74d006250d00240090024009e,0xebcd000dedf000c009000c000e,0x803b000eba0000c009000c009e,0x8b3e08f0014005793dabe0014000e,0xa74f0014005006250f0014005e,0xebcf000c005000dedd000c000e,0x8041000c005000eba1000c005e,0x4c013b17e11fb17611d2a80000e,0x801300630b100630b000613a0e,0xc013000e35f000e35d000c000e,0x1004c00604100180ec0075e0d,0xaa84c4000a005004802400a000d,0x155d800a005004802400a005d,0xe40c50c90c06,0xa40c50c90c56,0xfb020b0c659f00240090024000e,0x80140062de000240090024009e,0xe40e40c90c06,0x940e40c90c96,0x1130210014005b0c259d0014000e,0x801500140050062de10014005e,0xe40c50e40c06,0x950c50e40c56,0x4c01301127df00fa7dd3380000e,0x1004c02a01500a0050031606d,0x866ba355fc43e0048024012000d,0x1006a1a0e900048024012009d,0x8bade6b82adada00240090024000e,0x801a9dae52b00240090024009e,0x42e0db2f262e00240090024000e,0x801a00d704d00240090024009e,0xa9fa6204ff84a897f9b0a11b8000e,0x801aa9fe621006801a97fdb17e,0x4713e004542eb3b213b2cb8000e,0x801a004713f006801ab3c6146e,0x4c013c5ba650ba75efb3c74000e,0x8013010c043006801ac3825c6e,0x400130046aae004237b4574000e,0x80130044043004001a00d6806e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords4 : Array Nat := #[0x9dda53682d9ae700240090024000e,0x801a8bd9e7600240090024009e,0xe3050b30662f00240090024000e,0x801a004ae1000240090024009e,0x9a69a62492406,0x949a62492496,0x4269a62492406,0x944a62492496,0x114045c5be651c3765bb3c80000e,0x80150054015006801aba81f06e,0x440450046aaf00e27fb4580000e,0x80150044015004801a004a386e,0x4d39a69a69806,0x935555149a66,0x1c6f000667e0018024006000d,0x100680071c10018024006009d,0x5a3da8ef1cfc00240090024000e,0x801a006298d00240090024009e,0x9a0e20c90c96,0x5a86058f89280059d2c1ab8000e,0x801a0062861005801a0061d31e,0xc040000d66e000e3ec000c000e,0x801a000c041000c01a000e3f1e,0x4c013010a890005a40a47b0000e,0x80130060043005801a0062a20e,0xd30e20e20c06,0x930e20da0e26,0x5a9908f05d0100240090024000e,0x801a00623e700240090024009e,0x9a0e40c90c96,0x5a69a62492406,0x946262492496,0x580450112891005aa1d47c4000e,0x80150054015005801a0062417e,0xe40e40e40c06,0x950d50da0e46,0x4d39a65a69806,0x935555146266,0x867ba3c00a00557e10f000a000d,0x1006c00a005868ba4400a005d,0xa9f261a97f1b104ff04a211b0000e,0x801b006c01ba9f661b97f5b16e,0x4313cb3ba141004142c2cb0000e,0x801b006c01b004313db3c2147e,0x8bc5e71001400582c5ae00014000e,0x801b00140059dc65310014005e,0x46e0f0014005b2fa62c0014000e,0x801b001400500df04f0014005e,0x4c013ba7df01c5b264a3c7c000e,0x8013006c01b00f403dc3865c7e,0x4001300463810042aac457c000e,0x8013004401b004003d00de807e,0x9dde537001400582ddae60014000e,0x801b00140058bdde770014005e,0xe70510014005b30262d0014000e,0x801b0014005004ae110014005e,0xfc03fc37e5c1c5b664b3c84000e,0x8014006c01b0050014ba85f07e,0x4003f00e68010042aad4584000e,0x8014004801b0040014004a387e,0x9e71459e71406,0x951459e71456,0x4671459e71406,0x951454a71456]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords5 : Array Nat := #[0x4d39e79e79c06,0x935555149e76,0x1c6f800600500199f0006000d,0x1006c006005001c700006005d,0x5e85a005dd2e58f09221ab0000e,0x801b005c01b006285b0061d30e,0xc03a000e3ee000d66c000c000e,0x801b000c01b000c03b000e3f0e,0x5e3e000140058ef9cfe0014000e,0x801b0014005006298f0014005e,0x9b0c50e30c56,0x4c013005e41000f288a47b8000e,0x8013005c01b006003d0062a21e,0xd30e30e30c06,0x930db0e30e36,0x5e99100140058f01d000014000e,0x801b001400500623e60014005e,0x9b0c50e40c56,0x5c03f005ea1f00fa88b47c0000e,0x8014005c01b00500140062416e,0x940db0d40e46,0x5e71459e71406,0x951456271456,0x4d35e79e79c06,0x935555146276,0x19019d3e8bed3c8bc1fc000c,0x201901b01b01a01ad408c0c,0x64019a0f1d6459686e223b0000e,0x8019006c01b006801aa0f5d66e,0x4001900d286e004168a35b0000e,0x8019006c01b004001a00d6870e,0x6401959806e8a0f9d6a23b8000e,0x8019006c01b006801aa0fdd6ce,0x44019004569000da86c35b8000e,0x8019004401b006801a00de871e,0x936db69a9656,0x4134654259406,0x9345b41a9656,0x64019a105d72a101d7023c0000e,0x1006403601b00d006accc6eed,0x6401900e686f00e286d35c0000e,0x1006402401b0090068025696d,0x6599a69a69806,0x946db5149a66,0x4199a64269806,0x9449b4144a66,0x6599e79e79c06,0x9555569a9e76,0x4594679e79c06,0x9545549a4a76,0x3a3a3a304,0x2a3a3a3a4,0x5ff2de37c01202404809b,0x564be935201202404809b,0x1548aa692e20048024012009d,0x1705387d9f2df1668b369762d,0xa73400464f48ad207478d1a45e,0x80139c8a4e28a89e228189a33e,0x8013004696200423338d15c73e,0xdf1e68f36b7630048024012000d,0x1705b8819f80048024012009d,0x8ad607578d5a4400240090024000e,0xa735004a4f500240090024009e,0x8a8de23818da3200240090024000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords6 : Array Nat := #[0x80149c8e4e300240090024009e,0x423328d11c7200240090024000e,0x8014004a96300240090024009e,0xa7ca5729611a824dc83e21030000e,0x80150054015a7ce5739615a88e,0x467b20045cce57108621930000e,0x80150044015004a7b30049cd0e,0x4c0139f11ca456c86222230000e,0x8013005401500500149f15ca6e,0x558bd132201202404809b,0x71d171904,0x201e201070109018,0x77dd77904,0x2007c229e2007007009009c,0xd1d1d1d04,0x4007d2001ac800592001b,0x14290022e6485129d9cc43b6d,0x71d171d04,0x2001c240010070019e4001c,0x77dd77d04,0x1001c023135003801e2665f6d,0xacc0059300101200404800b,0x4007d300101200404801b,0x851a9d1cc63b40048024012000d,0x14298024e660048024012009d,0x70019e6001007001009000c,0x2001c26001007001009001c,0x3801e2645f4003801c012000d,0x1001c025137003801c012009d,0x8528005cca0015390004764000d,0x1000402a0018538005cce001d,0x11cb4011834cb2172832000c,0x2015011015012cb6012836c,0x380062680010038004be4000d,0x1000402a001003800626c001d,0x1554aac93120048024012009d,0x2007c52a12007007009009c,0x878a21c72496,0xa2d49d520940059e549451ac5e,0x80400047022005ac33b78a5a6e,0x8007010abd4001c007ae89ee6e,0x874621c78a26,0x59e569459ac700240090024000e,0xa2d69d5a09600240090024009e,0x5ac32b78e5a400240090024000e,0x8046004b02300240090024009e,0x1c007ae8dee4001c0070024000e,0x80070122bd6001c0070024009e,0x1c78a21c72406,0x874a21c72496,0x5ac64c2ca1240058aa24e88000e,0x80150054015005ac66c2ce126e,0x4404000467e40058ce257d0000e,0x801500440150048046004a7e6e,0x1c007010a364001c0075788000e,0x80070054015001c0070122366e,0x16f938919c2e0966933c9764d,0x4007ea001b28005aa001b,0xa2a49c920640041e249391a35e,0x20015ca00180a00138a001c,0xa2c20045e429d0a0829409a53e,0x10006a84001a9200065c8001d,0x801300463530042335a591c75e,0xdf28007386001cd28006eca000d]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords7 : Array Nat := #[0x1000789a001e0b80073f2001d,0xa7d1374964841a95d03e469d0000e,0xa9f5004a593004a5750049a89e,0x8a940018194001789400168d0000e,0x80019c9400100500019394001e,0x415b49f4889a00406247288000e,0x8014004a7d300400140049ca7e,0x8b0c001790c001820c0016948000e,0x800100540019d0c001940c001e,0x455d2004465a9ed08647360000e,0x80150044015004a7b50049cdde,0x4c0018d480018cd000171d0000e,0x800100540010050001a594001e,0xa764005e5248b920a47991ad5e,0x1435002ee948692c19d24446d,0x803a005f0520042cc3b84a636e,0xa2f2005de729dca0b294c9ae3e,0xa34638e38e36,0x8013005ee1400f2cc5c152637e,0x934634238e36,0x5e607005db1398184766c14000e,0xaa87005e629aa1940698a04b0e,0x5f0e4005e5c2ba88f227bd0000e,0x80470048047004b176004a658e,0x5ecf5005e142b3ccb3684d0000e,0x8014005f1470050014c519436e,0x4003a005e80200411628dd0000e,0x801400480470040014004aab6e,0x5eea4005df02c388f2496d0000e,0x80150054015012b177012a659e,0x4634638e38c06,0x954554a34a36,0x4c013005e38200f11649fd0000e,0x801300540150050014012aab7e,0x80199d4a5128b49e528249ac3e,0x2001c54001007001a14001c,0x800700d2ba4001c007af49ee7e,0x10006ae4001aaa0006628001d,0x80190046de400dac35c0925a7e,0x819411c19416,0x874651c79656,0x64001945c001795c0016b18000e,0x80019d5c0018b5c001825c001e,0x64019c2d13a4b188aa48488000e,0x8019004b0b5004ac67004a127e,0x1c001ae94001001c0017b88000e,0x80010124001001c001af5c001e,0x1c00700d15e4001c0078d88000e,0x80070048049001c007004a367e,0x64001b794001b0d00019688000e,0x80010054001012c001c094001e,0x44019004560200d8ce49f88000e,0x80150044015004804b004a7e7e,0x1c19411c19406,0x815411c19416,0x8019005e992005a3c38f55d03e,0x1001c02f1c5003801e386686d,0x875e21c78a26,0x8019005e3e3005a3c5a651d05e,0x994635a38e36,0x875e51c79656,0xb006402fd3500b1adba66000d,0x8019005e8690059646a1a0930e,0x58019005ea2400591f39014000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords8 : Array Nat := #[0x801900480470048046004a898e,0x1c007005e3f5001c0078fcc000e,0x1001c02e049003801c091676d,0x1c75e21c78806,0x874a21c74a26,0x58019005e41300591f5a888000e,0x80150054015005804b012a899e,0x4594635a38c06,0x1c75e51c79406,0x875551c79656,0xe09e69b3cb7660048024012000d,0x16f9b89d9c80048024012009d,0xb2c005ab00101200404800b,0x4007eb00101200404801b,0x41e269399a3700240090024000e,0xa2a69c9a06600240090024009e,0xe0a80073e6001cd38006ece000d,0x100078a6001df38007392001d,0x465770045a8395d83e669d4000e,0xa9f70046599a7d93769660420e,0x4c001939c001789c00168d8000e,0x80019c9c0018a9c001819c001e,0x8004c023ca5008189b946000d,0x801300467d900415b69f608a0e,0x810001390001009001009000c,0x4006e800101200404801b,0x9d220889421a5900240090024000e,0xa2c80049e4800240090024009e,0xa9300065cc0010048004012000d,0x10006a900010048004012001d,0x42337a599c7700240090024000e,0x8014004a35900240090024009e,0x9d24001942400182240016960000e,0x800100540018b240017924001e,0x467b70045ce39ed88667378000e,0x100540220150095760024660d,0x4c001a59c0018cd800171d8000e,0x8001005400100500018d60001e,0x8b960a57995ad400240090024000e,0xa765006252500240090024009e,0x869ac11d264440048024012000d,0x14358030e960048024012009d,0x42cc2b84e63400240090024000e,0x803b006305300240090024009e,0xaa1140498884aa98104746c10000e,0xaa85006262300626050061b19e,0x471740046652ba8cf237bd4000e,0x8041004404100630e600625c8e,0x4c013c511434b3c8b3484d4000e,0x801300631450062cf70062148e,0x400130046ab400411638dd4000e,0x80130044041004003b0062808e,0x9de20b894e1ae900240090024000e,0xa2f80061e7800240090024009e,0x9249242492406,0xa44a42492496,0xfacc7c15a63500240090024000e,0x80140062e1600240090024009e,0x4249242492406,0x944a42492496,0x1131750112653c38cf2696d4000e,0x801500540150062ea60061f08e,0x4644649249006,0x954554a44a46]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords9 : Array Nat := #[0x4c0130112ab500f91669fd4000e,0x8013005401500500140062388e,0x8b4de53824dac200240090024000e,0x801a9d4e51300240090024009e,0x7001a16001007001009000c,0x2001c56001007001009001c,0x1c007af4dee5001c0070024000e,0x800700d6ba6001c0070024009e,0x8b54001825400179540016b10000e,0x80019d5400100680019454001e,0x46c650046125b18caa6848c000e,0x801a00470b7006801ac2d93a6e,0x1c001af54001001c0017b8c000e,0x8001010c001001c001ae9c001e,0x1c0070046365001c0078d8c000e,0x1001c022043003801c06b5e6d,0xaab000662c0010048004012000d,0x10006af00010048004012001d,0xe2c37c09a5a500240090024000e,0x801a004ade600240090024009e,0x1c19811c12406,0x819811c12416,0x1c79a61c72406,0x874a61c72496,0x114001c09c001b0d8001968c000e,0x800100540010068001b79c001e,0x4404500467e500e0ce69f8c000e,0x100540220150090068025608d,0x1c19811c19806,0x815411c19816,0x5a3c28f51d0200240090024000e,0x801a006299300240090024009e,0x3801e384684003801c012000d,0x1001c0311c7003801c012009d,0x876221c72496,0x59644a18892a00586b474c8000e,0x801a0062863005801a0061d37e,0x44040004689200591f29010000e,0x801a0044041005801a0062a26e,0x1c0070109674001c0078fc8000e,0x80070060043001c00700623f7e,0x1c74621c78806,0x874621c76226,0x5a3c7a659d0700240090024000e,0x801a00623e900240090024009e,0x5a49242492406,0x9a4a42492496,0x876261c72496,0x58045011289300591f7a88c000e,0x80150054015005801a0062419e,0x4644645a49006,0x9545549a4a46,0x1c79a61c79806,0x875551c76266,0xaa0a6029851b1250084721270000e,0x801b006c01baa0e6039855b18e,0x86a8005d2a0015810004884000d,0x1000403600186b8005d2e001d,0x42cf4c50a1430040b3250c8000e,0x801b006c01b0042cf6c50e149e,0x8bcc00179cc00182cc0016b88000e,0x8001006c0019dcc00194cc001e,0x46ea50045f03c5c8f259910000e,0x801b004401b00df0e700de5c9e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords10 : Array Nat := #[0x4c001b854001b31000198c8000e,0x8001006c00100f4001c154001e,0x4001300463830041165aac8000e,0x8013004401b004003d00de809e,0x9de400194e400182e40016ba0000e,0x8001006c0018be400179e4001e,0xe70e500e65c3c5ccf279914000e,0x801b004801b004aea70049f09e,0xfc001c15c001b31800198cc000e,0x8001006c0010050001b85c001e,0x4003f00e68030041167aacc000e,0x8014004801b0040014004a389e,0x9c19c19c19c06,0x815419c19c16,0x4674679e79c06,0x954554a74a76,0x4c19c19c19c06,0x815415019c16,0x5e842005dd5e59508f21b70000e,0x801b005c01b00628430061d60e,0x17d440178c4d422028c2000c,0x201b01701b018d460188c6c,0x4003a005e8740040d725a10000e,0x801b005c01b004003b0062876e,0x5d662005c6eaa1108f475a0000e,0x801b005c01b00628450061d6de,0x9b45b6236236,0x4c013005d69200f0d74a1c8000e,0x8013005c01b006003d0062877e,0x4134634238c06,0x9345b4236236,0x5e847005dd73a1188f675b8000e,0x1006c02e01b00c59a00306f0d,0x5e45e49249006,0x9b49b4a44a46,0x5c03f005e87500f8d76a1cc000e,0x1005002e01b00a0050031698d,0x4245e44249006,0x9449b4144a46,0x5e75e79e79c06,0x955556276276,0x64019a151d3459086b22470000e,0x8019006c01b006801aa155d36e,0x380063880010038004d04000d,0x10004036001003800638c001d,0x1c00700d23f4001c00759c8000e,0x8007006c01b001c00700d63f6e,0x640018f880018f100017410000e,0x8001006c0010068001a654001e,0x44019004641200d91f4a210000e,0x8019004401b006801a00dea27e,0x816c11c19416,0x1c74651c79406,0x8745b1c79656,0x64001a65c0018f180017418000e,0x8001006c00100680018fa0001e,0x6401900e6a2500e11f6a214000e,0x8019004801b004801a004a418e,0x816c11c19816,0x8749b1c74a66,0x6419c19c19c06,0x815416819c16,0x77aa77a04,0x27aa77aa4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords11 : Array Nat := #[0x2c7c003a3c003009003009c,0x1566aaf933c0048024012009d,0xa80e80c90c96,0xa77e8bfa0be007253e79f9b4fe,0x8058000ebfe000ebb4000df10e,0x8013016b0340072df4b1165d0e,0x930e80e80e86,0x725407a01b5100240090024000e,0xa7808c020c000240090024009e,0xebb5000df0e000c009000c000e,0x805e000ec00000c009000c009e,0x72df5b1125ce00240090024000e,0x8014018303500240090024009e,0xe80e80c90c06,0x940e80c90c96,0x730c4b23a14e00713cc2b30000e,0x8015005401500730c5b242150e,0xc058000e38e000d60c000c000e,0x8015000c015000c05e000e390e,0x4c013016a80e007162a3430000e,0x8013005401500500140182810e,0x1560ab293420048024012009d,0x2007c82a42007007009009c,0x87a281c72496,0xa3049e120c40071e849511b55e,0x8058004703a0072c4bb7ea5d6e,0x8007016ac04001c007aee9f16e,0x874681c7a286,0x71e869519b5700240090024000e,0xa3069e1a0c600240090024009e,0x72c4ab7ee5d400240090024000e,0x805e004b03b00240090024009e,0x1c007aeedf14001c0070024000e,0x80070182c06001c0070024009e,0x1c7a281c72406,0x874a81c72496,0x72c94c32a1540070ad24f48000e,0x801500540150072c96c32e156e,0x4405800468140070d125890000e,0x80150044015004805e004a816e,0x1c007016a394001c0075848000e,0x80070054015001c0070182396e,0xae0ee0c90c96,0x87bae1c72496,0x373d37304,0x870e20c70c96,0xaebae5aebae6,0xae0ee0ee0ee6,0x87bae1c7bae6,0x870e20c70e26,0x5aebae2492406,0xaebae2492496,0xee0ee0c90c06,0x1c7bae1c72406,0xc70e20c70c06,0x5aebae5aeb806,0x955555aebae6,0xee0ee0ee0c06,0x950d50ee0ee6,0x1c7bae1c7b806,0x875551c7bae6,0xa7968c5a0d600725567a59b67e,0xa31c9e720dc0071e9c9571b6de,0xa8a28428a286]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords12 : Array Nat := #[0x1442a210b9c00e3b29d904dcd,0x80580046d590073088b9226cce,0x8013016ad5b0072e4ac22a6cde,0x93468428a286,0x7269d9a7050c0071b9d6e5c000e,0xab1dac7149c00726bb9ae8542e,0x7311abb60f5800725ec7c98000e,0x805e004b20c004805e004a6eae,0x72edac460f5a0071f2c9798000e,0x8014018320d005001401826ebe,0x428a28428a006,0x944a84144a86,0x72d8bb624bcc007216c8598000e,0x8015005401500731ddc7714cce,0x440580045198007282c8e98000e,0x80150044015004805e004ab4ce,0x4c013016919a00723aca098000e,0x8013005401500500140182b4de,0x8070000ec16000ebe4000dfa0e,0x8070005f06a0072cdbb8aa666e,0xa80e80e80e86,0x8070005ed7100730a0b9826fce,0xa30e30e30e36,0x21317881c8888888,0x5c070005e714007267e7ee0000e,0x8070005f24200731b0bdb8feee,0xc070000eef0000eeba000c000e,0x8047000c047000c05e000ef86e,0x5c070005f1300072d0bb1d0000e,0x8014005c0c0005001401831c8e,0xe80e80e80c06,0x940e80d40e86,0x5c070005eda100730fab298000e,0x8015005401500700aa012b25ae,0xe30e30e30c06,0x131317881c8888008,0x213151514144a888,0x801901cb0640072e24b356660e,0x800701cac1c001c007afa9fa6e,0x87a281c7a286,0x801901cad730072e62c28a6fde,0x219118a1c8a8a8a8,0x879651c79656,0x6401901ca7150071fbe99e0000e,0x801901cb2430072f70c6b8ff0e,0x6401901cb1320072c7ab414000e,0x801900480be004805e004b1c6e,0x1c00701caef2001c007bad0000e,0x80070124049001c0070182f88e,0x1c7a281c7a006,0x874a81c74a86,0x6401901cada30072cacc3d0000e,0x80150054015007004b02af25be,0x1119118a1c8a8a008,0x2151115124b128a8,0x1c79651c79406,0x990ee0ee0ee6,0x875ee1c7bae6,0x995ee5aebae6,0x5995ee5aeb806,0xd90ee0ee0c06,0x1c75ee1c7b806,0x725587a61b6900240090024000e,0xa7988c620d800240090024009e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords13 : Array Nat := #[0x71e9e9579b6f00240090024000e,0xa31e9e7a0de00240090024009e,0x428a282492406,0xa8a282492496,0x726b59ad053c0071b9f6e64000e,0xab23ac894a200726a39a88512e,0x4405800466e400725ee7ca0000e,0x805800472120073120bb78f5ee,0x4c013016a6e50071f2e97a0000e,0x8013016b2130072ee0c478f60e,0x413468428a006,0x1ced0ece4e2009009009000c,0x1444221cba20048024012009d,0x7308eb93a6d200240090024000e,0x805e004ad5f00240090024009e,0x72e50c2426d300240090024000e,0x80140182d6100240090024009e,0x944a82492496,0x731e3c7894d2007216e85a0000e,0x801500540150072d91b63cbd2e,0x440580046b52007282e8ea0000e,0x10054022015009017802519ed,0x4c013016ab5300723aea0a0000e,0x1004c02a01500a00500c11a0d,0xebe5000df9e000c009000c000e,0x8076000ec18000c009000c009e,0x72cdab8ae66400240090024000e,0x8076006306b00240090024009e,0x731aabda0fe8007267c7ed8000e,0x8076006323c0060076006271ae,0xc058000ef80000eebb000c000e,0x8041000c041000c076000eef6e,0x4c013016b1c20072d0ab1d4000e,0x801300600ba00600760063136e,0xd30e80e80c06,0x730a6b99a70200240090024000e,0x80760062d7700240090024009e,0xa40e40c90c96,0x1c8e8e8e090909008,0x214188e090909098,0x700a4011325400730fbb2a0000e,0x8015005401500600760062da7e,0x950d50e40e46,0x1313448e1c8e8e008,0x21315151414188e8,0x72e25b35265e00240090024000e,0x801a01e306500240090024009e,0x1c007afadfa4001c0070024000e,0x800701e2c1e001c0070024009e,0x72f6ac6a0fea0071fbc99d8000e,0x801a01e323d006801a01e271be,0x4405800471c00072c7bb410000e,0x801a00440b8006801a01e3138e,0x1c007016af82001c007bad4000e,0x8007010c043001c00701e2ef8e,0x1c74681c7a006,0x72e68c2a270300240090024000e,0x801a01e2d7900240090024009e,0x1c909090090909008,0x21a1290090909098,0x879a61c72496,0x7004502972550072caec3d4000e,0x80150054015006801a01e2da9e,0x114511901c9090008]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords14 : Array Nat := #[0x2151115121a12908,0x875551c79a66,0x9a0ee0c90c96,0x8762e1c72496,0x9a62e59a62e6,0x9a0ee0da0ee6,0x8762e1c762e6,0x9a62e2492496,0x9555559a62e6,0x73154b47a1de007145c2d70000e,0x801b006c01b0073155b4821e0e,0x72d24c56a1e40070b625188000e,0x801b006c01b0072d26c56e1e6e,0x9b6db428a286,0x72dbbb6e4bfc00721fc87d8000e,0x801b006c01b00731f5c7d14fce,0x440580046dd1007318ab4d8000e,0x801b004401b00700da00df22ae,0x4c013016add30072d3cc610000e,0x8013006c01b007003d036f22be,0x9345b428a286,0x731fbc7e950200721fe87e0000e,0x801b006c01b0072dc1b6fcc02e,0x700d400e7224007318bb4e0000e,0x801b004801b004805e004add7e,0x7003f03572250072d3ec614000e,0x8014006c01b00500140182dd9e,0x9449b4144a86,0x7279e77279c06,0x955557279e76,0x4674677279c06,0x4d39e77279c06,0xc070000e41e000d69c000c000e,0x801b000c01b000c076000e420e,0x5c070005e8a40070da25ad0000e,0x801b005c01b006007600628a6e,0x9b0db0e80e86,0x5c070005d22800728bc90d8000e,0x801b005c01b00600760062b7ce,0x9b0db0e30e36,0x213171b183d18888,0x5c070005eb8200728be90e0000e,0x1006c02e01b00c01d803122ed,0x9b0db0e40e46,0x173f178e1c8e8e008,0x214171b1414188e8,0x5e75e77279c06,0x4d35e77279c06,0x6401901ca89e00716ba3670000e,0x8019006c01b006801a01e28a0e,0x1c00701ca424001c0075a88000e,0x8007006c01b001c00701e2426e,0x876db1c7a286,0x6401901c922a007243ca2d8000e,0x8019006c01b006801a01e2b7de,0x219111b1a1a378a8,0x876db1c79656,0x6401901cab83007243ea2e0000e,0x1006403601b00d00680f1230d,0x191939901c9090008,0x219121b121a12908,0x876db1c79a66,0x6599e77279c06,0x4594677279c06]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords15 : Array Nat := #[0x373a37304,0x273a373a4,0x5ff802805b7cdf802805b,0x1706b7d19a8e1e67b336d768d,0xa7368ada07600424f678d9a47e,0x566002805fb0d6002805b,0x154a000a005a9b4ba000a005d,0x80138aa1e289ca24e881a1a39e,0x8013004633900429688d1dc79e,0xdf4e6a400a005cdbdda400a000d,0x1707000a005e20e7e800a005d,0x8ade077001400578dda460014000e,0xa7370014005004a4f70014005e,0xa7e25784de03e89619a7c1038000e,0x8014a7e65790050014961da8ae,0x427b857188680041ccc1938000e,0x8014004a7b900400140049cd1e,0x8aa5e29001400581a5a380014000e,0x801500140059ca64e90014005e,0x4633800140058d19c780014000e,0x80150014005004a9690014005e,0x4c01356e06289f19caa2238000e,0x8013005401500500149f1dcace,0x16fab8319aae2166f33cd76ad,0x20018040015c4001384001c,0xa2bc9cf207c0041e3c93f1a4de,0x4006cd001fb4005ad001b,0xa2aa0045e2a9caa06a93a9a3be,0x10006a54001a9e00065d4001d,0x8013004633b004234da5a9c7be,0xdf58007356001cde8006ed6000d,0x1000783a001e2380073f6001d,0xa7e937a95e83ea963041469d8000e,0xa9fb004a57b004a58d0049a8be,0x8af400181f400178f40016930000e,0x80019cf4001005000193f4001e,0x415cc9ee886a00406547348000e,0x8014004a7bb00400140049cd7e,0x8aac00178ac00181ac00168e8000e,0x800100540019cac00193ac001e,0x455ba004462a9f3089472a0000e,0x80150044015004a7cd0049cade,0x4c0018ce80018d3000171e8000e,0x800100540010050001a5ac001e,0xa7668b9a0a6005a5267999ad7e,0xa2ec9db20ac0059e6c94b1adde,0xa28a24228a26,0x1436a1b0b0c00b3a69d3044cd,0x80400046cc9005b058b86263ce,0x8013010accb005ae1ac16a63de,0x934624228a26,0x5a60d983047c0059b0d6c1c000e,0xaa8daa3140c005a62b98a84b2e,0x5b0eabaa0f28005a5bc7bd8000e,0x8046004b17c0048046004a65ae,0x5aeaac3a0f2a0059efc96d8000e,0x8014012317d0050014012265be,0x4228a24228806,0x944a24144a26,0x5acfbb3e4b3c005a13c84d8000e,0x80150054015005b14dc53143ce,0x440400045168005a7fc8dd8000e,0x801500440150048046004aabce,0x4c013010916a005a37c9fd8000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords16 : Array Nat := #[0x8013005401500500140122abde,0x55a002805f50ca002805b,0x4006b5001f5400595001b,0x142aa150a7c00839a9cd03bcd,0xb151d1504,0x2010501e80105018,0xbb55dd504,0x200b005005c289e8005005c,0xb1b1d1d04,0x200100b001c2a0019ea001c,0xbbbbddd04,0x1002c01600b00844ee2725fcd,0xad80040280165800402800b,0x400402801f5800402801b,0x854a9e800a0057348ee800a000d,0x142b000a00500939b000a005d,0x85580054f00017358004770000d,0x1000615a00100a0005cda001d,0x10cbacb817801083a838000c,0x2014012cbc01001401283cc,0xb0010050019ec001005000c,0x2001005001c2c001005001c,0x5802c00a00589c17e800a000d,0x1002c00a00500944f400a005d,0x5800401600189d0004bf0000d,0x1000401600100a0006278001d,0x1556000a005ab34c6000a005d,0xa2da005de5a9d6a09a9469acbe,0x803a005ec390043028b7a25ace,0x200b005005c58a18005005c,0x8b1458e31456,0x800b002c00b00f2bdaaea1eece,0x8b2cb4238e36,0x5de5c00140059471acd0014000e,0xa2dc00140059d7209c0014005e,0x5ec380014005b7a65aa0014000e,0x80470014005004b0290014005e,0x5ec6a005caa8c2e212a4ea0000e,0x8014005ec6c0050014c2e612ce,0x4003a005cce800427ea57d8000e,0x801400480470040014004a7ece,0x2c00b0014005aea5eea0014000e,0x800b0014005012abdc0014005e,0x2cb1458e31406,0x8b1454a31456,0x2c00b002c00b00f236a57a0000e,0x800b002c00b0050014012a36ce,0x80198b61e589d625188261ac9e,0x10006ab4001ab60006634001d,0x801900d2c3b0042deac0aa5ade,0x200100b001c5a001a1a001c,0x800b002c00b00dabaaaf61eede,0x812c19419416,0x8b2cb4259656,0x64001797400194740016b30000e,0x80018b740019d740018274001e,0x64019b1a0aaac2e93aa84a0000e,0x8019004ac6d004b0bb004a12de,0x64001b0e8001b7ac00196a0000e,0x800101240010050001c0ac001e,0x4001900d0cea00415fc9fa0000e,0x801400480490040014004a7ede,0x2c001002c001aeac0017ba0000e,0x8001002c001012c001af74001e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords17 : Array Nat := #[0x2c00b002c00b00d95ea8da0000e,0x800b002c00b004804b004a36de,0x2c12c19419406,0x812c15019416,0x8019005e3c9005a9988f5dd09e,0x8019005e3cb005a3dda669d0be,0x995e24228a26,0x1002c01600b00b472e39268cd,0x8b2cb5a38e36,0x8b2cb5a59656,0x8b2cb4228a26,0xb006402e6bc00b74efa72000d,0x8019005d64c005a86ba1a8932e,0x58019005d1f9005aa2a901c000e,0x801900480470048046004a89ae,0x58019005d1fb005a40da8a0000e,0x8014005c0490050014012289be,0x4195e24228806,0x2c00b002c00b005a3fb8fe4000e,0x1002c01600b00b012c09567cd,0x2cb2cb5a38c06,0x8b2cb4a34a36,0x2cb2cb5a59406,0x8b2cb5149656,0xe0ce6b000a005cf3ddb000a000d,0x16fb000a005e27e72800a005d,0xe0d800735a001cf68006eda000d,0x100077da001e288007396001d,0x4257d95f03ec0041a7d69dc000e,0xa9fda7f137c004259b9668422e,0xb38004028016b800402800b,0x400402801fb800402801b,0x45e2c001400593b1a3d0014000e,0xa2ac00140059cb206c0014005e,0x4c00178b400193b400168f0000e,0x80018ab40019cb400181b4001e,0x8004c02262c00872af952000d,0x801300455bc00427db9f688a2e,0x812001005001392001005000c,0x400402801ba400402801b,0x9d2a08a00140059429a5b0014000e,0xa2ca00140050049e4a0014005e,0x9d2c001822c001942c0016968000e,0x80018b2c0010050001792c001e,0x427bd9ef086c0041ce1737c000e,0x100500255da0080050024662d,0xa96000400a001976000400a000d,0x1000400a001aa5000400a001d,0x4633d0014005a5b1c7d0014000e,0x80150014005004a35b0014005e,0x4c0018cf0001a5b400171f0000e,0x8001005400100500018d68001e,0x8b9e0a70014005799dad60014000e,0xa767001400500625270014005e,0xaa2940a982847a98704a46c18000e,0xaa8b006260b006261d0061b1be,0x4317abaa4f29004264c7bdc000e,0x803b00630ec004003b00625cae,0x86cac2800a00574c912800a000d,0x1437000a00500c3a7000a005d,0x46cc80014005b86663a0014000e,0x8041001400500630590014005e,0x4c013b3e0b3ac52943a84dc000e,0x80130062cfd006314b006214ae]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords18 : Array Nat := #[0x4001300451690042aba8ddc000e,0x80130044041004003b006280ae,0x9dea0ba001400594e9aeb0014000e,0xa2fa00140050061e7a0014005e,0x9241459241406,0xa41454a41456,0xfb17bc3a4f2c00fa64d96dc000e,0x80140062eac00500140061f0ae,0x4249244249006,0x944a44144a46,0x112ccd0014005c17263b0014000e,0x801500140050062e1c0014005e,0x4641459241406,0x951454a41456,0x4c013011116c00faabb9fdc000e,0x801300540150050014006238ae,0xaa2260850204789859b0c1278000e,0x801aaa26609006801a985db1ae,0x8bb400182b400179b40016b70000e,0x80019db4001006800194b4001e,0x42eabc5e0f2b0041efd9918000e,0x801a00d70ed004001a00d65cbe,0x86d800561000174d8004890000d,0x100061ba00100d0005d3a001d,0x46cfa0044b38c52213d50e0000e,0x801a0046cfc006801ac52614be,0x4c001b328001b86c00198e0000e,0x8001010c0010068001c16c001e,0x40013004516b004237daae0000e,0x80130044043004001a00d680be,0x9dec00182ec00194ec0016ba8000e,0x80018bec001006800179ec001e,0xe30ebc5e4f2d00e25bd991c000e,0x801a004aead004801a0049f0be,0x9819819819806,0x819815019816,0x4269a64269806,0x944a64144a66,0x114001b330001c17400198e4000e,0x800100540010068001b874001e,0x44045004516d00e27fdaae4000e,0x80150044015004801a004a38be,0x4c19819819806,0x815415019816,0x5a84859588f80059d5c1b78000e,0x801a0062849005801a0061d61e,0x5965ca1288fa00586e47588000e,0x801a006284b005801a0061d67e,0x9a62241a6226,0x16d4ad482080168ca8c8000c,0x201a018d4c01601a0188ccc,0x440400044d78005a87a5a18000e,0x801a0044041005801a006287ce,0x4c0130108d7a005968ca1e0000e,0x80130060043005801a006287de,0x4134624228806,0x9346241a6226,0x5a84da1308fc0059d7175bc000e,0x1006803166a00b00680306f2d,0x5a49245a49006,0x9a4a449a4a46,0x5a69a65a69806,0x946265146266,0x580450110d7c005a87ba1e4000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords19 : Array Nat := #[0x1005402a01500b006803169ad,0x8b65e5900140058265ac80014000e,0x801b00140059d665190014005e,0x8b6c001796c001826c0016b28000e,0x8001006c0019d6c001946c001e,0x42c6bb1a4aac004212b84a4000e,0x801b006c01b00430bdc2f13ace,0xb001005001a1c001005000c,0x2001005001c5c001005001c,0x2c00b0014005af65eeb0014000e,0x800b001400500debac0014005e,0x2c001002c001af6c0017ba4000e,0x8001002c00100f4001aeb4001e,0x2c00b002c00b004236b8da4000e,0x1002c01600b00800f406f5ecd,0xaae000400a00198e000400a000d,0x1000400a001abd000400a001d,0xe6c3d0014005c0b25ab0014000e,0x801b0014005004adec0014005e,0xfc001b0f0001c0b400196a4000e,0x8001006c0010050001b7b4001e,0x4003f00e4cec00427eb9fa4000e,0x1005002401b008005002560ad,0x2c11419c11406,0x811419c11416,0x2cb1459e71406,0x8b1454a71456,0x2c12c19c19c06,0x812c15019c16,0x5e3c800140058f59d080014000e,0x801b001400500629990014005e,0x5d64a005c6baa17092474e0000e,0x801b005c01b006285d0061d3de,0x4003a005d1f8004288c9018000e,0x801b005c01b004003b0062a2ce,0x5802c00a0058e41a2800a000d,0x1002c00a00500c473400a005d,0x8b1456231456,0x2c00b002c00b00f167a8fe0000e,0x800b002c00b006003d00623fde,0x2cb2cb4238c06,0x8b2cb4236236,0x5e3cd0014005a671d0d0014000e,0x801b001400500623eb0014005e,0x5e41459241406,0x9b1454a41456,0x5c03f005d1fd00fa88da8a4000e,0x8014005c01b0050014006241be,0x8b1456271456,0x2cb2cb9e79c06,0x8b2cb5146276,0x6401959206b8a159d3a2478000e,0x8019006c01b006801aa15dd3ce,0x640018f280018f700017428000e,0x8001006c0010068001a66c001e,0x4001900d11fa004240ca218000e,0x8019006c01b004001a00d6a2de,0x580040160018e50004d10000d,0x1000401600100d0006398001d,0x2c00b002c00b00da3fa59e0000e,0x800b002c00b006801a00de3fce,0x812c16819416,0x2cb2cb4259406,0x8b2cb41a9656]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords20 : Array Nat := #[0x640018f30001a6740017430000e,0x8001006c00100680018fa8001e,0x6401900e51fc00e2a2ba21c000e,0x8019004801b004801a004a41ae,0x6419819819806,0x816c15019816,0x812c16819c16,0x8b2cb49a4a76,0x2c7e003005003a3e003005c,0xa77c007653c8bf20bc79f1b4de,0x8052000ebb6000ebfc000df11e,0x1568000a005abf4cf800a005d,0xa90c50e90c56,0x80130076df60153036b11e5d1e,0x930e90e90e96,0x7654100140057a05b500014000e,0xa78100140058c060c10014005e,0xebb7000c005000df0c000c000e,0x805f000c005000ec01000c005e,0x770c600753ceb23214c2b38000e,0x801400770c70050014b246151e,0xc052000d60e000e38c000c000e,0x8014000c05f000c014000e391e,0x76df70014005b11a5cc0014000e,0x80150014005018b0370014005e,0xe90c50e90c06,0x950c50e90c56,0x4c0130075630015280c3438000e,0x801300540150050014018a811e,0xa79400765548c520d47a51b65e,0x1441003aec48812e59d844d6d,0x805200770820042d53b90a6c6e,0xa3220075ea29e8a0e29589b73e,0xa9469a69a696,0x80130076e440152d55c2126c7e,0x93469429a696,0x766970075ba39a585066e54000e,0xab1700766b9ac594969ae0540e,0x7711400765f2bb48f527c90000e,0x805f004805f004b206004a6e8e,0x76d850076172b60cbc68590000e,0x801400771d70050014c7594c6e,0x40052007683200411928e90000e,0x8014004805f0040014004ab46e,0x76ed40075f32c448f549790000e,0x80150054015018b207018a6e9e,0x469469a69a406,0x954554a94a96,0x4c01300763b20151194a090000e,0x801300540150050014018ab47e,0x806a000ebe6000ec14000dfa1e,0x806a007709a005ad6bb96a6f6e,0xa20e20e20e26,0x806a0076ce1005b070b8c266ce,0xa90e90e90e96,0x2131d82168282828,0x5806a0076684005a70e7ee4000e,0x806a00771b2005b240bdbcfefe,0xc06a000eec0000eeea000c000e,0x8046000c05f000c046000ef87e,0x5806a0077100005ad9bb290000e,0x801400740a800500140123258e,0xe20e20e20c06,0x5806a0076d11005b12ab1d8000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords21 : Array Nat := #[0x8015005401500580c2018b1cae,0xe90e90e90c06,0x950d50e90e96,0x13131d82168282008,0x2131515141448828,0x1562000a005acb4d2000a005d,0xa30a0075e8a9e2a0ca9529b5be,0x80520076c510043040b8025dce,0x200b005005c88a48005005c,0x8b145a691456,0x800b002c00b0152c0aaf01f1ce,0x8b2cb429a696,0x75e8c00140059531b5d0014000e,0xa30c00140059e320cc0014005e,0x76c500014005b8065da0014000e,0x805f0014005004b0410014005e,0x76c9a0074ad8c34215a4f60000e,0x80140076c9c0050014c34615ce,0x400520074d18004281a5898000e,0x8014004805f0040014004a81ce,0x2c00b0014005af05f1a0014000e,0x800b0014005018ac0c0014005e,0x2cb145a691406,0x8b1454a91456,0x2c00b002c00b015239a5860000e,0x800b002c00b0050014018a39ce,0xaf0c50ef0c56,0xaf5efbefbef6,0xaf0ef0ef0ef6,0x8b145bef1456,0x3b353d304,0x8b0c50e30c56,0x8b2cbbefbef6,0x3b3b3d304,0x8b0cb0e30e36,0x5ef145bef1406,0xaf145bef1456,0xef0c50ef0c06,0x5ef5efbefbc06,0x945ef514bef6,0xef0ef0ef0c06,0x940ef0d40ef6,0x2cb145bef1406,0xcb0c50e30c06,0x2cb2cbbefbc06,0x8b2cb514bef6,0x80190076e2601b3066b35e661e,0x80190076e5c01b2d6dc2726f7e,0x2191d84108484848,0x800b002c00b01b2c22afc1face,0x8b2cba69a696,0x8b2cb9659656,0x640190075fc401b270f99e4000e,0x80190076f7201b3241c6bcff2e,0x640190076c8001b312cb41c000e,0x8019004805f00480bf004b1c7e,0x640190076cb201b2d9dc3d8000e,0x80140074049005001402a7259e,0x10191d84108484008,0x2141249101412848,0x2c00b002c00b01b2eecbad8000e,0x800b002c00b012c04b018af8ae,0x2cb2cba69a406,0x8b2cb4a94a96]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords22 : Array Nat := #[0x2cb2cb9659406,0x990ef0ef0ef6,0x995ef5afbef6,0x8b2cb5afbef6,0x8b0cb0e20e26,0x5995ef5afbc06,0xd90ef0ef0c06,0x2cb2cb5afbc06,0xcb0cb0e30c06,0x7655900140057a65b680014000e,0xa79900140058c660d90014005e,0x766af0075ba59ab85366e60000e,0xab2100766a1ac814a09a80510e,0x4005200765f400426de7ca4000e,0x805200771220043210bb7cf5fe,0x75ea400140059591b750014000e,0xa32400140059e920e40014005e,0x469145a691406,0xa9145a691456,0x4c0130075f3401526df97a4000e,0x80130076ee20153211c47cf62e,0x413469429a406,0x1ded2005005ecf4e0005000c,0x1444800a005887ae8000a005d,0x7708f0014005b93e6d00014000e,0x805f0014005004ad5e0014005e,0x771e10076174c7814d085a4000e,0x80140076d930050014b638bd0e,0x4005200768340042b508ea4000e,0x1005002405f008005002519fd,0x76e520014005c24a6d10014000e,0x80150014005018ad630014005e,0x951454a91456,0x4c01300763b40152b51a0a4000e,0x1004c02a01500a00500c51a2d,0xebe7000c005000df9c000c000e,0x8077000c005000ec19000c005e,0x771a40076682bd88fe27ed0000e,0x8077006007700632360062718e,0xc052000eec1000ef7a000c000e,0x803b000c077000c03b000eef7e,0x76ce00014005b8c666a0014000e,0x8077001400500630710014005e,0x4c0130076d1001531bcb1dc000e,0x8013006007700600b40063137e,0xd30e90e90c06,0x770a70014005b99e7000014000e,0x807700140050062d760014005e,0xa40c50e40c56,0x7409e007710100fb24eb2a4000e,0x8014006007700500140062da6e,0x940e40d40e46,0x1d8f05058f8f05008,0x2150505188f05058,0x13131d8f3e8f8f008,0x21315151414188f8,0x77156007545eb4721dc2d78000e,0x801a0077157006801ab4861e1e,0x76db50076202b6ccbf687d0000e,0x801a00771ef006801ac7b94f6e,0x4005200771900042dcbb4d0000e,0x801a00740d8004001a00d7228e,0x76d2a0074b68c5821ea51a0000e,0x801a0076d2c006801ac5861ece]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords23 : Array Nat := #[0x9a46969aa696,0x4c0130076d420152dcdc618000e,0x80130074043006801a0367229e,0x9346941aa696,0x771f90076204c7e150087e4000e,0x801a0076dc3006801ab6f8c00e,0x740ce007719100e321eb4e4000e,0x801a004805f004801a004add6e,0x7667669a69806,0x947665149a66,0x4267664269806,0x740450076d44033f21fc61c000e,0x80150054015006801a018addbe,0x9545549a4a96,0x4d37669a69806,0xc06a000d69e000e41c000c000e,0x801a000c077000c01a000e421e,0x5806a00768c2005922290d0000e,0x801a0060077005801a0062b76e,0x9a0e20da0e26,0x5806a0074da8005a8aa5ad8000e,0x801a0060077005801a00628ace,0x9a0e90da0e96,0x2131843161a18828,0x5806a00768c4005ab8090e4000e,0x1006803007700b006803122fd,0x9a0e40da0e46,0x5a67665a69806,0x16451d8f168f8f008,0x2151515161a188f8,0x4d37665a69806,0x76e270014005b35a65c0014000e,0x801b001400501eb0670014005e,0x76f640075fc2c688fe499d0000e,0x801b006c01b01eb23701ea719e,0x400520076c8100431bab418000e,0x801b006c01b00400b201eb13ae,0x2c00b0014005afc5faa0014000e,0x800b001400501eac240014005e,0x2c00b002c00b0152f7cbadc000e,0x800b002c00b00f403d01eaefae,0x2cb2cb429a406,0x76e6a0014005c2aa7010014000e,0x801b001400501ead7b0014005e,0x1d920505929205008,0x21b0505129205058,0x7403f0076cb4027f24fc3dc000e,0x8014006c01b005001401eadabe,0x103f1d92109292008,0x214121b101412928,0x8b1459e71456,0x8b2cb5149e76,0x9b0c50ef0c56,0x9b5db62f62f6,0x9b0db0ef0ef6,0x8b14562f1456,0x8b2cb62f62f6,0x9b14562f1456,0x945db51462f6,0x6401900756c001b289c3678000e,0x8019006c01b006801a01ea8a1e,0x64019007644201b1224a2d0000e,0x8019006c01b006801a01eab77e,0x2191b1b101a35848]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords24 : Array Nat := #[0x2c00b002c00b01b242a5aa0000e,0x800b002c00b006801a01ea42ce,0x8b2cb69aa696,0x8b2cb69a9656,0x64019007644401b2b81a2e4000e,0x1006403601b00d00680f5232d,0x19191d92389292008,0x219121b121a12928,0x6597669a69806,0x4197664269806,0x8b2cb69a9e76,0x1007e1fcebe87e3af17204d0d,0x801f9e6a55a8c69e9a8369b6be,0x801f013307c0042e3cb5366c0e,0x801f8c81ea09e825608381b71e,0x801f0046e3e013b07eb53e6c1e,0x93aebaebaeb6,0x9346b42baeb6,0x7c01f9a45ba19a41b9b1400000e,0x801fac466b7ac426b6524053ee,0x7c01fb5fe170b5f616a2f00000e,0x801f004b1d1004b1d000494c0e,0x7c01fc43a5f0bb31f2a3d30000e,0x801401840610050014c8026e6e,0x4001f013283000423aa4630000e,0x801400480610040014004ab40e,0x7c01fbb39f30c4325ea3d38000e,0x80150054015018c063c8066e7e,0x4401f00463b0013a82a4638000e,0x801500440150048063004ab41e,0x4d3aebaebac06,0x93555514aeb6,0x801f9e0a5428c09e828309b53e,0x2001c84001007001a44001c,0x80070132bbc001c007b009f17e,0x10006b44001ac20006688001d,0x801f0046dfc013ac4dc0f25d7e,0x81ac11c1ac16,0x8746b1c7aeb6,0x7c001951c0017a1c0016d58000e,0x80019e1c0018c1c001831c001e,0x7c01fc3313d4b248ad48548000e,0x801f004b0cd004ac97004a157e,0x1c001aef4001001c0017c48000e,0x80010184001001c001b01c001e,0x1c0070131614001c0078e48000e,0x80070048061001c007004a397e,0x7c001b7f4001b1300019748000e,0x80010054001018c001c0f4001e,0x4401f00456320138d14a048000e,0x801500440150048063004a817e,0x1c1ac11c1ac06,0x815411c1ac16,0x801f0193094005ae54b5966f0e,0x80070192bec001c007b069fa7e,0x878a21c78a26,0x801f0192ce3005ae32c1ca66de,0x47c8fc2df3e7c7,0x87aeb1c7aeb6,0x5801f01926850059fbf9c20000e,0x801f01931b3005af71c8f8ff1e,0x5801f0193102005acaab654000e,0x801f00480a60048046004b256e,0x1c0070192ec2001c007bb90000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords25 : Array Nat := #[0x80070120061001c0070122f89e,0x1c78a21c78806,0x5801f0192d13005ac7cc490000e,0x801500540150058063030f1cbe,0x227c8fc2df3e007,0x454895251897c7,0x1c7aeb1c7ac06,0x875551c7aeb6,0x801f8c21e889e225488321b59e,0x10006b14001ace0006694001d,0x801f0132c530042e02c10a5dde,0x200100b001c8a001a4a001c,0x800b002c00b013abc2b021f1de,0x812c1ac1ac16,0x8b2cb42baeb6,0x7c0017a3400195340016d70000e,0x80018c340019e340018334001e,0x7c01fb260adac3493da8560000e,0x801f004ac9d004b0d3004a15de,0x7c001b148001b80c0019760000e,0x800101840010050001c10c001e,0x4001f0130d1a004162ca060000e,0x801400480610040014004a81de,0x2c001002c001af0c0017c60000e,0x8001002c001018c001b034001e,0x2c00b002c00b013961a8e60000e,0x800b002c00b0048063004a39de,0x2c12c1ac1ac06,0x812c1501ac16,0x801f005ee56019b096b59e6f1e,0x801f005ee2c019acddc1b2667e,0x47cbfe21fbf7e7,0x800b002c00b019abf2b081fade,0x8b2cb8e38e36,0x8b2cbaebaeb6,0x5c01f005dfc5019a67f9c24000e,0x801f005ef73019b1b1c8fcff3e,0x5c01f005ecb0019b0fcb65c000e,0x801f004804700480a7004b257e,0x5c01f005ec82019ad0dc498000e,0x8014005c061005001403071c9e,0x207cbfe21fbf007,0x450947205097e7,0x2c00b002c00b019aebcbb98000e,0x800b002c00b0128063012af8be,0x2cb2cb8e38c06,0x2cb2cbaebac06,0x8b2cb514aeb6,0x99c71c71c716,0x81c411c1c416,0x87c711c7c716,0x812c1c41c416,0x8b2cbc71c716,0x71b171d04,0x812c11c19416,0x77bb77d04,0x872cb1c79656,0x641c41c41c406,0x81c41c41c416,0x659c71c71c406,0x994b14b14b16,0x1c1c411c1c406,0x1c7c711c7c406,0x874b11c74b16]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords26 : Array Nat := #[0x2c12c1c41c406,0x2cb2cbc71c406,0x8b2cb4b14b16,0x1c12c11c19406,0x995f15b1c716,0x875f11c7c716,0x8b2cb5b1c716,0x872cb1c78a26,0x5995f15b1c406,0x1c75f11c7c406,0x2cb2cb5b1c406,0x1c72cb1c79406,0x7c01f9aa5ba49aa1b9e14c0000e,0x801fac7e69fac7a69e527850ee,0x7c001957c0017a7c0016db8000e,0x80019e7c0018c7c001837c001e,0x4001f01325f50041f2f9b60000e,0x801f01331230042ee1c838f61e,0x7c0017a9400195940016dd0000e,0x80018c940019e940018394001e,0x4401f0045f35013a5ef9b64000e,0x801f0046ee3013b121c83cf63e,0x4c1ac1ac1ac06,0x81ac1ac1ac16,0x41346b42bac06,0x1f001ed3001ed10014de000c,0x10006226001888800573c001d,0x7c01fc77e175c77a16f5338000e,0x801f004ad92004ad900048bcee,0x7c001c244001b9440019b38000e,0x800101840010050001b580001e,0x4001f013283500423afad38000e,0x1005002406100800500251a1d,0x7c001b94c001c24c0019b3c000e,0x80010054001018c001b588001e,0x4401f00463b5013a82fad3c000e,0x10054022015009018c0251a3d,0x81541501ac16,0x7c01fb6be200b6b61fa2fc0000e,0x801f00631e900631e800614f0e,0x7c01fc571464b488b648788000e,0x801f006315d0062d2700621e7e,0x4001f01331920042d3ab714000e,0x801f00600d6004003b0063226e,0x7c01fb4a0b6ac58946a87a0000e,0x801f0062d2d006316300621ede,0x4401f0046d40013b18cb71c000e,0x801f004404100600d70063227e,0x9362b62b62b6,0x9346b42b62b6,0x7c01fc7de205c7da1ff53f8000e,0x801f0062dc20062dc00060bfee,0x7df9249249006,0x9f4a44a44a46,0x7c01f032319300fad3fc860000e,0x8014006006100500140062dd8e,0x41f9244249006,0x7c01f0112d45032718dc864000e,0x8015005401500600630062ddae,0x45f4649249006,0x9355551462b6,0x7c01fc67a680bd71fba3f70000e,0x801a01e4079006801ac8c2716e,0x1c001afb4001001c0017e88000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords27 : Array Nat := #[0x800101e4001001c001b07c001e,0x1c0070132ec3001c007bdd0000e,0x800700d4079001c00700d6ef9e,0x7c001b388001b8cc00199a0000e,0x800101e40010068001c1cc001e,0x4401f0046d12013ac7dc6d8000e,0x801a0044079006801a02bb139e,0x1c746b1c7ac06,0x7c001c2a4001b9a40019bf8000e,0x800101e40010068001b5e0001e,0x7c01f026310300e2cafc920000e,0x801a0048079004801a004ada8e,0x819811c19816,0x874a61c74a66,0x1f019101910191008,0x20115011a0191018,0x111f1191389191008,0x2151115121a12918,0x5801f01928c0005a43a4870000e,0x801a0060079005801a0062b70e,0x1c00701916a4001c0079088000e,0x80070060079001c0070062427e,0x876221c76226,0x5801f0190daa00596bca2a0000e,0x801a0060079005801a00628ade,0x4688c12c68c7c7,0x8762b1c762b6,0x5801f01928c5005a43fadf8000e,0x1006803007900b0068031231d,0x59f9245a49006,0x876261c76266,0x161f4491169191008,0x2151515161a18918,0x45f4645a49006,0x7c01fbd79fc0c67267a3f78000e,0x801b006c01b01ec07bc8c6717e,0x7c001b8b4001b3700019988000e,0x8001006c00101ec001c1b4001e,0x4001f0132c830042d0cc6d0000e,0x801b006c01b004007b02b313be,0x2c001002c001afcc0017ea0000e,0x8001002c00101ec001b094001e,0x2c00b002c00b013aebdbdd8000e,0x800b002c00b00dc07b00deefbe,0x2cb2cb42bac06,0x7c001b9ac001c2ac0019bfc000e,0x8001006c00101ec001b5e8001e,0x7c01f00e6cb502670fdc924000e,0x801b004801b004807b004adaae,0x1f019301930193008,0x2011b01140193018,0x101f3993109393008,0x214121b101412938,0x812c19c19c16,0x8b2cb4a74a76,0x5c01f005e440019a8ba4878000e,0x801b005c01b006007b0062b71e,0x5c01f005d6c20198da4a288000e,0x801b005c01b006007b00628a7e,0x46cb9b20ecc7e7,0x2c00b002c00b01996aa90a0000e,0x800b002c00b006007b006242de,0x8b2cb6236236,0x8b2cb62b62b6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords28 : Array Nat := #[0x5c01f005e445019a8bfadfc000e,0x1006c02e01b00c01ec031233d,0x5df5e49249006,0x171f17933e9393008,0x214171b141418938,0x41f5e44249006,0x8b2cb6276276,0x996db69ac716,0x816c11c1c416,0x876db1c7c716,0x812c1681c416,0x8b2cb69ac716,0x816c1681c416,0x9949b49a4b16,0x1007c00724f001c934006710d,0x801f00769bc007246b9135d8de,0x9f0e80e80e86,0x801f007647100729be913dd8fe,0x9f0e90e90e96,0x9376b72baeb6,0xe007c03bdbf00e76f4e80000d,0x801f00768f700728f65b409bee,0xc01f000e47f000e47d000c000e,0x1007c00605f0018178007700d,0x7001f0076a4e007249b49f4000e,0x8014007406100500140182926e,0xdf0e80e80c06,0x7001f00764a10072a4c49fc000e,0x801500540150070063018a927e,0xdf0e90e90c06,0x4d376b72bac06,0x801f00769c200724539195d93e,0x1001c03b255003801e4a6716d,0x877681c7a286,0x801f00764730072455a711d95e,0x9f469729a696,0x8776b1c7aeb6,0xe007c03bdc500e1d1bb86000d,0x801f00768f900716d6a3e09c0e,0x7001f0076a5400712839254000e,0x801f004805f004805e004a928e,0x1c0070076485001c007920c000e,0x1001c03a061003801c0c1706d,0x1c77681c7a006,0x7001f00764a30071285a948000e,0x801500540150070063018a929e,0x45f469729a406,0x1c776b1c7ac06,0x9f0ee0ee0ee6,0x8776e1c7bae6,0x9f76e5aebae6,0x59f76e5aeb806,0xdf0ee0ee0c06,0x1c776e1c7b806,0x801f007645900729c8919dd99e,0x801f007645b007246da729d9be,0x9f768428a286,0x1002c01600b00e496e4b271cd,0x8b2cb729a696,0x8b2cb72baeb6,0x8b2cb428a286,0xe007c03a74c00e772fb92000d,0x801f00756dc00728fba3e89c2e,0x7001f00752890072a5a925c000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords29 : Array Nat := #[0x801f004805f004805e004a92ae,0x7001f007528b007249da960000e,0x801400740610050014018292be,0x41f768428a006,0x2c00b002c00b007248b9224000e,0x1002c01600b00e018c0c570cd,0x2cb2cb729a406,0x2cb2cb72bac06,0x9f0ef0ef0ef6,0x9f5ef72fbef6,0x8b2cb72fbef6,0x5df5ef72fbc06,0xdf0ef0ef0c06,0x2cb2cb72fbc06,0x99771731c716,0x877711c7c716,0x8b2cb731c716,0x659771731c406,0x1c77711c7c406,0x2cb2cb731c406,0x8b2cb5aebae6,0x373b37304,0x870cb0c70e26,0x2cb2cb5aeb806,0xe007c03bdef00e77b4ee0000d,0x801f00768df00728de5ba098ee,0xe007c03bdf500e1ddbbe6000d,0x801f00768e100716eea380990e,0xe007c03a77c00e77efbf2000d,0x801f00756f400728e3a388992e,0x1c01f01d96201c96095e000c,0x201f01dde201cde0dde29ec,0x7001f007691200729105c60000e,0x201f01205f01205e012e0ec,0x7001f0076913007171ea438000e,0x201401d061014014060e10c,0x7001f00757240072911a43c000e,0x201501501501c063062e12c,0xc01f000e4af000e4ad000c000e,0x1007c00607700181d8007730d,0x7001f0076ae400712b39314000e,0x801f006007700600760062958e,0x7001f00752b90072aea931c000e,0x801f00600770060076006295ae,0x7001f007694200729405d20000e,0x201f018077018076018e3ec,0xdf0e40e40c06,0x9f0e40e40e46,0x1c1f1d8e1c8e8e008,0x21418611414188e8,0x1c1f1d8f1c8f8f008,0x21515151863188f8,0x7001f0076ade00724cb4ab4000e,0x801a0074079006801a01e2956e,0x1c00700764b5001c00792cc000e,0x1001c03a079003801c0f1736d,0x7001f00752bb00724cdaba0000e,0x801a0074079006801a01e295be,0x7001f0076943007174ea4f8000e,0x201a01d07901a01a078e40c,0x1c1f1d901c9090008,0x21a125f121a12908,0x1c77661c79806,0x877661c79a66]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords30 : Array Nat := #[0x1c1f1d911c9191008,0x21515151a1a62918,0x7001f00764d10072adc4abc000e,0x801b006c01b007007b01ea957e,0x7001f00764d300712b5ab88000e,0x801b006c01b007007b01ea959e,0x2c00b002c00b00724bb92e4000e,0x1002c01600b00e01ec0f573cd,0x2cb2cb428a006,0x7001f00757540072941a4fc000e,0x201b01b01b01c07b07ae42c,0x1c1f1d921c9292008,0x21b121b125e12928,0x1c1f1d931c9393008,0x2141b1b141460938,0x2cb2cb7279c06,0x8b2cb7279e76,0xb80e000280501202402800b,0x2800005005009009005005c,0xe1ee7bb37176e0048024012000d,0x170837dd9ae0048024012009d,0x424f878e1a4900240090024000e,0xa7388ae207800240090024009e,0xe1fe7d000a005cdcddbc00a000d,0x1708800a005df7e6bc00a005d,0x464f9001400578e5a480014000e,0xa73900140058ae60790014005e,0x4c0139625a849621a7e1040000e,0x8013a7fe57fa7fa57e4df83eee,0x8004c023ccf0087334ca0000d,0x801300467bf00427be572086ee,0xfbcd780280501202402800b,0x56780280501202402805b,0xa9c4bb800a005004802400a000d,0x154b800a005004802400a005d,0x9cba4ee81b9a3f00240090024000e,0x80148ab9e2e00240090024009e,0x4296e8d25c7f00240090024000e,0x8014004a33f00240090024009e,0x9cbe4ef001400581bda3e0014000e,0x801500140058abde2f0014005e,0x4696f00140058d21c7e0014000e,0x80150014005004a33e0014005e,0x4c0139f25cb29f21cb02240000e,0x1004c02a01500a0052b7c62ed,0xe21e6fb3d17700048024012000d,0x16fc383d9b00048024012009d,0xb8c005c300101200404800b,0x2001806001009001009001c,0x41e3e93f9a4f00240090024000e,0xa2be9cfa07e00240090024009e,0xe2280073ea001cdf8006ee2000d,0x10007846001df88007362001d,0x4658f0045a85963841669e0000e,0xaa010046581a80138096003f0e,0x4c00193fc00178fc0016938000e,0x80019cfc0018afc00181fc001e,0x8004c023cd5008195b9a6000d,0x801300467c100415ce9f00870e,0xfc0005b000101200404800b,0x4006d000101200404801b,0x9cc207093c1a4100240090024000e,0xa2b00049e3000240090024009e,0xa9f00065e00010048004012000d]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords31 : Array Nat := #[0x10006a600010048004012001d,0x4234fa5c1c8100240090024000e,0x8014004a34100240090024009e,0x9cc400193c400181c40016900000e,0x800100540018ac400178c4001e,0x467cf0045cb39f3889672b8000e,0x100540220150095700024630d,0x4c001a5c40018d380017200000e,0x8001005400100500018d00001e,0x5a52879a1ad900240090024000e,0xa7688ba20a800240090024009e,0x59e6e94b9adf00240090024000e,0xa2ee9dba0ae00240090024009e,0x4228a22492406,0xa28a22492496,0x5a62598904ac0059b0f6c24000e,0xaa93aa49412005a6139848482e,0x440400046654005a5be7be0000e,0x80400047182005b0f0bab8f2ee,0x4c013010a6550059efe96e0000e,0x8013010b183005aeb0c3b8f30e,0x16ea0e9e452009009009000c,0x143821bcb120048024012009d,0x5b05eb87a64200240090024000e,0x8046004accf00240090024009e,0x5ae20c18264300240090024000e,0x80140122cd100240090024009e,0x944a22492496,0x5b153c549442005a13e84e0000e,0x80150054015005ad01b3fcb42e,0x440400046ac2005a7fe8de0000e,0x10054022015009011802516ed,0x4c013010aac3005a37e9fe0000e,0x1004c02a01500a0050091170d,0xe24e71000a005cf4ddc800a000d,0x16fc800a005e0fe6c800a005d,0xe25800738a001cf78006ee6000d,0x100077e6001e108007366001d,0x42595965041c0041a7f69e4000e,0xaa03a809382004258396083f2e,0xb980040280171800402800b,0x200100500180c001005001c,0x45e4400140059411a550014000e,0xa2c400140059d120840014005e,0x4c001791400194140016950000e,0x80018b140019d140018214001e,0x8004c02265c008736f9b2000d,0x801300455d400427c39f08872e,0xfc4004028016c400402800b,0x400402801b4400402801b,0x9cca072001400593c9a430014000e,0xa2b200140050049e320014005e,0x9ccc00181cc00193cc0016908000e,0x80018acc001005000178cc001e,0x427d59f5089c0041cb172bc000e,0x100500255c20080050024632d,0xaa2000400a001979000400a000d,0x1000400a001a99000400a001d,0x463550014005a5c9c830014000e,0x80150014005004a3430014005e,0x4c0018d50001a5cc0017208000e,0x8001005400100500018d08001e,0x5e529001400579a5ad80014000e,0xa76900140058ba60a90014005e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords32 : Array Nat := #[0x5e61f005db1598784a66c20000e,0xaa91005e611aa414109840480e,0x4003a005e5c4004264e7be4000e,0x803a005f0f20043180babcf2fe,0x5de74001400594d1ae50014000e,0xa2f400140059dd20b40014005e,0x4631458e31406,0xa31458e31456,0x4c013005df0400f264f96e4000e,0x8013005eeb200f3181c3bcf32e,0x17ea2005005e9f450005000c,0x1438800a00586fac4000a005d,0x5f05f0014005b87e6400014000e,0x80470014005004acce0014005e,0x5f151005e144c54144084e4000e,0x8014005ed030050014b3f8b40e,0x4003a005e8040042ac08de4000e,0x10050024047008005002516fd,0x5ee220014005c18a6410014000e,0x80150014005012acd30014005e,0x951454a31456,0x4c013005e38400f2ac19fe4000e,0x1004c02a01500a0050095172d,0x640199865b149861b0e1280000e,0x8019aa3e60faa3a60e503847ee,0x6400194bc00179bc0016b78000e,0x80019dbc0018bbc00182bc001e,0x4001900d25c50041eff9920000e,0x801900d30f30042eb1c5f8f31e,0x6400179d400194d40016b90000e,0x80018bd40019dd400182d4001e,0x440190045f0500da5bf9924000e,0x80190046eb300db0f1c5fcf33e,0x4c19419419406,0x819419419416,0x19001ea3001ea100144e000c,0x100061c6001870800561c001d,0x64019c53e145c53a13f50f8000e,0x8019004ad02004ad000048b3ee,0x64001c184001b88400198f8000e,0x800101240010050001b340001e,0x4001900d2805004237faaf8000e,0x100500240490080050025171d,0x64001b88c001c18c00198fc000e,0x80010054001012c001b348001e,0x44019004638500da7ffaafc000e,0x10054022015009012c025173d,0x815415019416,0xb006402fd5f00b7574dc0000d,0x8019005e84f005a84e59608fee,0xb006402fd6500b1b9bac6000d,0x8019005e851005965ea140900e,0xb006402e6ec00b75afad2000d,0x8019005d664005a853a148902e,0x160190178d20168d08ce000c,0x2019017d52016d50d4e20ec,0x58019005e882005a8805a20000e,0x2019012047012046012d7ec,0x58019005e883005968ea1f8000e,0x2014017049014014048d80c,0x58019005d694005a881a1fc000e,0x201501501501604b04ad82c,0xf5ccb80280501202402800b,0x55b80280501202402805b]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords33 : Array Nat := #[0xf600059800101200404800b,0x4006b800101200404801b,0x10e70e6e3c2009009009000c,0x142c215ca820048024012009d,0xf640040280166400402800b,0x400402801ae400402801b,0x11e72005005e6f3c0005000c,0x142c800a005857aa0000a005d,0x13001e73001e710013be000c,0x1000616600185880054fc001d,0x1001301184201084083e000c,0x2013011cc2010cc0cbe17ec,0xee010501090105008,0xc2e9ee005005009009005000c,0x2f5599554,0xc300019f0001009001009000c,0x21f191914,0x8450627e6020048024012000d,0x2fff99994,0xc320010050019f2001005000c,0x2151f1514,0x8c50c00a00589f180000a000d,0x2f55ff554,0x980062840018a00004bfc000d,0x21f1f1f14,0xab44c7800a005004802400a000d,0x1557800a005004802400a005d,0x9d820a09481ad100240090024000e,0xa2e00061e6000240090024009e,0x4302eb7ba5b200240090024000e,0x803b0062c3f00240090024009e,0x9d8a0a200140059489ad30014000e,0xa2e200140050061e620014005e,0x4702f0014005b7be5b00014000e,0x804100140050062c3e0014005e,0x4c013c2fe132c2fa1304eb8000e,0x80130062c720062c700060aaee,0x4001300467f200427f057e0000e,0x201301104101003b018ceec,0xc5ea1e005005009009005000c,0x9241452491406,0xfabe0aeb9ef200240090024000e,0x112be20014005aebdef00014000e,0x4c013011237200fa37057b8000e,0x2fffffff4,0x9d7a51e8279acf00240090024000e,0x801a8b79e5e00240090024009e,0xab700066400010048004012000d,0x10006ac00010048004012001d,0x42df0c0c25b300240090024000e,0x801a00d6c4100240090024009e,0x9d8c001828c001948c0016b48000e,0x80018b8c0010068001798c001e,0x470c10046133c3013b084b8000e,0x801a0046c73006801ab1b8ab0e,0x4c001c0c4001b7c400196b8000e,0x8001010c0010068001b100001e,0x4001300467f300415fe9fb8000e,0x201301104301001a035cf0c,0xc60001a20001009001009000c,0xe2bb0af79ef300240090024000e,0x9819812412406,0x114001af8c001aec40017bb8000e,0x44045004637300e15f08db8000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords34 : Array Nat := #[0x5a99e8f65d0f00240090024000e,0x801a00623cf00240090024009e,0x5a3dfa681d1100240090024000e,0x801a00623d100240090024009e,0x9a6222492496,0x5a865a19092c0059d4174fc000e,0x1006803165200b00680306c2d,0x440400046894005aa309024000e,0x1006802204100b00680311ffd,0x4c013010a895005a40fa8b8000e,0x1004c03004300b0068031201d,0xb474639e6920048024012000d,0x580450111682005a4018ffc000e,0x9d7e51f0014005827dace0014000e,0x801b00140058b7de5f0014005e,0x9d84001948400182840016b40000e,0x8001006c0018b840017984001e,0x430c3c3093b2004213184bc000e,0x801b006c01b0042c71b1bcab2e,0xaba000400a001991000400a000d,0x1000400a001ab1000400a001d,0x46df20014005c0ca5b10014000e,0x801b001400500dec430014005e,0x4c001b7cc001c0cc00196bc000e,0x8001006c00100f4001b108001e,0x40013004560400427f19fbc000e,0x201301101b01003d037cf2c,0xc62001005001a22001005000c,0xe6bb20014005af7def10014000e,0xfc001aecc001af840017bbc000e,0x4003f00e55f200423718dbc000e,0x9c11419c11406,0x5e99f00140058f61d0e0014000e,0x801b001400500623ce0014005e,0x5e85f005dd43a17892674f8000e,0x1006c02e01b00c59400306c0d,0x4003a005ea32004288e9020000e,0x1006c02e01b00800ec0311fed,0x5e3e50014005a689d130014000e,0x801b001400500623d30014005e,0x9b1456231456,0x4c013005e41500f288fa8bc000e,0x1004c02e01b00c00f4031203d,0xbc74c00a0058e71a4000a000d,0x5c03f005e40300f96808ff8000e,0x64019a165d42a161d402480000e,0x1006403601b00d006ac9c6bed,0x64001a6840018f780017440000e,0x8001006c00100680018f40001e,0x4001900d2a33004240ea220000e,0x1006403601b008006806b200d,0x640018f90001a68c0017448000e,0x8001006c00100680018f48001e,0x44019004641400daa31a224000e,0x1006402201b00d006806f202d,0x816c16819416,0xc80063a40018e80004d1c000d,0x6401900e640200e240059f8000e,0x3a40003005003009003000c,0x2c80003005003009003005c,0x8bf60bd79f5b4c00240090024000e,0xa77d007a53d00240090024009e,0xebfd000df0f000c009000c000e,0x8053000ebb8000c009000c009e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords35 : Array Nat := #[0x8bfe0bf001400579fdb4e0014000e,0xa77f0014005007a53f0014005e,0xebff000c005000df0d000c000e,0x8059000c005000ebb9000c005e,0x4c013b23e14fb23614d2b40000e,0x8013007b0c9007b0c800793d0e,0xc013000e38f000e38d000c000e,0x1004c006059001814c007610d,0xac04d0000a005004802400a000d,0x1569800a005004802400a005d,0xea0c50c90c06,0xaa0c50c90c56,0x15b038b1265cf00240090024000e,0x8014007adf800240090024009e,0xea0ea0c90c06,0x940ea0c90c96,0x1730390014005b1225cd0014000e,0x80150014005007adf90014005e,0xea0c50ea0c06,0x950c50ea0c56,0x4c013017280f015a80d3440000e,0x1004c02a01500a005003d636d,0x8c560d57a55b6400240090024000e,0xa795007a55500240090024009e,0x881ae51d864d40048024012000d,0x1441803cec60048024012009d,0x42d52b90e6c400240090024000e,0x8053007b08300240090024009e,0xac514949ac853a9a505046e50000e,0xab15007a6b3007a6950079ba9e,0x4720400466e2bb4cf537c94000e,0x80590044059007b116007a5f8e,0x4c013c7514c4b608bc48594000e,0x8013007b1d5007ad87007a178e,0x400130046b4400411938e94000e,0x801300440590040053007a838e,0x9ea20e895a1b7900240090024000e,0xa3280079ea800240090024009e,0xaaaaaa2492406,0xaa4aa2492496,0x15ad57c21a6c500240090024000e,0x8014007ae4600240090024009e,0x42aaaa2492406,0x944aa2492496,0x17320501726e3c44cf569794000e,0x80150054015007aed60079f38e,0x46a46aaaaa806,0x954554aa4aa6,0x4c0130172b450159196a094000e,0x801300540150050014007a3b8e,0xec15000df9f000c009000c000e,0x806b000ebe8000c009000c009e,0x5ad6ab96e6f400240090024000e,0x806b007b09b00240090024009e,0x5b23abda4fe9005a70c7edc000e,0x806b007b1ac005806b007a68ae,0xc040000ef81000eeeb000c000e,0x8040000c059000c06b000eec6e,0x4c013010b252005ad9ab294000e,0x801300780a2005806b007b106e,0x5b076b8da67200240090024000e,0x806b007ace700240090024009e,0xaa0ea0c90c96,0x16838383090909008]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords36 : Array Nat := #[0x2141e83090909098,0x580bc01731c4005b12bb1e0000e,0x80150054015005806b007ad17e,0xea0ea0ea0c06,0x950d50ea0ea6,0x13134283168383008,0x213151514141e838,0x8c5e0d700140057a5db660014000e,0xa7970014005007a5570014005e,0xac6949a9a6850a9ab05346e58000e,0xab1b007a69b007a6ad0079babe,0x4320abb64f5900426dc7c9c000e,0x8053007b11c0040053007a5fae,0x884ae6800a005764936800a000d,0x1443000a00500f3b3000a005d,0x46d580014005b9266ca0014000e,0x80590014005007b0890014005e,0x4c013b620bcac7694ca859c000e,0x8013007ad8d007b1db007a17ae,0x4001300451990042b4a8e9c000e,0x801300440590040053007a83ae,0x9eaa0ea001400595a9b7b0014000e,0xa32a00140050079eaa0014005e,0xaaa145aaa1406,0xaa1454aa1456,0x15b20bc464f5c015a6dd979c000e,0x8014007aedc00500140079f3ae,0x42aaaa42aa806,0x944aa4144aa6,0x172d5d0014005c2326cb0014000e,0x80150014005007ae4c0014005e,0x46a145aaa1406,0x951454aa1456,0x4c013017119c015ab4ba09c000e,0x801300540150050014007a3bae,0xec17000c005000df9d000c000e,0x8071000c005000ebe9000c005e,0x5f234005e712bd8cfe37ed4000e,0x8071005c071007b1a6007a688e,0xc03a000eef1000ef7b000c000e,0x803a000c071000c053000eec7e,0x5ed700014005b9866fa0014000e,0x80710014005007b0a10014005e,0x4c013005eda000f324cb29c000e,0x8013005c071007809c007b107e,0x5f0770014005b8de6700014000e,0x80710014005007ace60014005e,0xaa0c50ea0c56,0x5c0b6005f131015b1beb1e4000e,0x8014005c0710050014007ad16e,0x940ea0d40ea6,0x17890505898905008,0x21505051e8905058,0x131317893c8989008,0x213151514141e898,0x64019b47e1dfb4761dd2d80000e,0x8019007b159007b1580079460e,0x64019c7b14f4b6c8bf487d4000e,0x8019007b1ed007adb7007a208e,0x4001900d32220042dcab4d4000e,0x801900780d20040053007b196e,0x64019b6e0bfac7c94fa87dc000e,0x8019007adbd007b1f3007a20ae,0x440190046dd000db21cb4dc000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords37 : Array Nat := #[0x8019004405900780cc007b197e,0x937a57a57a56,0x934654257a56,0x64019c59e1f2c59a1f051b8000e,0x8019007ad32007ad300078b6ee,0x659aaaaaaa806,0x994aa4aa4aa6,0x64019034f223015adcfc620000e,0x801400780490050014007ad48e,0x419aaa42aa806,0x640190172dd5033721dc624000e,0x80150054015007804b007ad4ae,0x45946aaaaa806,0x935555147a56,0xc019000e41f000e41d000c000e,0x1006400607100181ac0076a0d,0x58019005eb74005922390d4000e,0x8019005c071005806b007a8c8e,0x58019005d229005ab7a90dc000e,0x8019005c071005806b007a8cae,0x935e55a57a56,0x58019005e8b2005a8b05ae0000e,0x201901707101606b01edaec,0xd90ea0ea0c06,0x990ea0ea0ea6,0x16191783168383008,0x214174914141e838,0x16191789168989008,0x2151515164b1e898,0xacc4d3800a005004802400a000d,0x1563800a005004802400a005d,0x9e420d09541b6100240090024000e,0xa3100079e9000240090024009e,0x43046b81a5e200240090024000e,0x8053007ac5700240090024009e,0x9e4a0d200140059549b630014000e,0xa31200140050079e920014005e,0x470470014005b81e5e00014000e,0x80590014005007ac560014005e,0x4c013c35e162c35a1604f78000e,0x8013007aca2007aca00078adee,0x400130046822004282058a0000e,0x201301105901005301ed1ec,0xc8ea4e005005009009005000c,0xaaa1452491406,0x15ac10af19f2200240090024000e,0x172c120014005af1df200014000e,0x4c01301723a2015a3a05878000e,0xf00c50c90c06,0xb00c50c90c56,0xc30c302492406,0xb06302492496,0xf00f00c90c06,0xb00f00c90c96,0xc30145c301406,0xb01456301456,0xf00c50f00c06,0xb00c50f00c56,0x4d3c30c30c006,0x936306306306,0xd30f00f00c06,0x930f00f00f06,0xc301452491406,0x2f3539354]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords38 : Array Nat := #[0x2f3f39394,0x2f353f354,0x1bb068b36665f00240090024000e,0x801a007ae2800240090024009e,0x1bad6fc27a6f500240090024000e,0x801a007ae5e00240090024009e,0x10868686090909008,0x21a1e86090909098,0x1bb23bc6a4fec01ba70d99dc000e,0x801a007af6c006801a0079fcae,0x440b900471c101bb12eb424000e,0x801a0044059006801a007ac86e,0x4c013028f25301bad9fc3e0000e,0x80130078043006801a007acb8e,0x10131186108686008,0x2131143101a1e868,0x1bac28afd9fb200240090024000e,0x1140450172f8401baeeebae0000e,0x9a0f00c90c96,0x5b0c302492406,0x9a6302492496,0x5b0c305b0c006,0x9a63059a6306,0xf00f00f00c06,0x9a0f00da0f06,0x4d3c305b0c006,0x9363059a6306,0x2f3f3f3f4,0x1d30690014005b36265d0014000e,0x801b0014005007ae290014005e,0x1d323501d2713c68cfe699d4000e,0x801b006c01b007af660079fc8e,0x400b301d313400431bbb420000e,0x801b006c01b0040053007ac87e,0x1d2d750014005c2926fb0014000e,0x801b0014005007ae640014005e,0x118c05058c8c05008,0x21b05051e8c05058,0x4c01301d2da5027724dc3e4000e,0x8013006c01b007803d007acbae,0x1013118c108c8c008,0x213111b103d1e8c8,0x1d2c2a0014005afddfb00014000e,0xfc03f01d2ef4015af7ebae4000e,0x9b0c50f00c56,0x5f05f0c30c006,0x9b5db6306306,0x9b0db0f00f06,0x5f0145c301406,0x9b1456301456,0x4d35f0c30c006,0x935db6306306,0x6401901d289f01ba89d3680000e,0x1006403601b00d006803d6c6d,0x6401901d2b7501b9226a2d4000e,0x8019006c01b006801a007a448e,0x10193486108686008,0x2191b1b101a1e868,0x6401901d122c01bab7ba2dc000e,0x8019006c01b006801a007a44ae,0x1119118c368c8c008,0x219111b1a1a1e8c8,0x936db69a7a56,0x9345b41a7a56]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords39 : Array Nat := #[0x6401901d243201ba4305ab8000e,0x87ebaf571c4ce0048024012000d,0x10082200ec00048024012009d,0x8c6de9b836db6a00240090024000e,0x80209e6e55b00240090024009e,0x42e3db5326be00240090024000e,0x8020013707d00240090024009e,0xac3a6b052385389a39b9a13f8000e,0x8020ac3e6b100800209a3dba7e,0x471ce00454beb5f216b2ef8000e,0x802000471cf0080020b606176e,0x4c013c7fa6e0bb35f2b3d34000e,0x8013016c05b0080020c4425f6e,0x400130046b3e00423ab4634000e,0x8013004405b00400200136836e,0x9e9a5668399b7700240090024000e,0x80208c99ea600240090024009e,0x143080b5466bf00240090024000e,0x8020004ae4000240090024009e,0xb2cb2c2492406,0x94b2c2492496,0x42cb2c2492406,0x944ac2492496,0x17405dc7fe6e1c4365eb3d40000e,0x801500540150080020bb41f36e,0x4405d0046b3f014282b4640000e,0x801500440150048020004a3b6e,0x4d3b2cb2cb006,0x93555514b2c6,0x8c0de83830db5200240090024000e,0x80209e0e54300240090024009e,0x7001a46001007001009000c,0x2001c86001007001009001c,0x1c007b00df15001c0070024000e,0x80070136bbe001c0070024009e,0x8c1400183140017a140016d50000e,0x80019e1400100800019514001e,0x46c950046155b24cad6854c000e,0x802000470cf0080020c3393d6e,0x1c001b014001001c0017c4c000e,0x8001016c001001c001aefc001e,0x1c0070046395001c0078e4c000e,0x1001c02205b003801c09b616d,0xac3000668c0010048004012000d,0x10006b500010048004012001d,0x142c4fc0fa5d500240090024000e,0x8020004adfe00240090024009e,0x1c1b011c12406,0x81b011c12416,0x1c7b2c1c72406,0x874ac1c72496,0x174001c0fc001b138001974c000e,0x800100540010080001b7fc001e,0x4405d00468150140d16a04c000e,0x100540220150090080025638d,0x1c1b011c1b006,0x815411c1b016,0x5ae55b5926ee00240090024000e,0x8020019709500240090024009e,0x1c007b06dfa5001c0070024000e,0x80070196bee001c0070024009e,0x5af6bc8e0feb0059fbd9c18000e,0x802001971ad0058020019668be,0x440400047250005acabb650000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords40 : Array Nat := #[0x802000440a000580200197108e,0x1c007010af83001c007bb94000e,0x8007010805b001c0070196ec8e,0x5ae38c1e267300240090024000e,0x80200196ce900240090024009e,0x2df7efd12244807,0x48097d12244897,0x87b2c1c72496,0x5805d02f71c5005ac7ec494000e,0x8015005401500580200196d19e,0x23008fd2df7e807,0x454895248097d7,0x1c7b2c1c7b006,0x875551c7b2c6,0xac6269852605089a99b9c14b8000e,0x8020ac6669900800209a9dbaae,0x8c7400183740017a740016db0000e,0x80019e7400100800019574001e,0x42edbc820f5b0041f2d9b58000e,0x8020013711d004002001365fbe,0x885800573000176580049b0000d,0x1000621a0010100005d9a001d,0x46d8a0044bc8c76216d5320000e,0x80200046d8c0080020c76617be,0x4c001b568001b92c0019b20000e,0x8001016c0010080001c22c001e,0x40013004519b00423adad20000e,0x8013004405b0040020013683be,0x9eac00183ac00195ac0016de8000e,0x80018cac00100800017aac001e,0x14311bc824f5d01425ed9b5c000e,0x8020004aedd00480200049f3be,0xb01b01b01b006,0x81b01501b016,0x42cb2c42cb006,0x944ac4144ac6,0x174001b570001c2340019b24000e,0x800100540010080001b934001e,0x4405d004519d014282dad24000e,0x801500440150048020004a3bbe,0x4c1b01b01b006,0x81541501b016,0x5f1e6005d4eeb6b21fb2fb8000e,0x8020005f1e70080020b6c6206e,0x5ed25005e1e5b48cb66878c000e,0x8020005f15f0080020c579466e,0x4003a005f2200042d3bb710000e,0x8020005c0d000400200137198e,0x5edba005cbf8c7c21fd53e0000e,0x8020005edbc0080020c7c620be,0xa04638208e36,0x4c013005edd200f2d3dc858000e,0x8013005c05b0080020031b199e,0x934634208e36,0x5f169005e1f3c5a147087b8000e,0x8020005ed330080020b4b8b70e,0x5c0d1005f221014318eb724000e,0x802000480470048020004ad46e,0x5ec5ecb2cb006,0x945ec514b2c6,0x42c5ec42cb006,0x5c05d005edd4031f18fc85c000e,0x801500540150080020012ad4be,0x954554a04a36]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords41 : Array Nat := #[0x4d35ecb2cb006,0x64019c8ba710bd75fbb3f74000e,0x801901cc0730080020c682686e,0x1c001b074001001c0017e8c000e,0x800101cc001001c001afbc001e,0x1c00700d2ef3001c007bdd4000e,0x800700d0073001c0070136ec9e,0x64001b5c8001b98c0019be0000e,0x800101cc0010080001c28c001e,0x440190046da200dacadc918000e,0x801900440730080020025b109e,0x64001c1e4001b8e400199b8000e,0x800101cc0010080001b3a0001e,0x6401902c31330142c7fc6e0000e,0x801900480730048020004ad18e,0x81b011c1b016,0x874ac1c74ac6,0x19018b018b018b008,0x201150120018b018,0x1119118b368b8b008,0x21511151220128b8,0x58019005eb6e005a43b4874000e,0x8019005c073005802001968c6e,0x1c007005e425001c007908c000e,0x1001c02e073003801c0cb6a6d,0x58019005d22b005a43dade0000e,0x8019005c073005802001968cbe,0x994635a08e36,0x58019005e8b300596bea2b8000e,0x2019017073016020065db0c,0x2c64bfd2df7e807,0x464947248097d7,0x1c75ec1c7b006,0x875ec1c7b2c6,0x1619178b168b8b008,0x215151516204a8b8,0x9e3a54e8339b5f00240090024000e,0x80208c39e8e00240090024009e,0xacf00066a00010048004012000d,0x10006b200010048004012001d,0x42e08c1225e300240090024000e,0x80200136c5900240090024009e,0x9e4c001834c001954c0016d88000e,0x80018c4c00100800017a4c001e,0x470d90046163c3613e08578000e,0x80200046ca30080020b278ae0e,0x4c001c124001b8240019778000e,0x8001016c0010080001b160001e,0x400130046823004162ea078000e,0x201301105b01002004dd20c,0xc90001a50001009001009000c,0x142bc8b039f2300240090024000e,0xb01b012412406,0x174001b04c001af240017c78000e,0x4405d00463a301416208e78000e,0x1a3098b5a66ef00240090024000e,0x80200062e5800240090024009e,0x1a2cdfc1ba66500240090024000e,0x80200062e2e00240090024009e,0x10808080090909008,0x2201880090909098,0x1a31abc8e4fed01a267d9c1c000e,0x80200062f6d00600200061fcbe,0x440a1004725101a30feb664000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords42 : Array Nat := #[0x8020004404100600200062cb6e,0x4c01302ef1c301a2d0fc4a0000e,0x8013006005b00600200062c88e,0x10131180108080008,0x2131141102018808,0x1a2bf8b099fb300240090024000e,0x11005d0112f8501a2ebebba0000e,0xcb2cb22492406,0x9acb22492496,0x1c1c811c12406,0x81c811c12416,0x1c7cb21c72406,0x87cb21c72496,0xc81c81c81c806,0x81c81681c816,0x472472cb2c806,0x9a47269acb26,0x1c1c811c1c806,0x81c811c1c816,0x1c74721c7c806,0x874721c7cb26,0xc81c812412406,0x21f171914,0x27ff77994,0x21f171f14,0x5b2cb22492406,0x9a6322492496,0x876321c72496,0x5b2cb25b2c806,0x9a63259a6326,0x4724725b2c806,0x9a47259a6326,0x1c7cb21c7c806,0x876321c76326,0x27ff77ff4,0x1d4075c8be711c67667b3f80000e,0x801b006c01b0080020bd81fc6e,0x1d4001c1bc001b378001998c000e,0x8001006c0010080001b8bc001e,0x4007502b71350042d0ec6d4000e,0x801b006c01b00400200136c89e,0x1d4001b5d0001c2940019be4000e,0x8001006c0010080001b994001e,0x440750046da4025f0ffc91c000e,0x801b004401b008002000decbbe,0x13018d018d018d008,0x2011b0120018d018,0x1013118d108d8d008,0x213111b1020378d8,0x1d4001b0ac001afe40017eb8000e,0xe407500e6ef50142ebfbde0000e,0x5c075005eb6f01a28bb4880000e,0x801b005c01b00600200062446e,0x5c075005e8a501a0da6a28c000e,0x1006c02e01b00c00800316c8d,0x103a1780108080008,0x21b171b102018808,0x5c075005d22d01a28bdade4000e,0x801b005c01b0060020006244be,0x9b45b6206236,0x1313178d3c8d8d008,0x213171b1820188d8,0x9345b4206236,0x5c075005e43301a16b090b8000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords43 : Array Nat := #[0x659cb2cb2c806,0x996db69acb26,0x816c11c1c816,0x876db1c7cb26,0x641c81c81c806,0x816c1681c816,0x459472cb2c806,0x9945b69acb26,0x1c93000670e0018024006000d,0x100800072510018024006009d,0x7246a9131d8c00240090024000e,0x8020007a9bd00240090024009e,0xa00e80c90c96,0x728f05b389b80071dbc1cf8000e,0x8020007a8f100700200079dc1e,0xc058000d6fe000e47c000c000e,0x8020000c059000c020000e481e,0x4c013016a920007249a49f0000e,0x8013007805b0070020007aa50e,0x930e80e00e86,0x729c09145d9100240090024000e,0x8020007a47700240090024009e,0xa00ea0c90c96,0x72cb2c2492406,0x947ac2492496,0x7005d01729210072a4d4a04000e,0x801500540150070020007a4a7e,0x950d50e00ea6,0x4d3b2c72cb006,0x935555147ac6,0x724529191d9200240090024000e,0x8020007a9c300240090024009e,0x3801e4a4714003801c012000d,0x1001c03d257003801c012009d,0x877a81c72496,0x716d4a3c89ba00707447708000e,0x8020007a8f300700200079dc7e,0x44058004692200712829250000e,0x802000440590070020007aa56e,0x1c0070169704001c0079208000e,0x8007007805b001c007007a487e,0x874681c77a86,0x72457a719d9700240090024000e,0x8020007a47900240090024009e,0x72aaaa2492406,0xa04aa2492496,0x877ac1c72496,0x7005d01729230071287a94c000e,0x801500540150070020007a4a9e,0x46a46a72aa806,0x954554a04aa6,0x875551c77ac6,0xa00ee0c90c96,0x877ae1c72496,0xa07ae5a07ae6,0xa00ee0e00ee6,0x877ae1c77ae6,0xa07ae2492496,0x955555a07ae6,0x728d85b989880071dec1db8000e,0x8020007a8d900700200079df1e,0x716eca36898a007077477c8000e,0x8020007a8db00700200079df7e,0xa07a84207a86]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords44 : Array Nat := #[0x1cddadd829801c95a958000c,0x202001eddc01c02001e95cc,0x440580044e08007290a5c58000e,0x802000440590070020007a90ce,0x4c0130168e0a007171ca420000e,0x8013007805b0070020007a90de,0x934684207a86,0x728dda37098c0071e0177fc000e,0x1008003d6fa00e008003c782d,0x72aaaa72aa806,0xa04aa4a04aa6,0x72cb2c72cb006,0x947ac5147ac6,0x7005d0170e0c007290ba424000e,0x1005402a01500e008003d72ad,0xc070000d72e000e4ac000c000e,0x8020000c071000c020000e4b1e,0x5c070005e95200712b29310000e,0x8020005c0710070020007aae6e,0xa00e80e00e86,0x5c070005ce38007293a5d18000e,0x8020005c0710070020007a93ce,0xa00e30e00e36,0x213175b1c201e888,0x930e30e00e36,0x5c070005e9540072af09324000e,0x1008002e07100e008003d2bfd,0xa00ea0e00ea6,0x5ec5ec72cb006,0x945ec5147ac6,0x175d17891c8989008,0x21515151c201e898,0x950d50e00e36,0x4d35ec72cb006,0x6401901ca95000724ca4ab0000e,0x801900780730070020007aae0e,0x1c00701c9734001c00792c8000e,0x80070078073001c007007a4b7e,0x877a81c77a86,0x6401901c8e3a007174ca4e0000e,0x801900780730070020007a93de,0x21911591c201e8a8,0x877a51c77a56,0x874651c77a56,0x6401901ca95500724cfabb8000e,0x1006403c07300e008003d2c1d,0x659aaa72aa806,0x994aa4a04aa6,0x877ac1c77ac6,0x19195c8b1c8b8b008,0x21515151c201e8b8,0x45946a72aa806,0x875551c77a56,0x990ee0e00ee6,0x875ee1c77ae6,0x995ee5a07ae6,0x990e30e00e36,0x875e51c77a56,0x990ea0e00ea6,0x875ec1c77ac6,0x729ce91a5d9f00240090024000e,0x8020007a45f00240090024009e,0x7246fa741da100240090024000e,0x8020007a46100240090024009e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords45 : Array Nat := #[0xa07a82492496,0x728f5a3d09bc0071dd1773c000e,0x1008003d6e200e008003c752d,0x4405800469240072a609264000e,0x1008002205900e008003d28fd,0x4c013016a925007249fa978000e,0x1004c03c05b00e008003d291d,0xe49864be7220048024012000d,0x7005d01717120072491923c000e,0xa00f00c90c96,0x730c302492406,0xa06302492496,0x730c30730c006,0xa06306206306,0xa00f00e00f06,0x4d3c30730c006,0x936306206306,0x732cb22492406,0x9a7b22492496,0x877b21c72496,0x732cb2732c806,0x9a7b269a7b26,0x472472732c806,0x9a47269a7b26,0x877b21c77b26,0x273f37394,0x7007501d29510072add4ac4000e,0x801b006c01b0070020007a4d7e,0x7007501d295300712b7ab8c000e,0x801b006c01b0070020007a4d9e,0x9b6db4207a86,0x7007501d0e3c007293ba4e4000e,0x1006c03601b00e008003d75ad,0x1158118c1c8c8c008,0x21b111b1c201e8c8,0x13135a8d1c8d8d008,0x2131b1b1c201e8d8,0x9345b4207a86,0x7007501d174200724c192fc000e,0x9b0db0e00f06,0x5f05f0730c006,0x9b5db6206306,0x9b0db0e00e86,0x9b0db0e00e36,0x4d35f0730c006,0x935db6206306,0x930db0e00e36,0x659cb2732c806,0x996db69a7b26,0x876db1c77b26,0x876db1c77a86,0x459472732c806,0x9945b69a7b26,0x876db1c77a56,0x8745b1c77a56,0x87fbafc00a0055c6133000a000d,0x1008400a005880bb0400a005d,0xac326aa9a31ba0523053213f0000e,0x80210084021ac366ab9a35ba6e,0x431ccb5fa17100414bc2ef0000e,0x8021008402100431cdb602177e,0x8c85ea100140058385b700014000e,0x802100140059e865610014005e,0x46e3f0014005b53a6bc0014000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords46 : Array Nat := #[0x80210014005013f07f0014005e,0x4c013bb3df31c7f26da3d3c000e,0x801300840210154055c4465f7e,0x4001300463b10042b3c463c000e,0x801300440210040055013e837e,0x9e9e5670014005839db760014000e,0x802100140058c9dea70014005e,0x1470810014005b5426bd0014000e,0x80210014005004ae410014005e,0x15c057c43e5f1c7f66db3d44000e,0x801400840210050014bb45f37e,0x4005701468310042b3d4644000e,0x801400480210040014004a3b7e,0xb6d145b6d1406,0x95145b6d1456,0x46d145b6d1406,0x951454ad1456,0x4d3b6db6db406,0x93555514b6d6,0xac4a6929a91ba2524850214b0000e,0x80210084021ac4e6939a95ba8e,0x8828005d8a0015c900049a4000d,0x100040420018838005d8e001d,0x42d84c74a1730040bc25308000e,0x802100840210042d86c74e179e,0x8c8c0017a8c001838c0016dc8000e,0x800100840019e8c001958c001e,0x46ed50045f33c808f559b50000e,0x80210044021013f117013e5f9e,0x4c001b914001b5500019b08000e,0x800100840010154001c214001e,0x4001300463b30041195ad08000e,0x801300440210040055013e839e,0x9ea400195a400183a40016de0000e,0x800100840018ca40017aa4001e,0x14711501465f3c80cf579b54000e,0x80210048021004aed70049f39e,0x15c001c21c001b5580019b0c000e,0x800100840010050001b91c001e,0x4005701468330041197ad0c000e,0x801400480210040014004a3b9e,0xb41b41b41b406,0x81541b41b416,0x46d46db6db406,0x954554ad4ad6,0x4c1b41b41b406,0x81541501b416,0x5b1e4b6ba20100594ec2fb0000e,0x80210084021005b1e5b6c2207e,0x5adb4c7aa2030058bf253c8000e,0x80210084021005adb6c7ae209e,0xa18614228a26,0x5ad2bb4a4b6c005a1eb87a4000e,0x80210084021005b165c59146ce,0x440400046d41005b21ab718000e,0x8021004402100580ca013f19ae,0x4c013010ad43005adccc850000e,0x801300840210058055031319be,0x934614228a26,0x5b16bc5a9472005a1f187bc000e,0x80210084021005ad31b4bcb72e,0x580cb0147194005b21bb720000e,0x802100480210048046004ad47e,0x580570317195005adcec854000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords47 : Array Nat := #[0x8014008402100500140122d49e,0x944a14144a26,0x5adb6d5adb406,0x955555adb6d6,0x46d46d5adb406,0x4d3b6d5adb406,0x8c25e8900140058325b580014000e,0x802100140059e265490014005e,0x8c2c0017a2c001832c0016d68000e,0x800100840019e2c001952c001e,0x42c9bb264adc004215b8564000e,0x8021008402100430d5c3513dce,0xb001005001a4c001005000c,0x2001005001c8c001005001c,0x2c00b0014005b025f1b0014000e,0x800b0014005013ebc40014005e,0x2c001002c001b02c0017c64000e,0x8001002c0010154001af14001e,0x2c00b002c00b004239b8e64000e,0x1002c01600b008015409f61cd,0xac6000400a0019a6000400a000d,0x1000400a001ad5000400a001d,0x146c550014005c1125db0014000e,0x80210014005004ae040014005e,0x15c001b150001c1140019764000e,0x800100840010050001b814001e,0x400570144d1c004281ba064000e,0x10050024021008005002563ad,0x2c1141b411406,0x81141b411416,0x2cb145b6d1406,0x8b1454ad1456,0x2c12c1b41b406,0x812c1501b416,0x5ee570014005b59a6ec0014000e,0x80210014005019f0970014005e,0x5ef65005dfc3c8c8fe59c10000e,0x8021005c021019f1a7019e689e,0x4003a005ecb1004324ab658000e,0x8021005c021004009a019f10ae,0x2c00b0014005b085fab0014000e,0x800b0014005019ebf40014005e,0x2c00b002c00b00f2f7dbb9c000e,0x800b002c00b00f0055019eecae,0x5ee3a0014005c1ea6710014000e,0x80210014005019eceb0014005e,0x2ffc285fffc2807,0x48428525fc2857,0x5c057005ec8402df1bfc49c000e,0x8014005c0210050014019ed1be,0x20e8bff21fff807,0x450921205097f7,0x8b145b6d1456,0x2cb2cbb6db406,0x8b2cb514b6d6,0x64019bd7dfc1c8b270a3f7c000e,0x8019008402101b406dc686687e,0x64001b974001b5b00019bc8000e,0x8001008400101b4001c274001e,0x4001900d2cb30042d9cc910000e,0x80190084021004006d025310be,0x2c001002c001b08c0017ea4000e,0x8001002c00101b4001afd4001e,0x2c00b002c00b00daeedbddc000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords48 : Array Nat := #[0x800b002c00b00d806d013eecbe,0x64001b8ec001c1ec00199bc000e,0x8001008400101b4001b3a8001e,0x640190146c8502c712dc6e4000e,0x80190048021004806d004ad1ae,0x19018501850185008,0x2012101140185018,0x10193485108585008,0x2141221101412858,0x812c1b41b416,0x8b2cb4ad4ad6,0x58019005e441005ab6c487c000e,0x8019005c021005806d019e8c7e,0x58019005e4430059225adc8000e,0x8019005c021005806d019e8c9e,0x995e14228a26,0x2c00b002c00b005a42b90a4000e,0x1002c01600b00b01b40cf6acd,0x2cb2cb4228806,0x58019005d6c4005a8b1a2bc000e,0x201901702101606d067db2c,0x2c64bff2dfff807,0x464921251897f7,0x16191785168585008,0x2141721141448858,0x2cb2cb5adb406,0x8b2cb5adb6d6,0x9e3e54f0014005833db5e0014000e,0x802100140058c3de8f0014005e,0x9e44001954400183440016d80000e,0x800100840018c440017a44001e,0x430dbc3693e20042161857c000e,0x802100840210042ca1b27cae2e,0xad2000400a0019a9000400a000d,0x1000400a001ac9000400a001d,0x46e0a0014005c12a5e10014000e,0x80210014005013ec5b0014005e,0x4c001b82c001c12c001977c000e,0x800100840010154001b168001e,0x4001300456340042821a07c000e,0x201301102101005504fd22c,0xc92001005001a52001005000c,0x146bca0014005b03df210014000e,0x15c001af2c001b0440017c7c000e,0x40057014562200423a18e7c000e,0xb41141b411406,0x1a70990014005b5a26ed0014000e,0x802100140050062e590014005e,0x1a71a501a6683c8ccfe79c14000e,0x802100600210062f670061fc9e,0x4009b01a7104004324bb660000e,0x80210060021004003b0062cb7e,0x1a6ce50014005c1d266b0014000e,0x802100140050062e340014005e,0x11810505818105008,0x2210505188105058,0x4c01301a6d1502d71bdc4a4000e,0x8013006002100600550062c8ae,0x10131181108181008,0x2131121103b18818,0x1a6bfa0014005b09dfb10014000e,0xf805701a6ec400faf7fbba4000e,0x1bc06fc67e681c8b670b3f84000e,0x801a0084021006801abd85fc7e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords49 : Array Nat := #[0x1bc001c27c001b5b80019bcc000e,0x800100840010068001b97c001e,0x4006f02571050042d9ec914000e,0x801a0084021004001a00d6cb9e,0x1bc001b390001c1d400199a4000e,0x800100840010068001b8d4001e,0x4406f0046d1402bf12fc6dc000e,0x801a0044021006801a013ec8be,0x13018701870187008,0x20121011a0187018,0x10131187108787008,0x2131121101a35878,0x1bc001afec001b0a40017ebc000e,0xe006f0146ec500e2eefbde4000e,0x5806f01a68c1005ab6d4884000e,0x801a0060021005801a0062447e,0x5806f01a68c30059227adcc000e,0x801a0060021005801a0062449e,0x9a62141a6226,0x5806f01a4dac005a8aba2a4000e,0x1006803002100b00680316cad,0x11401181168181008,0x21a1121161a18818,0x13134287168787008,0x2131821161a18878,0x9346141a6226,0x5806f01a56b2005a43190bc000e,0xcf3145cf31406,0x9b145cf31456,0xcc1cc1cc1cc06,0x816c1cc1cc16,0x433cf3433cc06,0x9b6db433cf36,0x2c1141cc11406,0x81141cc11416,0x2cb145cf31406,0x8b145cf31456,0x2c12c1cc1cc06,0x812c1cc1cc16,0x2cb2cb433cc06,0x8b2cb433cf36,0xcc1141cc11406,0x2b55ff554,0x21b1f1f14,0x5f3145cf31406,0x9b1456331456,0x5f35f3cf3cc06,0x9b5db6336336,0x4335f3433cc06,0x9b5db4336336,0x8b1456331456,0x2cb2cbcf3cc06,0x8b2cb6336336,0x2bbbffff4,0x659cf3cf3cc06,0x996db69acf36,0x641cc1cc1cc06,0x816c1681cc16,0x419cf3433cc06,0x996db41acf36,0x812c1681cc16,0x8b2cb69acf36,0x1c9380060050019c30006000d,0x10084006005001c940006005d]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords50 : Array Nat := #[0x768ea0075dbe5b309b21cf0000e,0x80210074021007a8eb0079dc0e,0xc052000e47e000d6fc000c000e,0x8021000c021000c053000e480e,0x7647000140059139d8e0014000e,0x80210014005007a9bf0014005e,0xa10c50e90c56,0x4c01300764a0015291a49f8000e,0x801300740210078055007aa51e,0x930e10e90e96,0x769c100140059141d900014000e,0x80210014005007a4760014005e,0xa10c50ea0c56,0x740570076a4f015a91b4a00000e,0x801400740210050014007a4a6e,0x940e10d40ea6,0x76d145b6d1406,0x951457ad1456,0x4d376db6db406,0x935555147ad6,0x768d20075dee5b909821db0000e,0x80210074021007a8d30079df0e,0x1ddd401d954dd2292952000c,0x202101d02101edd601e956c,0x4005200769040040e025c50000e,0x802100740210040053007a906e,0x756f2007477aa35098477e0000e,0x80210074021007a8d50079dfde,0xa14617a97a96,0x4c01300757220150e04a408000e,0x801300740210078055007a907e,0x934614297a96,0x768d70075e03a35898677f8000e,0x1008403a02100f5be003c780d,0x76a76aaaaa806,0xa14a14aa4aa6,0x7405700769050158e06a40c000e,0x1005003a02100a005003d728d,0x42a76a42aa806,0x944a14144aa6,0x76d76db6db406,0x955557ad7ad6,0xc06a000e4ae000d72c000c000e,0x8021000c021000c06b000e4b0e,0x5806a00769340058e325d10000e,0x80210074021005806b007a936e,0xa10e10e20e26,0x5806a00752b8005a94c9318000e,0x80210074021005806b007aaece,0xa10e10e90e96,0x2131d2116551e828,0x930e10e20e26,0x5806a0076af2005a94e9320000e,0x1008403a02100b01ac03d2bed,0xa10e10ea0ea6,0x16571d83168383008,0x2141d2114141e838,0x940e10d40e26,0x5ad76d5adb406,0x955555ad7ad6,0x4d376d5adb406,0x7645800140059199d980014000e,0x80210014005007a9c90014005e,0x756da007474aa3b09b47720000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords51 : Array Nat := #[0x80210074021007a8ed0079dcde,0x400520075288004291c9258000e,0x802100740210040053007aa5ce,0x5802c00a00592c1c6800a000d,0x1002c00a00500f497400a005d,0x8b1457a91456,0x2c00b002c00b015170a9220000e,0x800b002c00b0078055007a48de,0x8b2cb4297a96,0x7645d0014005a731d9d0014000e,0x80210014005007a47b0014005e,0x76a145aaa1406,0xa11454aa1456,0x74057007528d015a91da964000e,0x801400740210050014007a4abe,0x8b1457ad1456,0x8b2cb5147ad6,0xa10c50ef0c56,0xa15e17af7af6,0xa10e10ef0ef6,0x8b1457af1456,0x8b2cb7af7af6,0xa11457af1456,0x945e15147af6,0x6401900764d001b294a4ab8000e,0x80190074021007806d007aae1e,0x64019007575201b0e34a4c8000e,0x80190074021007806d007a937e,0x2191d2110531e848,0x2c00b002c00b01b173a92e0000e,0x800b002c00b007806d007a4bde,0x8b2cb7a97a96,0x8b2cb7a57a56,0x8b2cb4257a56,0x6401900764d501b294fabbc000e,0x1006403a02100f01b403d2c3d,0x65976aaaaa806,0x994a14aa4aa6,0x19191d85568585008,0x2141d2114141e858,0x41976a42aa806,0x8b2cb7ad7ad6,0x8b2cb5147a56,0x990e10ef0ef6,0x995e15af7af6,0x990e10e20e26,0x8b2cb5af7af6,0x8b2cb5a57a56,0xcb0cb0e20c06,0x990e10ea0ea6,0x8b2cb5ad7ad6,0x769cf001400591a1d9e0014000e,0x80210014005007a45e0014005e,0x768ef0075dd3a3b89b67738000e,0x1008403a02100f5b8003c750d,0x400520076a62004291e9260000e,0x1008403a021008014c03d28ed,0x764750014005a749da30014000e,0x80210014005007a4630014005e,0xa11457a91456,0x4c01300764a5015291fa97c000e,0x1004c03a02100f015403d293d,0xec98c00a00592f1c8000a000d,0x74057007649301597109238000e]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords52 : Array Nat := #[0xa10c50f00c56,0x770770c30c006,0xa16216306306,0xa10e10f00f06,0x770145c301406,0xa11456301456,0x4d3770c30c006,0x936216306306,0x7406f0076adf01ba94b4ac0000e,0x801a0074021006801a007a4d6e,0x7406f007693501b8e36a4cc000e,0x1006803a02100d006803d758d,0x10521d86108686008,0x21a1d21101a1e868,0x7406f00752bd01ba94daba4000e,0x801a0074021006801a007a4dbe,0x9a46169a7a96,0x13131d87548787008,0x2131d211a1a1e878,0x9346141a7a96,0x7406f00764c301b974092f8000e,0x9a0e10da0f06,0x5b07705b0c006,0x9a62159a6306,0x9a0e10da0e26,0x9a0e10da0e96,0x4d37705b0c006,0x9362159a6306,0x930e10da0e26,0x773145cf31406,0x9b1457b31456,0x773773cf3cc06,0x9b6db7b37b36,0x433773433cc06,0x9b6db4337b36,0x8b1457b31456,0x8b2cb7b37b36,0x2b353f354,0x659773cf3cc06,0x996db69a7b36,0x419773433cc06,0x996db41a7b36,0x8b2cb69a7b36,0x8b2cb69a7a96,0x8b2cb69a7a56,0x8b2cb41a7a56,0x1f01fdce94edcc94c28c000c,0x201f021021020020dd0950c,0x7c01fa331df45ba877225f0000e,0x801f00840210080020a335df6e,0x4001f01328fe004171a37f0000e,0x801f008402100400200136900e,0x7c01f5bc0778a339dfa25f8000e,0x801f00840210080020a33ddfce,0x4401f0045720013a8fc37f8000e,0x801f00440210080020013e901e,0x93861820aeb6,0x93461420aeb6,0x7c01fa345e02a341e002600000e,0x1007c0420210100082dec77ed,0x7c01f01468ff01428fd3800000e,0x1007c0240210090080025726d,0x7dfb2cb2cb006,0x94861514b2c6]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords53 : Array Nat := #[0x41fb2c42cb006,0x944a14144ac6,0x7dfb6db6db406,0x95555820b6d6,0x45f46db6db406,0x954554a04ad6,0x7c01fa391dc45b4874226b0000e,0x801f00840210080020a395dc6e,0x380064a80010038004e24000d,0x1000404200100380064ac001d,0x1c0070132484001c0075c08000e,0x80070084021001c0070136486e,0x7c00191c800191500017650000e,0x800100840010080001a714001e,0x4401f00464a20139284a450000e,0x801f00440210080020013ea57e,0x818411c1ac16,0x874611c7aeb6,0x7c001a71c00191580017658000e,0x80010084001008000191e0001e,0x7c01f0146a550141286a454000e,0x801f00480210048020004a4a8e,0x818411c1b016,0x874a11c74ac6,0x7c1b41b41b406,0x81541801b416,0x5801f019292e005974a38b0000e,0x801f008402100580200196930e,0x1c00701924b4001c0075cc8000e,0x80070084021001c00701964b6e,0x878611c78a26,0x5801f01912ba005a4cca518000e,0x801f008402100580200196aede,0x47c8a12c827fc7,0x878611c7aeb6,0x874611c78a26,0x5801f0192af3005a4cea520000e,0x1007c04202100b00800cb2c0d,0x2c7e8fd2df7e807,0x47c921248097d7,0x878611c7b2c6,0x874a11c74a26,0x59fb6d5adb406,0x955555a0b6d6,0x45f46d5adb406,0x7c01f5b60748a399dca26b8000e,0x801f00840210080020a39ddcce,0x7c001916800191b00017668000e,0x800100840010080001a72c001e,0x4001f013128a004249ca458000e,0x801f008402100400200136a5de,0x5800401600192d0004e30000d,0x1000401600101000064b8001d,0x2c00b002c00b013a48a5c20000e,0x800b002c00b0080020013e48ce,0x812c1801ac16,0x8b2cb420aeb6,0x7c0019170001a7340017670000e,0x80010084001008000191e8001e,0x7c01f014528c0142a5ba45c000e,0x801f00480210048020004a4aae,0x7c1b01b01b006,0x81841501b016,0x812c1801b416]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords54 : Array Nat := #[0x8b2cb4a04ad6,0x5c01f005d750019a92c38b8000e,0x801f005c0210080020019e931e,0x5c01f005e4d201992b4a510000e,0x801f005c0210080020019eae7e,0x47cba120826fe7,0x2c00b002c00b019a4ba5ce0000e,0x800b002c00b0080020019e4bce,0x8b2cb8208e36,0x8b2cb820aeb6,0x8b2cb4208e36,0x5c01f005e4d4019aaf1a524000e,0x1007c02e02101000800cf2c2d,0x2e7cbffa1fff807,0x47c921248097f7,0x5df5ecb2cb006,0x945e1514b2c6,0x41f5ec42cb006,0x8b2cb820b6d6,0x8b2cb4a04a36,0x99861820c716,0x818411c1c416,0x878611c7c716,0x812c1801c416,0x8b2cb820c716,0x81841801c416,0x994a14a04b16,0x995e15a0c716,0x875e11c7c716,0x875e11c78a26,0x8b2cb5a0c716,0x8b2cb5a08e36,0x1c72cb1c78806,0x875e11c7b2c6,0x8b2cb5a0b6d6,0x7c01fa3a5dd2a3a1dd026c0000e,0x1007c0420210100082dbc74ed,0x7c001a74400191b80017680000e,0x8001008400100800019180001e,0x4001f0132a63004249ea460000e,0x1007c042021008008009b290d,0x7c00191d0001a74c0017688000e,0x8001008400100800019188001e,0x4401f00464a4013aa61a464000e,0x1007c022021010008009f292d,0x81841801ac16,0xf80064c40019300004e3c000d,0x7c01f014649201424905c38000e,0x7c01f01a692f01a292d38c0000e,0x1007c03002100c0080031756d,0x7c01f01a6ae501a12b6a514000e,0x801f0060021006002000624d8e,0x101f4c80108080008,0x21f1821102018808,0x7c01f01a52bc01a2aeba51c000e,0x801f0060021006002000624dae,0x111f11814e8181008,0x21f1121182018818,0x9362162062b6,0x9346142062b6,0x7c01f01a64c201a24c05cf8000e,0x7dfcb2cb2c806,0x9a86169acb26,0x818411c1c816]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWords55 : Array Nat := #[0x878611c7cb26,0x7c1c81c81c806,0x81841681c816,0x45f472cb2c806,0x9a46169acb26,0x59fcb25b2c806,0x9a62159a6326,0x876211c76326,0x876211c76226,0x45f4725b2c806,0x9a46159a6326,0x876211c762b6,0x874611c76226,0x7dfcf3cf3cc06,0x9b6db820cf36,0x7c1cc1cc1cc06,0x816c1801cc16,0x41fcf3433cc06,0x9b6db420cf36,0x812c1801cc16,0x8b2cb820cf36,0x5df5f3cf3cc06,0x9b5db6206336,0x41f5f3433cc06,0x9b5db4206336,0x8b2cb6206336,0x8b2cb6206236,0x8b2cb62062b6,0x8b2cb4206236,0x21b171f14,0x3e3e3e304,0x2e3e3e3e4,0xeeeeeee04,0x2eeeeeee4,0x77ee77e04,0x27ee77ee4,0x373e37304,0x273e373e4,0xbbbbeee04,0x2bbbeeee4,0x3b3b3e304,0x2b3b3e3e4,0x77bb77e04,0x27bb77ee4,0x273b373e4]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleWordChunks : Array (Array Nat) := #[ruleWords0,ruleWords1,ruleWords2,ruleWords3,ruleWords4,ruleWords5,ruleWords6,ruleWords7,ruleWords8,ruleWords9,ruleWords10,ruleWords11,ruleWords12,ruleWords13,ruleWords14,ruleWords15,ruleWords16,ruleWords17,ruleWords18,ruleWords19,ruleWords20,ruleWords21,ruleWords22,ruleWords23,ruleWords24,ruleWords25,ruleWords26,ruleWords27,ruleWords28,ruleWords29,ruleWords30,ruleWords31,ruleWords32,ruleWords33,ruleWords34,ruleWords35,ruleWords36,ruleWords37,ruleWords38,ruleWords39,ruleWords40,ruleWords41,ruleWords42,ruleWords43,ruleWords44,ruleWords45,ruleWords46,ruleWords47,ruleWords48,ruleWords49,ruleWords50,ruleWords51,ruleWords52,ruleWords53,ruleWords54,ruleWords55]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def ruleIndexPages : Array Nat := #[0xb00a005004003002009008007006005004003002009008007006005004003002009008007006005004003002001000,0xb00a01501401301201301201101001101000f00e00f00e01501401501401301201301201101001101000f00e00d00c,0xb00a019018015014019018011010017016011010017016015014019018015014019018011010017016011010001000,0xb00a01501401501401501401101001101001101001101001501401501401501401501401101001101001101000d00c,0xb00a01901801301201b01a01501401901801301201b01a01501401901801301201b01a015014019018013012001000,0xb00a01501401301201301201501401501401301201301201501401501401301201301201501401501401301200d00c,0xb00a019018015014019018015014019018015014019018015014019018015014019018015014019018015014001000,0xb00a01501401501401501401501401501401501401501401501401501401501401501401501401501401501400d00c,0xb00a01901801301201b01a01101001701600f00e01d01c01501401901801301201b01a01101001701600f00e001000,0xb00a01501401301201301201101001101000f00e00f00e01501401501401301201301201101001101000f00e00d00c,0xb00a019018015014019018011010017016011010017016015014019018015014019018011010017016011010001000,0xb00a01501401501401501401101001101001101001101001501401501401501401501401101001101001101000d00c,0xb00a01901801301201b01a01501401901801301201b01a01501401901801301201b01a015014019018013012001000,0xb00a01501401301201301201501401501401301201301201501401501401301201301201501401501401301200d00c,0xb00a019018015014019018015014019018015014019018015014019018015014019018015014019018015014001000,0xb00a01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e00d00c,0xb00a00700600300200300200700600700600300200300200700600700600300200300200700600700600300200d00c,0x3d03c03b03a03903803703603503403303203103002f02e02d02c02b02a02902802702602502402302202102000d00c,0xb00a05205105004f04e04d04c04b04a04904804704604504402a04302a04202a04102a04002203f02203e02200d00c,0x3d03c06706606506406306206106005f05e05d05c05b05a05902c05802a05702c05602a05502405402205302400d00c,0xb00a07c07b07a07907807707607507407307207107006f06e02a06d02a06c02606b02606a02a06902a06802600d00c,0x3d03c09109008f08e08d08c08b08a08908808708608508408302c08202a08102808002607f02c07e02a07d02800d00c,0xb00a0a60a50a40a30a20a10a009f09e09d09c09b09a09909802a09702a09602a09502a09402a09302a09202a00d00c,0x3d03c0a60b90b80b70b60b50b40b30b20b10b00af0ae0ad05902c0ac02a0ab02c0aa02a0a902c0a802a0a702c00d00c,0xb00a0d50d40d30d20d10d00cf0ce0cd0cc0cb0ca0c90c80c70c60c50c40c30c20c10c00bf0be0bd0bc0bb0ba00d00c,0x3d03c0f10f00ef0ee0ed0ec0eb0ea0e90e80e70e60e50e40e30e20e10e00df0de0dd0dc0db0da0d90d80d70d600d00c,0xb00a10d10c10b10a1091081071061051041031021011000ff0fe0fd0fc0fb0fa0f90f80f70f60f50f40f30f200d00c,0x3d03c12512412312212112006106011f11e11d0ea11c11b11a11911811711611511411311206011111010f10e00d00c,0xb00a14114013f13e13d13c13b13a13913813713613513413313213113012f12e12d12c12b12a12912812712600d00c,0x3d03c15815708f08e1561551541221531521510ee15014f14e14d14c14b14a08e14914814714614514414314200d00c,0xb00a0a60a517117016f16e16d16c16b16a1691681671661651641630a516216116015f15e15d15c15b15a15900d00c,0x3d03c01f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317200d00c,0xb00a005004007006005004007006005004007006005004007006005004007006005004007006005004007006001000,0xb00a18818718618518418318218118017f17e17d17c17b17a02a17902a17802a17702a17602217502217402200d00c,0xb00a1a21a11a019f19e19d19c19b19a19919819719619519419319219119002a18f18e18d18c18b18a189022001000,0xb00a1b71b61b51b41b31b21b11b01af1ae1ad1ac1ab1aa1a91931a81931a702a1a602a1a518c1a418c1a302200d00c,0xb00a1cc1cb1ca1c91c81c71c61c51c41c31c21c11c01bf1be02a1bd18e1bc02a1bb18e1ba02a1b918e1b802a001000,0xb00a1e11e01df1de1dd1dc1db1da1d91d81d71d61d51d41d302a1d202a1d102a1d002a1cf02a1ce02a1cd02a00d00c,0xb00a1f61f51f41f31f21f11f01ef1ee1ed1ec1eb1ea1e91e81931e71911e602a1e518e1e41931e31911e202a001000,0xb00a2092081df2072062052042032022012001ff1fe1fd1a91931fc1931fb02a1fa02a1f91931f81931f702a00d00c,0xb00a22522422322222122021f21e21d21c21b21a21921821721621521421321221121020f20e20d20c20b20a001000,0xb00a24124023f23e23d23c23b23a23923823723623523423323223123022f22e22d22c22b22a22922822722600d00c,0xb00a25d25c25b25a25925825725625525425325225125024f24e24d24c24b24a249248247246245244243242001000,0xb00a2752742732722712701b11b026f25626e26d26c26b26a2692682672662652642632621b026126025f25e00d00c,0xb00a29129028f28e28d28c28b28a28928828728628528428328228128027f27e27d27c27b27a279278277276001000,0xb00a1581571df1de2a82a72a62a52a42a32a22a12a029f29e29d29c29b29a1de29929829729629529429329200d00c,0xb00a1f61f51711702bd2bc2bb2742ba25c2b92b82b72b62b52b42b31f52b22b12b02af2ae2ad2ac2ab2aa2a9001000,0xb00a2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e00d00c,0xb00a00700600700600700600700600700600700600700600700600700600700600700600700600700600700600d00c,0x3d03c2d42d32d22d12d02cf2ce2cd2cc2cb2ca2c92c82c72c602c2c502a2c402c2c302a2c20242c10222c002400d00c,0xb00a2e92e82e72e62e52e42e32e22e12e02df2de2dd2dc2db1932da1932d902a2d802a2d718c2d618c2d502200d00c,0x3d03c2fc2fb2fa2f92f82f72ed2f62eb2f52ea2f42f32f22f12ec2f01932ef02c2ee02a2ed2ec2eb18c2ea02400d00c,0xb00a31131030f30e30d30c30b30a30930830730630530430302a30202a30102a30002a2ff02a2fe02a2fd02a00d00c,0x3d03c3243230b832232132031f31e31d31c31b31a31931808302c31702a31602c31502a31402c31302a31202c00d00c,0xb00a20933733633533433333233133032f32e32d32c32b1e819332a19332902a32802a32719332619332502a00d00c,0x3d03c2092080b80b72f833b2f12f633933d33833c33a33b2f12ec1fc1930ab02c33a02a2f12ec33919333802c00d00c,0xb00a35735635535435335235134235034f34e34d34c34b30334a34934834734634534434334234134033f33e00d00c,0x3d03c36c36b36a1223693680eb0ea3673663650ea3643632c636236136035f35e35d35c2c22cd35b35a35935800d00c,0xb00a38127438037f37e37d25725637c25637b37a3793782db3773763753743733723712d72e237036f36e36d00d00c,0x3d03c2752741231223882f72ed2f626f25611d0ea3872f22f12f63862fb3852f93842f72ed2f63832f53822f400d00c,0xb00a14139f28f39e39d39c39b30a39a39939839739639539434a39339239139038f38e38d30a38c38b38a38900d00c,0x3d03c1583af0b83222a83ae1541223ad3ac3ab1223aa3a914e14d3a83233a73223a63a53a431e3a33a23a13a000d00c,0xb00a2093371713bf16f3be2bb2743bd2743bc3bb3ba3b92b52b43b83373b73353b63b53b43313b33b23b13b000d00c,0x3d03c2bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317200d00c,0xb00a005004003002009008007006005004003002009008007006005004003002009008007006005004003002001000,0xb00a3d63d53d43d33d23d13d03cf3ce3cd3cc3cb3ca3c93c802a3c702a3c60263c50263c402a3c302a3c202600d00c,0xb00a3eb3ea3e93e83e73e63e53e43e33e23e13e03df3de3dd02a3dc18e3db02a3da18e3d902a3d818e3d702a001000,0xb00a4003ff3fe3fd3fc3fb3fa3f93f83f73f63f53f43f33f202a3f102a3f002a3ef02a3ee02a3ed02a3ec02a00d00c,0xb00a41941841741641541441341241141040f40e40d40c40b40a40940840740640540440302a40218e401026001000,0xb00a42e42d42c42b42a42942842742642542442342242142040a41f40a41e40641d40641c02a41b02a41a02600d00c,0xb00a44344244144043f43e43d43c43b43a43943843743643540a43440843340a43240843102a43018e42f02a001000,0xb00a4574564554544534523fa45145044f44e44d44c44b44a40a44940a44840a44740a44602a44502a44402a00d00c,0xb00a47347247147046f46e46d46c46b46a46946846746646546446346246146045f45e45d45c45b45a459458001000,0xb00a48f48e48d48c48b48a48948848748648548448348248148047f47e47d47c47b47a47947847747647547400d00c,0xb00a4ab4aa4a94a84a74a64a54a44a34a24a14a049f49e49d49c49b49a499498497496495494493492491490001000,0xb00a1251242732724c04bf3fa3f94be4bd4bc4bb4ba4b94b84b74b64b54b44b34b24b14b03f94af4ae4ad4ac00d00c,0xb00a4dc4db4da4d94d84d74d64d54d44d34d24d14d04cf4ce4cd4cc4cb4ca4c94c84c74c64c54c44c34c24c1001000,0xb00a4f24f142c42b4f04d92a62a54ef4ee4ed4ec4eb4ea4e94e84e74e64e542b4e44e34e24e14e04df4de4dd00d00c,0xb00a4434425074f15064db16d16c5055045035025015004ff4fe4fd4424fc4fb4fa4f94f84f74f64f54f44f3001000,0xb00a01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e00d00c,0xb00a00700600300200300200700600700600300200300200700600700600300200300200700600700600300200d00c,0x3d03c51c51b51a51951851751651551451351251151050f50e02c50d02a50c02850b02650a02c50902a50802800d00c,0xb00a53153052f52e52d52c52b52a52952852752652552452302a52202a52102a52002a51f02a51e02a51d02a00d00c,0x3d03c54454354254154053f0b453e53d53c53b53a53953805902c53702a53602c53502a53402c53302a53202c00d00c,0xb00a55955855755655555455355255155054f54e54d54c54b40a54a40a54940654840654702a54602a54502600d00c,0x3d03c56d56c55f56b55d56a56956856756655a56556456356256156040a55f55e55d40655c02c55b02a55a02800d00c,0xb00a45758057f57e57d57c57b57a57957857757657557443540a57340a57240a57140a57002a56f02a56e02a00d00c,0x3d03c4574565625885835870b40b356758558158658258558456144940a56256158340a0a902c58202a58102c00d00c,0xb00a5a25a15a059159f59e59d59c59b59a59959859759652359559459359259159058f58e58d58c58b58a58900d00c,0x3d03c5b75b60ef0ee5b55b45b31225b25b15b00ee5af5ae50e5ad5ac5ab50c5195aa5a95a85a75a65a55a45a300d00c,0xb00a10d5ce5cd52e5cc5cb4a55ca5c95c85c75c65c55c45c35955c25c15c052e5bf5be5bd5bc5bb5ba5b95b800d00c,0x3d03c1255de1231225dd5dc0b453e4be5db5da1225d95d811a1195d75435d65415d55d45d353e5d25d15d05cf00d00c,0xb00a5f34f14da4d95f24d95f15f05ef5ee5ed5ec5eb5ea54b5e95e85e75495565e65e55e45e35e25e15e05df00d00c,0x3d03c4f24f155f56b4f04d91541225fa5661510ee5f95635625885f856c55f56b5f756a5f65685f55665f456500d00c,0xb00a4575805074f160a4f116d60916b6086076066056044ff4fe60358060257e6016005ff57a5fe5fd5fc5fb00d00c,0x3d03c01f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317200d00c,0xb00a005004007006005004007006005004007006005004007006005004007006005004007006005004007006001000,0xb00a61f61e61d61c61b61a61961861761661561461361261102a61002a60f02a60e02a60d02a60c02a60b02a00d00c,0xb00a63463363263163062f62e62d62c62b62a62962862762619362519162402a62318e62219362119162002a001000,0xb00a64764664564464364220464164063f63e63d63c63b1a919363a19363902a63802a63719363619363502a00d00c,0xb00a65c65b65a65965865765665565465365265165064f64e40a64d40864c40a64b40864a02a64918e64802a001000,0xb00a66f66e45566d66c66b66a66966866766666566466342040a66240a66140a66040a65f02a65e02a65d02a00d00c,0xb00a67668368268167368067f67e67167d67c67b67a67967867767667567440a67340867219367119167002a001000,0xb00a67868b45545468668a20420368568967c68868468868767767867744840a68640a1f919368519368402a00d00c,0xb00a6a56966a46a36a26a16a069f69e69d69c69b69a69961169869769669569469369269169068f68e68d68c001000,0xb00a6bc61e23f6bb6ba6b94896b86b76b66b56b46b36b26b16986b061e6af6ae6ad6ac6ab6aa6a96a86a76a600d00c,0xb00a25d25c6d16d06cf6ce6cd2746cc25c6cb6ca6c96c86266c76256336c66c56c46c36c26c16c06bf6be6bd001000,0xb00a2752742736e16e06df2046416de2744bc6dd6dc6db26a2696da6466d96446d86d76d66416d56d46d36d200d00c,0xb00a4dc4db6f64f16f54db6f46f36f26f16f06ef6ee6ed64e6ec64d65b6eb6ea6e96e86e76e66e56e46e36e2001000,0xb00a4f24f145566d7064f12a67057047032a27027017004e94e86ff66e6fe66d6fd6fc6fb6696fa6f96f86f700d00c,0xb00a6766835074f15064db2bb2742ba25c70d67b70c67967868b67668370b68170a68070967e70867d70767b001000,0xb00a2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e00d00c,0xb00a00700600700600700600700600700600700600700600700600700600700600700600700600700600700600d00c,0x3d03c61f71e54271d71c71b31f71a7197187177167157142c602c71302a71202c71102a71002c70f02a70e02c00d00c,0xb00a64772f52f72e72d72c33272b72a7297287277267252db19372419372302a72202a72119372019371f02a00d00c,0x3d03c64772f54271d2f87332f12f67317357307347327332f12ec72419371202c73202a2f12ec73119373002c00d00c,0xb00a66f74757f74674574430b74374274174073f73e73d73c40a73b40a73a40a73940a73802a73702a73602a00d00c,0x3d03c66f74756258874a74d31f71a56774b74874c74974b56256173b40a56256174a40a71002c74902a74802c00d00c,0xb00a67868b57f74675075333272b74f75267c75174e75167867767867773a40a75040a72119374f19374e02a00d00c,0x3d03c67868b5625887547572f12f633933d33833c33a33b75675567867756256175440a2f12ec33919333802c00d00c,0xb00a61f71e52f72e76576430b74376376276176075f75e30334a71371e72372e75d75c73874375b75a75975800d00c,0x3d03c6bc71e36a76e7737725b376e77177076f76e76d76c2c63626b071e71271d76b76a71071a76976876776600d00c,0xb00a38177e5cd72e7817806cd77e77f77e77d77c77b77a2db37772472f5c072e77977872172b77777677577400d00c,0x3d03c27577e12376e3887332f12f66de77e5da76e3847332f12f66da72f5d671d3847332f12f638673538573400d00c,0xb00a5f378f6f678f79078f39b74378e78d78c78b78a78973c78873b74773a74678778638d74378578478378200d00c,0x3d03c4f278f56258870678f15476e5fa74b3ab76e5f574b5625886ff7475625885f874d3a471a5f574b5f674c00d00c,0xb00a67868b50778f60a78f2bb77e3bd77e70d75170775167868b67868b60274670b7533b472b70975270775100d00c,0x3d03c2bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317200d00c,0xb00a005004003002009008007006005004003002009008007006005004003002009008007006005004003002001000,0xb00a7ac7ab7aa7a97a87a77a67a57a47a37a27a17a079f79e79d79c79b79a79979879779679579479379279100d00c,0xb00a7c87c77c67c57c47c37c27c17c07bf7be7bd7bc7bb7ba7b97b87b77b67b57b47b37b27b17b07af7ae7ad001000,0xb00a7e17e07df7de7dd7dc7db7cd7da7d97d87d77d67d53f24b77d47d37d27d17d07cf7ce7cd7cc7cb7ca7c900d00c,0xb00a7fd7fc7fb7fa7f97f87f77f67f57f47f37f27f17f07ef7ee7ed7ec7eb7ea7e97e87e77e67e57e47e37e2001000,0xb00a81681581480681381281181080f80e80d80c80b80a1d329d8098088078068058048038028018007ff7fe00d00c,0xb00a82f82182e82d82c82b82a82982882782682582482309816482282182081f81e81d81c81b81a819818817001000,0xb00a0a60b91df20783d83c3fa45183b83a8398388378363f24b70ac0b91fb20783583444645183383283183000d00c,0xb00a85885785685585485385285185084f84e84d01d84c84b84a84984884784684584484384284184083f83e001000,0xb00a86c86b85648c85686a85223a85286984e86884e86786686586486386286186085f85e85d85c85b85a85900d00c,0xb00a8584aa86c87f85887e85210685087d85287c85087b87a87987887787687587487387287187086f86e86d001000,0xb00a86c12486c27286c88c8527cd85211e85226d85288b4b84b788a8898888878868858847cd88388288188000d00c,0xb00a85829085613e85489f86c89e85889d85689c85489b89a89989889789689589489389289189088f88e88d001000,0xb00a86c15785680685615586c2a586c8ac8564ec8568ab29e29d8aa8a98a88068a78a68a58a48a38a28a18a000d00c,0xb00a85882186c1708582bc86c16c85850486c8b98588b81651648b78218b68b58b48b38b28b18b08af8ae8ad001000,0xb00a01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e00d00c,0xb00a00700600300200300200700600700600300200300200700600700600300200300200700600700600300200d00c,0x3d03c8d58d48d38d28d18d08cf8ce8cd8cc8cb8ca8c98c88c78c68c58c48c38c28c18c08bf8be8bd8bc8bb8ba00d00c,0xb00a8f18f08ef8ee8ed8ec8eb8ea8e98e88e78e68e58e48e38e28e18e08df8de8dd8dc8db8da8d98d88d78d600d00c,0x3d03c9069059049039029010610609008ff8fe8ce8fd8fc0591198fb8fa8f98f88f78f60550608f58f48f38f200d00c,0xb00a92292192091f91e91d91c91b91a91991891791691591491391291191090f90e90d90c90b90a90990890700d00c,0x3d03c93693508f08e93493393290393193092f8d292e92d08314d92c92b08108e92a92992892792692592492300d00c,0xb00a94d0a58ef94c94b94a91c9499489479469459449439421649410a594093f93e93d93c93b93a93993893700d00c,0x3d03c94d0b90b80b795c95b0b40b395a9599589579569550591199540b90ab0b79539520a90b395195094f94e00d00c,0xb00a86c96f85691f85696e8528ea85296d84e96c84e96b96a96996896796696596496396296196095f95e95d00d00c,0x3d03c86c97a9810ee8569769800ea85297297f0e684e97e97d97c97b97a97997897797697597497397297197000d00c,0xb00a86c10c86c8ee86c9918521068521048528e685299098f98e98d98c98b98a98998898798698598498398200d00c,0x3d03c86c12499b12286c99598006085211e9800ea85299311a11999a99999899799699511206099499399297400d00c,0xb00a86c14085613e85613c86c91b86c9ab8569178569aa9a99a89a79a69a59a49a39a29a19a099f99e99d99c00d00c,0x3d03c86c15798108e85615599b12286c9ad9810ee8569b014e14d9b39b214a08e9b19b09af9979ae9ad9ac97800d00c,0xb00a86c0a586c17086c16e86c16c86c16a86c94586c9c09bf1649be0a59bd9bc9bb9ba9b99b89b79b69b59b400d00c,0x3d03c01f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317200d00c,0xb00a005004007006005004007006005004007006005004007006005004007006005004007006005004007006001000,0xb00a9dc9db9da9d99d89d79d69d59d49d39d29d19d09cf9ce9cd9cc9cb9ca9c99c89c79c69c59c49c39c29c100d00c,0xb00a9f89f79f69f59f49f39f29f19f09ef9ee9ed9ec9eb9ea9e99e89e79e69e59e49e39e29e19e09df9de9dd001000,0xb00aa0da0ca0ba0aa09a081b11b0a079f1a06a05a04a031a9269a02a01a009ff9fe9fd1a51b09fc9fb9fa9f900d00c,0xb00aa29a28a27a26a25a24a23a22a21a20a1fa1ea1da1ca1ba1aa19a18a17a16a15a14a13a12a11a10a0fa0e001000,0xb00a9dca40a3f1dea3ea3da23a3ca3ba3aa39a38a37a36a3529da34a33a321dea31a30a2fa2ea2da2ca2ba2a00d00c,0xb00a1f61f5a54a53a52a51a50a0ca4f9f7a4ea4da4ca4b1e82b41e71f5a4aa49a48a47a46a45a44a43a42a41001000,0xb00a209208a3f207a63a62204203a61a60a5fa5ea5da5c1a92691fc208a5b207a5aa591f9203a58a57a56a5500d00c,0xb00a858a2886ca76858a758529d5850a74852a73850a72a71a70a6fa6ea6da6ca6ba6aa69a68a67a66a65a64001000,0xb00a86c9db86c23e86ca8685223a8529d3852236852a85a84a83a82a81a80a7fa7ea7da7ca7ba7aa79a78a7700d00c,0xb00aa9825c86ca8f858a8da97256a96254852a87850a95a94a93a92a91a90a8fa8ea8da8ca8ba8aa89a88a87001000,0xb00aaa227486c27286ca9ca971b0a9725685226d852a9926a269aa1aa0a9fa9ea9da9c2621b0a9ba8ba9aa9900d00c,0xb00a85829086c28e85828c86ca22858a2086cab2858ab1ab0aafaaeaadaacaabaaaaa9aa8aa7aa6aa5aa4aa3001000,0xb00a86c15786c1de86c2a786c2a586ca3a86c2a186cabfabe29dabdabcabb1deabaab9ab8ab7ab6ab5ab4ab300d00c,0xb00aa981f586c1708582bcaa2274a9825c86cac0858ac42b52b42b31f5ac7ac6ac5ac4ac3aa0ac2a91ac1ac0001000,0xb00a2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e00d00c,0xb00a00700600700600700600700600700600700600700600700600700600700600700600700600700600700600d00c,0x3d03caddadcadb903adaad92ce2cdad8ad7ad68cead5ad4ad3362ad2ad1ad0acfaceacdacc2cdacbacaac9ac800d00c,0xb00aaf3a0caf2af1af0aef2e32e2aee9f1aedaecaebaeaae9377ae8ae7ae6ae5ae4ae3ae22e2ae1ae0adfade00d00c,0x3d03caf3a0cadb903afa2f72ed2f6aee9f1ad68ceaf92f22f12f6af82fbaf72f9af62f72ed2f6af52f5af42f400d00c,0xb00aaddadcaf2af1b0eb0d30b30ab0cb0bb0ab09b08b07b0634ab05b04b03b02b01b00aff30aafeafdafcafb00d00c,0x3d03caddb21b20322b1fb1e31f31eb1db1cb1b903b1ab19b1814db17323b16322b15b14b1331eb12b11b10b0f00d00c,0xb00ab34337af2b33b32b31332331b30a0cb2fb2eb2db2cb2b2b4b2a337b29335b28b27b26331b25b24b23b2200d00c,0x3d03cb34208b200b7afa33b2f12f6b3ba60b3a957b3733b2f12f6b39208b380b7b3733b2f12f6b3633db3533c00d00c,0xb00a86cadc86caf186cb48852342852ad7852aec852b47b0634ab46b45b44b43b42b41b40342b3fb3eb3db3c00d00c,0x3d03c86cadc99b12286cb4c9800ea852ad79800ea852b4aad3362b50b4fb4e997b4db4cacc2cdb4bb4ab4997400d00c,0xb00aaa227486caf186cb54a97256a97256852aec852b51ae9377b58aa0b57b56b55b54ae22e2b53a8bb52b5100d00c,0x3d03caa227499b12286c2f7b592f6a972569800ea8522f22f12f63862fb3852f93842f72ed2f63832f53822f400d00c,0xb00a86c39f86c39e86c39c86c30a86cb0b86cb0986cb66b6534ab64b63b62b61b60b5fb5e30ab5db5cb5bb5a00d00c,0x3d03c86c3af99b32286c3ae99b12286cb1c99b12286cb68b6e14db6db6cb6b322b69b68b6a31eb69b68b6799700d00c,0xb00aaa233786c3bf86c3beaa2274aa227486cb2e86cb6fb762b4b75337b74b73b70b6fb72331b71aa0b70b6f00d00c,0x3d03c2bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317200d00c,0xb00a005004003002009008007006005004003002009008007006005004003002009008007006005004003002001000,0xb00ab92b91b90b8fb8eb8db8cb8bb8ab89b88b87b86b85b84b83b82b81b80b7fb7eb7db7cb7bb7ab79b78b7700d00c,0xb00abaebadbacbabbaaba9ba8ba7ba6ba5ba4ba3ba2ba1ba0b9fb9eb9db9cb9bb9ab99b98b97b96b95b94b93001000,0xb00ab92bc5bacbc4bc3bc2bc13f9bc0bbfbbebbdbbcbbbbba4b7bb9bb8bb7bb6bb5bb4bb33f9bb2bb1bb0baf00d00c,0xb00abe1be0bdfbdebddbdcbdbbdabd9bd8bd7bd6bd5bd4bd3bd2bd1bd0bcfbcebcdbccbcbbcabc9bc8bc7bc6001000,0xb00abf6bf542c42bbf4bdebf3bf2bf1bf0befbeebedbec4204e8bebbea41e42bbe9be8be7be6be5be4be3be200d00c,0xb00a443442c0abf5c09be0c08c07c06c05c04c03c02c014354fe434442c00bffbfebfdbfcbfbbfabf9bf8bf7001000,0xb00a457456455454c1ac19bc1451c18c17c16c15c14c1344ac12449456448454c11c10c0f451c0ec0dc0cc0b00d00c,0xb00a858bad856b8f854c2d86cc2c858c2b856c2a854c29c28c27c26c25c24c23c22c21c20c1fc1ec1dc1cc1b001000,0xb00a86cb9185648c856b8d86c48886cc3d856484856c3cc3bc3ac39c38c37c36c35c34c33c32c31c30c2fc2e00d00c,0xb00a8584aa86cbab858ba986c4a48584a286cc4d858c4cc4bc4ac49c48c47c46c45c44c43c42c41c40c3fc3e001000,0xb00a86c12486c27286cbc286c3f986c4bd86c4bb86cc5ac594b7c58c57c56c55c54c53c523f9c51c50c4fc4e00d00c,0xb00ac6b4dbc6a4d98544d786cc5f858c5d856c5b854c69c68c67c66c65c64c63c62c61c60c5fc5ec5dc5cc5b001000,0xb00ac754f1c6a42bc6a4d986c2a586cc6e8564ec856c6c4e94e8c74c734e542bc72c63c71c70c6fc6ec6dc6c00d00c,0xb00ac6b442c754f1c6b4db86c16c85850486cc76858c784ff4fe4fd442c7dc73c7cc65c7bc7ac79c78c77c76001000,0xb00a01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e01f01e00d00c,0xb00a00700600300200300200700600700600300200300200700600700600300200300200700600700600300200d00c,0x3d03cc93c9251a519c91c90c8f903c8ec8dc8c8d2c8bc8ac895adc88c87c86519c85c84c83c82c81c80c7fc7e00d00c,0xb00ac93c9252f52eca9ca8ca7ca6ca5ca4ca3ca2ca1ca0c9f595c9ec9dc9c52ec9bc9ac99c98c97c96c95c9400d00c,0x3d03cc93cbc542541cbbcbacb953ecb8cb7cb6903cb5cb4cb3119cb2543cb1541cb0cafcae53ecadcaccabcaa00d00c,0xb00acd0bf5557556ccfbdeca7ca6cceccdcccccbccacc9cc85e9cc7cc6cc5556cc4cc3cc2cc1cc0cbfcbecbd00d00c,0x3d03ccd0bf555f56bccfbdec8f903cd7566c8c8d2cd6563562588cd556c55f56bcd456acd3568cd2566cd156500d00c,0xb00acea58057f57ece9bf5ca7ce8ce7ce6ce5ce4ce3ce2ce14fece0580cdf57ecdecddcdc57acdbcdacd9cd800d00c,0x3d03ccea456562588cf2c19cb90b3cd7585cf1957cec585584cf0cef456562588cee587ced0b3cec585ceb58600d00c,0xb00a86cc92856591856c9086cca686ccff856ccb856cfec9f595cfdcfccfb591cfacf9cf8cf7cf6cf5cf4cf300d00c,0x3d03c86cc929810ee856c9099b12286cd019810ee856d04c895add07d06c86519d05d04d03997d02d01d0097800d00c,0xb00a86c5ce86c52e86cca886c5ca86c5c886cca286cd14d13595d12d11d1052ed0fd0ed0dd0cd0bd0ad09d0800d00c,0x3d03c86c5de99b12286ccba99b53e86c5db99b12286cd16d1c119d1bd1ad19541d17d16d1853ed17d16d1599700d00c,0xb00ac754f1c6a4d9c6a4d986cca686cd1f856ccb856d1dcc85e9d24c73cc5556d23c63d22d21d20d1fd1ed1d00d00c,0x3d03cc754f1d2556bc6a4d999b12286c5669810ee8565635625885f856c55f56b5f756a5f65685f55665f456500d00c,0xb00ac75580c754f1c754f186c60986c60886cce486cd26d2d4fed2c580d2b57ed2ac73d29d28d27d26d27d2600d00c,0x3d03c01f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317201f01e17317200d00c,0xb00a005004007006005004007006005004007006005004007006005004007006005004007006005004007006001000,0xb00a61f61ed45d44d43d42d41d40d3fd3ed3dd3cd3bd3ad39698d3861ed37d36d35d34d33d32d31d30d2fd2e00d00c,0xb00a634633d45d44d59d58d57a0cd569f7d55d54d53d52d516c7d50633d4fd4ed4dd4cd4bd4ad49d48d47d46001000,0xb00a647646d45d6cd6bd6ad69641d68a0cd67d66d65d64d63269d62646d61644d60d5fd5e641d5dd5cd5bd5a00d00c,0xb00a65c65bd80bf5d7fbe0d41d40d7ed7dd7cd7bd7ad79d786ecd7765bd76d75d74d73d72d71d70d6fd6ed6d001000,0xb00a66f66ed9366dd92bf5d41d91d90d8fd8ed8dd8cd8bd8a4e8d8966ed8866dd87d86d85669d84d83d82d8100d00c,0xb00a676683d80bf5d7fbe0d57a0cd569f7d9a67bd9967967868b676683d98681d97680d9667ed9567dd9467b001000,0xb00a67868bd93454da2c19d69203da1a60d9a688d9b688687da067868bd9f454d9e68ad9d203d9c689d9b68800d00c,0xb00a85869686cd44858d5886cd40858d7d86cdaf858daed39698dad696dacdabdaada9da8da7da6da5da4da3001000,0xb00a86c61e86c6bb86cd4286c6b886cd3e86c6b486cdbcdbb698dba61edb9db8db7db6db5db4db3db2db1db000d00c,0xb00aa9825c86cd44858d58aa2274a9825c86cdbd858dc1d516c7d50633dc4dc3dc2dc1dc0aa0dbfa91dbedbd001000,0xb00aaa227486c6e186cd6aaa2641aa227486c6dd86cdc5dcc269dcb646dcadc9dc6dc5dc8641dc7aa0dc6dc500d00c,0xb00ac6b4dbc754f1c6b4db86cd40858d7d86cdcd858dcfd786ecd7765bdd4c73dd3c65dd2dd1dd0dcfdcedcd001000,0xb00ac754f1c7566dc754f186c70586cd8f86c70286cdd5ddc4e8ddb66edda66ddd9c73dd8dd7dd6dd5dd6dd500d00c,0xb00addd683c754f1c6b4dbaa2274a9825c86c67b85867967868b67668370b68170a68070967e70867d70767b001000,0xb00a2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e01f01e2bf2be2bf2be01f01e00d00c,0xb00a00700600700600700600700600700600700600700600700600700600700600700600700600700600700600d00c,0x3d03cde1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfdde00d00c,0xb00ade3de2de1de0de1de0de3de2de3de2de1de0de1de0de3de2de3de2de1de0de1de0de3de2de3de2de1de000d00c,0x3d03cde3de2ddfddede1de0de5de4de3de2ddfddede1de0de5de4de3de2ddfddede1de0de5de4de3de2ddfdde00d00c,0xb00ade7de6de7de6de7de6de1de0de1de0de1de0de1de0de7de6de7de6de7de6de7de6de1de0de1de0de1de000d00c,0x3d03cde7de6de9de8de7de6ddfddede1de0ddfddede1de0de9de8de7de6de9de8de7de6ddfddede1de0ddfdde00d00c,0xb00adebdeade7de6de7de6de3de2de3de2de1de0de1de0debdeadebdeade7de6de7de6de3de2de3de2de1de000d00c,0x3d03cdebdeade9de8de7de6de5de4de3de2ddfddede1de0dec755debdeade9de8de7de6de5de4de3de2ddfdde00d00c,0xb00ade1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de0de1de000d00c,0x3d03cde1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfddede1de0ddfdde00d00c,0xb00ade3de2de1de0de1de0de3de2de3de2de1de0de1de0de3de2de3de2de1de0de1de0de3de2de3de2de1de000d00c,0x3d03cde3de2ddfddede1de0de5de4de3de2ddfddede1de0de5de4de3de2ddfddede1de0de5de4de3de2ddfdde00d00c,0xb00ade7de6de7de6de7de6de1de0de1de0de1de0de1de0de7de6de7de6de7de6de7de6de1de0de1de0de1de000d00c,0x3d03cde7de6de9de8de7de6ddfddede1de0ddfddede1de0de9de8de7de6de9de8de7de6ddfddede1de0ddfdde00d00c,0xb00adebdeade7de6de7de6de3de2de3de2de1de0de1de0debdeadebdeade7de6de7de6de3de2de3de2de1de000d00c,0x3d03c2bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317201f01e3c13c02bf2be17317200d00c]


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def witness (a b c d : Fin 16) : Rule :=
  let slot := a.val + 16 * b.val
  let indices := ruleIndexPages[c.val + 16 * d.val]?.getD 0
  let ident := (indices >>> (12 * (slot / 8))) % 4096
  let group := ruleWordChunks[ident / 64]?.getD #[]
  let word := group[ident % 64]?.getD 0
  let width := word % 16
  decodeRule ((word >>> (4 + width * (slot % 8))) % (2 ^ width))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private abbrev RowCheck (a b c d : Fin 16) : Prop :=
  Matches (readRows a b c d) (witness a b c d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_0 : ∀ a b : Fin 16, RowCheck a b 0 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_1 : ∀ a b : Fin 16, RowCheck a b 1 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_2 : ∀ a b : Fin 16, RowCheck a b 2 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_3 : ∀ a b : Fin 16, RowCheck a b 3 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_4 : ∀ a b : Fin 16, RowCheck a b 4 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_5 : ∀ a b : Fin 16, RowCheck a b 5 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_6 : ∀ a b : Fin 16, RowCheck a b 6 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_7 : ∀ a b : Fin 16, RowCheck a b 7 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_8 : ∀ a b : Fin 16, RowCheck a b 8 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_9 : ∀ a b : Fin 16, RowCheck a b 9 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_10 : ∀ a b : Fin 16, RowCheck a b 10 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_11 : ∀ a b : Fin 16, RowCheck a b 11 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_12 : ∀ a b : Fin 16, RowCheck a b 12 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_13 : ∀ a b : Fin 16, RowCheck a b 13 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_14 : ∀ a b : Fin 16, RowCheck a b 14 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block0_15 : ∀ a b : Fin 16, RowCheck a b 15 0 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab0 (a b c : Fin 16) : RowCheck a b c 0 := by
  fin_cases c
  · exact block0_0 a b
  · exact block0_1 a b
  · exact block0_2 a b
  · exact block0_3 a b
  · exact block0_4 a b
  · exact block0_5 a b
  · exact block0_6 a b
  · exact block0_7 a b
  · exact block0_8 a b
  · exact block0_9 a b
  · exact block0_10 a b
  · exact block0_11 a b
  · exact block0_12 a b
  · exact block0_13 a b
  · exact block0_14 a b
  · exact block0_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_0 : ∀ a b : Fin 16, RowCheck a b 0 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_1 : ∀ a b : Fin 16, RowCheck a b 1 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_2 : ∀ a b : Fin 16, RowCheck a b 2 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_3 : ∀ a b : Fin 16, RowCheck a b 3 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_4 : ∀ a b : Fin 16, RowCheck a b 4 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_5 : ∀ a b : Fin 16, RowCheck a b 5 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_6 : ∀ a b : Fin 16, RowCheck a b 6 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_7 : ∀ a b : Fin 16, RowCheck a b 7 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_8 : ∀ a b : Fin 16, RowCheck a b 8 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_9 : ∀ a b : Fin 16, RowCheck a b 9 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_10 : ∀ a b : Fin 16, RowCheck a b 10 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_11 : ∀ a b : Fin 16, RowCheck a b 11 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_12 : ∀ a b : Fin 16, RowCheck a b 12 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_13 : ∀ a b : Fin 16, RowCheck a b 13 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_14 : ∀ a b : Fin 16, RowCheck a b 14 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block1_15 : ∀ a b : Fin 16, RowCheck a b 15 1 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab1 (a b c : Fin 16) : RowCheck a b c 1 := by
  fin_cases c
  · exact block1_0 a b
  · exact block1_1 a b
  · exact block1_2 a b
  · exact block1_3 a b
  · exact block1_4 a b
  · exact block1_5 a b
  · exact block1_6 a b
  · exact block1_7 a b
  · exact block1_8 a b
  · exact block1_9 a b
  · exact block1_10 a b
  · exact block1_11 a b
  · exact block1_12 a b
  · exact block1_13 a b
  · exact block1_14 a b
  · exact block1_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_0 : ∀ a b : Fin 16, RowCheck a b 0 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_1 : ∀ a b : Fin 16, RowCheck a b 1 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_2 : ∀ a b : Fin 16, RowCheck a b 2 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_3 : ∀ a b : Fin 16, RowCheck a b 3 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_4 : ∀ a b : Fin 16, RowCheck a b 4 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_5 : ∀ a b : Fin 16, RowCheck a b 5 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_6 : ∀ a b : Fin 16, RowCheck a b 6 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_7 : ∀ a b : Fin 16, RowCheck a b 7 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_8 : ∀ a b : Fin 16, RowCheck a b 8 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_9 : ∀ a b : Fin 16, RowCheck a b 9 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_10 : ∀ a b : Fin 16, RowCheck a b 10 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_11 : ∀ a b : Fin 16, RowCheck a b 11 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_12 : ∀ a b : Fin 16, RowCheck a b 12 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_13 : ∀ a b : Fin 16, RowCheck a b 13 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_14 : ∀ a b : Fin 16, RowCheck a b 14 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block2_15 : ∀ a b : Fin 16, RowCheck a b 15 2 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab2 (a b c : Fin 16) : RowCheck a b c 2 := by
  fin_cases c
  · exact block2_0 a b
  · exact block2_1 a b
  · exact block2_2 a b
  · exact block2_3 a b
  · exact block2_4 a b
  · exact block2_5 a b
  · exact block2_6 a b
  · exact block2_7 a b
  · exact block2_8 a b
  · exact block2_9 a b
  · exact block2_10 a b
  · exact block2_11 a b
  · exact block2_12 a b
  · exact block2_13 a b
  · exact block2_14 a b
  · exact block2_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_0 : ∀ a b : Fin 16, RowCheck a b 0 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_1 : ∀ a b : Fin 16, RowCheck a b 1 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_2 : ∀ a b : Fin 16, RowCheck a b 2 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_3 : ∀ a b : Fin 16, RowCheck a b 3 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_4 : ∀ a b : Fin 16, RowCheck a b 4 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_5 : ∀ a b : Fin 16, RowCheck a b 5 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_6 : ∀ a b : Fin 16, RowCheck a b 6 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_7 : ∀ a b : Fin 16, RowCheck a b 7 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_8 : ∀ a b : Fin 16, RowCheck a b 8 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_9 : ∀ a b : Fin 16, RowCheck a b 9 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_10 : ∀ a b : Fin 16, RowCheck a b 10 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_11 : ∀ a b : Fin 16, RowCheck a b 11 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_12 : ∀ a b : Fin 16, RowCheck a b 12 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_13 : ∀ a b : Fin 16, RowCheck a b 13 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_14 : ∀ a b : Fin 16, RowCheck a b 14 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block3_15 : ∀ a b : Fin 16, RowCheck a b 15 3 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab3 (a b c : Fin 16) : RowCheck a b c 3 := by
  fin_cases c
  · exact block3_0 a b
  · exact block3_1 a b
  · exact block3_2 a b
  · exact block3_3 a b
  · exact block3_4 a b
  · exact block3_5 a b
  · exact block3_6 a b
  · exact block3_7 a b
  · exact block3_8 a b
  · exact block3_9 a b
  · exact block3_10 a b
  · exact block3_11 a b
  · exact block3_12 a b
  · exact block3_13 a b
  · exact block3_14 a b
  · exact block3_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_0 : ∀ a b : Fin 16, RowCheck a b 0 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_1 : ∀ a b : Fin 16, RowCheck a b 1 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_2 : ∀ a b : Fin 16, RowCheck a b 2 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_3 : ∀ a b : Fin 16, RowCheck a b 3 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_4 : ∀ a b : Fin 16, RowCheck a b 4 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_5 : ∀ a b : Fin 16, RowCheck a b 5 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_6 : ∀ a b : Fin 16, RowCheck a b 6 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_7 : ∀ a b : Fin 16, RowCheck a b 7 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_8 : ∀ a b : Fin 16, RowCheck a b 8 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_9 : ∀ a b : Fin 16, RowCheck a b 9 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_10 : ∀ a b : Fin 16, RowCheck a b 10 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_11 : ∀ a b : Fin 16, RowCheck a b 11 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_12 : ∀ a b : Fin 16, RowCheck a b 12 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_13 : ∀ a b : Fin 16, RowCheck a b 13 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_14 : ∀ a b : Fin 16, RowCheck a b 14 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block4_15 : ∀ a b : Fin 16, RowCheck a b 15 4 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab4 (a b c : Fin 16) : RowCheck a b c 4 := by
  fin_cases c
  · exact block4_0 a b
  · exact block4_1 a b
  · exact block4_2 a b
  · exact block4_3 a b
  · exact block4_4 a b
  · exact block4_5 a b
  · exact block4_6 a b
  · exact block4_7 a b
  · exact block4_8 a b
  · exact block4_9 a b
  · exact block4_10 a b
  · exact block4_11 a b
  · exact block4_12 a b
  · exact block4_13 a b
  · exact block4_14 a b
  · exact block4_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_0 : ∀ a b : Fin 16, RowCheck a b 0 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_1 : ∀ a b : Fin 16, RowCheck a b 1 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_2 : ∀ a b : Fin 16, RowCheck a b 2 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_3 : ∀ a b : Fin 16, RowCheck a b 3 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_4 : ∀ a b : Fin 16, RowCheck a b 4 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_5 : ∀ a b : Fin 16, RowCheck a b 5 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_6 : ∀ a b : Fin 16, RowCheck a b 6 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_7 : ∀ a b : Fin 16, RowCheck a b 7 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_8 : ∀ a b : Fin 16, RowCheck a b 8 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_9 : ∀ a b : Fin 16, RowCheck a b 9 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_10 : ∀ a b : Fin 16, RowCheck a b 10 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_11 : ∀ a b : Fin 16, RowCheck a b 11 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_12 : ∀ a b : Fin 16, RowCheck a b 12 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_13 : ∀ a b : Fin 16, RowCheck a b 13 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_14 : ∀ a b : Fin 16, RowCheck a b 14 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block5_15 : ∀ a b : Fin 16, RowCheck a b 15 5 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab5 (a b c : Fin 16) : RowCheck a b c 5 := by
  fin_cases c
  · exact block5_0 a b
  · exact block5_1 a b
  · exact block5_2 a b
  · exact block5_3 a b
  · exact block5_4 a b
  · exact block5_5 a b
  · exact block5_6 a b
  · exact block5_7 a b
  · exact block5_8 a b
  · exact block5_9 a b
  · exact block5_10 a b
  · exact block5_11 a b
  · exact block5_12 a b
  · exact block5_13 a b
  · exact block5_14 a b
  · exact block5_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_0 : ∀ a b : Fin 16, RowCheck a b 0 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_1 : ∀ a b : Fin 16, RowCheck a b 1 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_2 : ∀ a b : Fin 16, RowCheck a b 2 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_3 : ∀ a b : Fin 16, RowCheck a b 3 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_4 : ∀ a b : Fin 16, RowCheck a b 4 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_5 : ∀ a b : Fin 16, RowCheck a b 5 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_6 : ∀ a b : Fin 16, RowCheck a b 6 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_7 : ∀ a b : Fin 16, RowCheck a b 7 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_8 : ∀ a b : Fin 16, RowCheck a b 8 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_9 : ∀ a b : Fin 16, RowCheck a b 9 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_10 : ∀ a b : Fin 16, RowCheck a b 10 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_11 : ∀ a b : Fin 16, RowCheck a b 11 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_12 : ∀ a b : Fin 16, RowCheck a b 12 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_13 : ∀ a b : Fin 16, RowCheck a b 13 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_14 : ∀ a b : Fin 16, RowCheck a b 14 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block6_15 : ∀ a b : Fin 16, RowCheck a b 15 6 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab6 (a b c : Fin 16) : RowCheck a b c 6 := by
  fin_cases c
  · exact block6_0 a b
  · exact block6_1 a b
  · exact block6_2 a b
  · exact block6_3 a b
  · exact block6_4 a b
  · exact block6_5 a b
  · exact block6_6 a b
  · exact block6_7 a b
  · exact block6_8 a b
  · exact block6_9 a b
  · exact block6_10 a b
  · exact block6_11 a b
  · exact block6_12 a b
  · exact block6_13 a b
  · exact block6_14 a b
  · exact block6_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_0 : ∀ a b : Fin 16, RowCheck a b 0 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_1 : ∀ a b : Fin 16, RowCheck a b 1 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_2 : ∀ a b : Fin 16, RowCheck a b 2 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_3 : ∀ a b : Fin 16, RowCheck a b 3 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_4 : ∀ a b : Fin 16, RowCheck a b 4 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_5 : ∀ a b : Fin 16, RowCheck a b 5 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_6 : ∀ a b : Fin 16, RowCheck a b 6 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_7 : ∀ a b : Fin 16, RowCheck a b 7 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_8 : ∀ a b : Fin 16, RowCheck a b 8 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_9 : ∀ a b : Fin 16, RowCheck a b 9 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_10 : ∀ a b : Fin 16, RowCheck a b 10 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_11 : ∀ a b : Fin 16, RowCheck a b 11 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_12 : ∀ a b : Fin 16, RowCheck a b 12 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_13 : ∀ a b : Fin 16, RowCheck a b 13 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_14 : ∀ a b : Fin 16, RowCheck a b 14 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block7_15 : ∀ a b : Fin 16, RowCheck a b 15 7 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab7 (a b c : Fin 16) : RowCheck a b c 7 := by
  fin_cases c
  · exact block7_0 a b
  · exact block7_1 a b
  · exact block7_2 a b
  · exact block7_3 a b
  · exact block7_4 a b
  · exact block7_5 a b
  · exact block7_6 a b
  · exact block7_7 a b
  · exact block7_8 a b
  · exact block7_9 a b
  · exact block7_10 a b
  · exact block7_11 a b
  · exact block7_12 a b
  · exact block7_13 a b
  · exact block7_14 a b
  · exact block7_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_0 : ∀ a b : Fin 16, RowCheck a b 0 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_1 : ∀ a b : Fin 16, RowCheck a b 1 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_2 : ∀ a b : Fin 16, RowCheck a b 2 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_3 : ∀ a b : Fin 16, RowCheck a b 3 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_4 : ∀ a b : Fin 16, RowCheck a b 4 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_5 : ∀ a b : Fin 16, RowCheck a b 5 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_6 : ∀ a b : Fin 16, RowCheck a b 6 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_7 : ∀ a b : Fin 16, RowCheck a b 7 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_8 : ∀ a b : Fin 16, RowCheck a b 8 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_9 : ∀ a b : Fin 16, RowCheck a b 9 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_10 : ∀ a b : Fin 16, RowCheck a b 10 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_11 : ∀ a b : Fin 16, RowCheck a b 11 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_12 : ∀ a b : Fin 16, RowCheck a b 12 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_13 : ∀ a b : Fin 16, RowCheck a b 13 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_14 : ∀ a b : Fin 16, RowCheck a b 14 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block8_15 : ∀ a b : Fin 16, RowCheck a b 15 8 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab8 (a b c : Fin 16) : RowCheck a b c 8 := by
  fin_cases c
  · exact block8_0 a b
  · exact block8_1 a b
  · exact block8_2 a b
  · exact block8_3 a b
  · exact block8_4 a b
  · exact block8_5 a b
  · exact block8_6 a b
  · exact block8_7 a b
  · exact block8_8 a b
  · exact block8_9 a b
  · exact block8_10 a b
  · exact block8_11 a b
  · exact block8_12 a b
  · exact block8_13 a b
  · exact block8_14 a b
  · exact block8_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_0 : ∀ a b : Fin 16, RowCheck a b 0 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_1 : ∀ a b : Fin 16, RowCheck a b 1 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_2 : ∀ a b : Fin 16, RowCheck a b 2 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_3 : ∀ a b : Fin 16, RowCheck a b 3 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_4 : ∀ a b : Fin 16, RowCheck a b 4 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_5 : ∀ a b : Fin 16, RowCheck a b 5 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_6 : ∀ a b : Fin 16, RowCheck a b 6 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_7 : ∀ a b : Fin 16, RowCheck a b 7 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_8 : ∀ a b : Fin 16, RowCheck a b 8 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_9 : ∀ a b : Fin 16, RowCheck a b 9 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_10 : ∀ a b : Fin 16, RowCheck a b 10 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_11 : ∀ a b : Fin 16, RowCheck a b 11 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_12 : ∀ a b : Fin 16, RowCheck a b 12 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_13 : ∀ a b : Fin 16, RowCheck a b 13 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_14 : ∀ a b : Fin 16, RowCheck a b 14 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block9_15 : ∀ a b : Fin 16, RowCheck a b 15 9 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab9 (a b c : Fin 16) : RowCheck a b c 9 := by
  fin_cases c
  · exact block9_0 a b
  · exact block9_1 a b
  · exact block9_2 a b
  · exact block9_3 a b
  · exact block9_4 a b
  · exact block9_5 a b
  · exact block9_6 a b
  · exact block9_7 a b
  · exact block9_8 a b
  · exact block9_9 a b
  · exact block9_10 a b
  · exact block9_11 a b
  · exact block9_12 a b
  · exact block9_13 a b
  · exact block9_14 a b
  · exact block9_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_0 : ∀ a b : Fin 16, RowCheck a b 0 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_1 : ∀ a b : Fin 16, RowCheck a b 1 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_2 : ∀ a b : Fin 16, RowCheck a b 2 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_3 : ∀ a b : Fin 16, RowCheck a b 3 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_4 : ∀ a b : Fin 16, RowCheck a b 4 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_5 : ∀ a b : Fin 16, RowCheck a b 5 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_6 : ∀ a b : Fin 16, RowCheck a b 6 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_7 : ∀ a b : Fin 16, RowCheck a b 7 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_8 : ∀ a b : Fin 16, RowCheck a b 8 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_9 : ∀ a b : Fin 16, RowCheck a b 9 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_10 : ∀ a b : Fin 16, RowCheck a b 10 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_11 : ∀ a b : Fin 16, RowCheck a b 11 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_12 : ∀ a b : Fin 16, RowCheck a b 12 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_13 : ∀ a b : Fin 16, RowCheck a b 13 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_14 : ∀ a b : Fin 16, RowCheck a b 14 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block10_15 : ∀ a b : Fin 16, RowCheck a b 15 10 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab10 (a b c : Fin 16) : RowCheck a b c 10 := by
  fin_cases c
  · exact block10_0 a b
  · exact block10_1 a b
  · exact block10_2 a b
  · exact block10_3 a b
  · exact block10_4 a b
  · exact block10_5 a b
  · exact block10_6 a b
  · exact block10_7 a b
  · exact block10_8 a b
  · exact block10_9 a b
  · exact block10_10 a b
  · exact block10_11 a b
  · exact block10_12 a b
  · exact block10_13 a b
  · exact block10_14 a b
  · exact block10_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_0 : ∀ a b : Fin 16, RowCheck a b 0 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_1 : ∀ a b : Fin 16, RowCheck a b 1 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_2 : ∀ a b : Fin 16, RowCheck a b 2 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_3 : ∀ a b : Fin 16, RowCheck a b 3 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_4 : ∀ a b : Fin 16, RowCheck a b 4 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_5 : ∀ a b : Fin 16, RowCheck a b 5 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_6 : ∀ a b : Fin 16, RowCheck a b 6 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_7 : ∀ a b : Fin 16, RowCheck a b 7 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_8 : ∀ a b : Fin 16, RowCheck a b 8 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_9 : ∀ a b : Fin 16, RowCheck a b 9 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_10 : ∀ a b : Fin 16, RowCheck a b 10 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_11 : ∀ a b : Fin 16, RowCheck a b 11 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_12 : ∀ a b : Fin 16, RowCheck a b 12 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_13 : ∀ a b : Fin 16, RowCheck a b 13 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_14 : ∀ a b : Fin 16, RowCheck a b 14 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block11_15 : ∀ a b : Fin 16, RowCheck a b 15 11 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab11 (a b c : Fin 16) : RowCheck a b c 11 := by
  fin_cases c
  · exact block11_0 a b
  · exact block11_1 a b
  · exact block11_2 a b
  · exact block11_3 a b
  · exact block11_4 a b
  · exact block11_5 a b
  · exact block11_6 a b
  · exact block11_7 a b
  · exact block11_8 a b
  · exact block11_9 a b
  · exact block11_10 a b
  · exact block11_11 a b
  · exact block11_12 a b
  · exact block11_13 a b
  · exact block11_14 a b
  · exact block11_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_0 : ∀ a b : Fin 16, RowCheck a b 0 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_1 : ∀ a b : Fin 16, RowCheck a b 1 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_2 : ∀ a b : Fin 16, RowCheck a b 2 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_3 : ∀ a b : Fin 16, RowCheck a b 3 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_4 : ∀ a b : Fin 16, RowCheck a b 4 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_5 : ∀ a b : Fin 16, RowCheck a b 5 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_6 : ∀ a b : Fin 16, RowCheck a b 6 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_7 : ∀ a b : Fin 16, RowCheck a b 7 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_8 : ∀ a b : Fin 16, RowCheck a b 8 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_9 : ∀ a b : Fin 16, RowCheck a b 9 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_10 : ∀ a b : Fin 16, RowCheck a b 10 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_11 : ∀ a b : Fin 16, RowCheck a b 11 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_12 : ∀ a b : Fin 16, RowCheck a b 12 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_13 : ∀ a b : Fin 16, RowCheck a b 13 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_14 : ∀ a b : Fin 16, RowCheck a b 14 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block12_15 : ∀ a b : Fin 16, RowCheck a b 15 12 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab12 (a b c : Fin 16) : RowCheck a b c 12 := by
  fin_cases c
  · exact block12_0 a b
  · exact block12_1 a b
  · exact block12_2 a b
  · exact block12_3 a b
  · exact block12_4 a b
  · exact block12_5 a b
  · exact block12_6 a b
  · exact block12_7 a b
  · exact block12_8 a b
  · exact block12_9 a b
  · exact block12_10 a b
  · exact block12_11 a b
  · exact block12_12 a b
  · exact block12_13 a b
  · exact block12_14 a b
  · exact block12_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_0 : ∀ a b : Fin 16, RowCheck a b 0 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_1 : ∀ a b : Fin 16, RowCheck a b 1 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_2 : ∀ a b : Fin 16, RowCheck a b 2 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_3 : ∀ a b : Fin 16, RowCheck a b 3 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_4 : ∀ a b : Fin 16, RowCheck a b 4 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_5 : ∀ a b : Fin 16, RowCheck a b 5 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_6 : ∀ a b : Fin 16, RowCheck a b 6 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_7 : ∀ a b : Fin 16, RowCheck a b 7 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_8 : ∀ a b : Fin 16, RowCheck a b 8 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_9 : ∀ a b : Fin 16, RowCheck a b 9 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_10 : ∀ a b : Fin 16, RowCheck a b 10 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_11 : ∀ a b : Fin 16, RowCheck a b 11 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_12 : ∀ a b : Fin 16, RowCheck a b 12 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_13 : ∀ a b : Fin 16, RowCheck a b 13 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_14 : ∀ a b : Fin 16, RowCheck a b 14 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block13_15 : ∀ a b : Fin 16, RowCheck a b 15 13 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab13 (a b c : Fin 16) : RowCheck a b c 13 := by
  fin_cases c
  · exact block13_0 a b
  · exact block13_1 a b
  · exact block13_2 a b
  · exact block13_3 a b
  · exact block13_4 a b
  · exact block13_5 a b
  · exact block13_6 a b
  · exact block13_7 a b
  · exact block13_8 a b
  · exact block13_9 a b
  · exact block13_10 a b
  · exact block13_11 a b
  · exact block13_12 a b
  · exact block13_13 a b
  · exact block13_14 a b
  · exact block13_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_0 : ∀ a b : Fin 16, RowCheck a b 0 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_1 : ∀ a b : Fin 16, RowCheck a b 1 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_2 : ∀ a b : Fin 16, RowCheck a b 2 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_3 : ∀ a b : Fin 16, RowCheck a b 3 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_4 : ∀ a b : Fin 16, RowCheck a b 4 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_5 : ∀ a b : Fin 16, RowCheck a b 5 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_6 : ∀ a b : Fin 16, RowCheck a b 6 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_7 : ∀ a b : Fin 16, RowCheck a b 7 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_8 : ∀ a b : Fin 16, RowCheck a b 8 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_9 : ∀ a b : Fin 16, RowCheck a b 9 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_10 : ∀ a b : Fin 16, RowCheck a b 10 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_11 : ∀ a b : Fin 16, RowCheck a b 11 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_12 : ∀ a b : Fin 16, RowCheck a b 12 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_13 : ∀ a b : Fin 16, RowCheck a b 13 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_14 : ∀ a b : Fin 16, RowCheck a b 14 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block14_15 : ∀ a b : Fin 16, RowCheck a b 15 14 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab14 (a b c : Fin 16) : RowCheck a b c 14 := by
  fin_cases c
  · exact block14_0 a b
  · exact block14_1 a b
  · exact block14_2 a b
  · exact block14_3 a b
  · exact block14_4 a b
  · exact block14_5 a b
  · exact block14_6 a b
  · exact block14_7 a b
  · exact block14_8 a b
  · exact block14_9 a b
  · exact block14_10 a b
  · exact block14_11 a b
  · exact block14_12 a b
  · exact block14_13 a b
  · exact block14_14 a b
  · exact block14_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_0 : ∀ a b : Fin 16, RowCheck a b 0 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_1 : ∀ a b : Fin 16, RowCheck a b 1 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_2 : ∀ a b : Fin 16, RowCheck a b 2 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_3 : ∀ a b : Fin 16, RowCheck a b 3 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_4 : ∀ a b : Fin 16, RowCheck a b 4 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_5 : ∀ a b : Fin 16, RowCheck a b 5 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_6 : ∀ a b : Fin 16, RowCheck a b 6 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_7 : ∀ a b : Fin 16, RowCheck a b 7 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_8 : ∀ a b : Fin 16, RowCheck a b 8 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_9 : ∀ a b : Fin 16, RowCheck a b 9 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_10 : ∀ a b : Fin 16, RowCheck a b 10 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_11 : ∀ a b : Fin 16, RowCheck a b 11 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_12 : ∀ a b : Fin 16, RowCheck a b 12 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_13 : ∀ a b : Fin 16, RowCheck a b 13 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_14 : ∀ a b : Fin 16, RowCheck a b 14 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem block15_15 : ∀ a b : Fin 16, RowCheck a b 15 15 := by decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem slab15 (a b c : Fin 16) : RowCheck a b c 15 := by
  fin_cases c
  · exact block15_0 a b
  · exact block15_1 a b
  · exact block15_2 a b
  · exact block15_3 a b
  · exact block15_4 a b
  · exact block15_5 a b
  · exact block15_6 a b
  · exact block15_7 a b
  · exact block15_8 a b
  · exact block15_9 a b
  · exact block15_10 a b
  · exact block15_11 a b
  · exact block15_12 a b
  · exact block15_13 a b
  · exact block15_14 a b
  · exact block15_15 a b

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem complete (a b c d : Fin 16) : RowCheck a b c d := by
  fin_cases d
  · exact slab0 a b c
  · exact slab1 a b c
  · exact slab2 a b c
  · exact slab3 a b c
  · exact slab4 a b c
  · exact slab5 a b c
  · exact slab6 a b c
  · exact slab7 a b c
  · exact slab8 a b c
  · exact slab9 a b c
  · exact slab10 a b c
  · exact slab11 a b c
  · exact slab12 a b c
  · exact slab13 a b c
  · exact slab14 a b c
  · exact slab15 a b c

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem covers {M : Block} (h : TailLaws M) : InCatalogue M := by
  have ok := complete (rowCode (M 0)) (rowCode (M 1)) (rowCode (M 2)) (rowCode (M 3))
  unfold RowCheck at ok
  rw [readRows_exact] at ok
  exact matched h _ ok

/- The canonical tree can be chosen with one of the 22 residual masks. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalizeInCatalogue {R : Fin 35 → Fin 35 → Bool} (h : ValidInc 35 R) :
    ∃ σ τ : Equiv.Perm (Fin 35), ∃ k : Fin 22,
      let S := fun x z => R (σ x) (τ z)
      ValidInc 35 S ∧ HasTree 35 S ∧ tailBlock S = maskBlock (rep k) := by
  obtain ⟨σ, τ, hs, ht, _, _⟩ := normalize35 h
  obtain ⟨p, q, k, imageEq⟩ := covers (tailLaws hs ht)
  refine ⟨(liftTail4 p).trans σ, (liftTail4 q).trans τ, k,
    hs.perm (liftTail4 p) (liftTail4 q), hasTree_liftTail4 ht p q, ?_⟩
  funext i j
  exact (tailBlock_relabel (fun x z => R (σ x) (τ z)) p q i j).trans (imageEq i j)

end Erdos64Cage35.TailCatalogue

/-!
The order-35 cage classification encodes its three models as perfect matchings.
A certificate gives a model, a side choice, and two index permutations. Explicit
inverse arrays certify the permutations. Three input incidences per model row
suffice for the registered existential goal.
-/
namespace CageWitness

def edge {n : Nat} (R : Fin n → Fin n → Bool) (flip : Bool)
    (p l : Fin n → Fin n) (x y : Fin n) : Bool :=
  if flip then R (p y) (l x) else R (p x) (l y)

def Checks {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool)
    (p invP l invL : Fin n → Fin n) : Prop :=
  (∀ i, invP (p i) = i ∧ p (invP i) = i ∧ invL (l i) = i ∧ l (invL i) = i) ∧
  (∀ x, edge R flip p l x x = true ∧
    edge R flip p l x ((b t).get x) = true ∧ edge R flip p l x ((c t).get x) = true)

instance {n k : Nat} (b c : Fin k → Vector (Fin n) n) (R : Fin n → Fin n → Bool)
    (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n) :
    Decidable (Checks b c R t flip p invP l invL) := by unfold Checks; infer_instance

theorem sound {n k : Nat} (b c : Fin k → Vector (Fin n) n)
    (R : Fin n → Fin n → Bool) (t : Fin k) (flip : Bool) (p invP l invL : Fin n → Fin n)
    (ok : Checks b c R t flip p invP l invL) :
    ∃ t : Fin k, ∃ flip : Bool, ∃ p l : Equiv.Perm (Fin n), ∀ x y,
      y = x ∨ y = (b t).get x ∨ y = (c t).get x →
        (if flip then R (p y) (l x) else R (p x) (l y)) = true := by
  obtain ⟨inv, edges⟩ := ok
  let P : Equiv.Perm (Fin n) := ⟨p, invP, fun i => (inv i).1, fun i => (inv i).2.1⟩
  let L : Equiv.Perm (Fin n) := ⟨l, invL, fun i => (inv i).2.2.1, fun i => (inv i).2.2.2⟩
  refine ⟨t, flip, P, L, ?_⟩
  intro x y h
  rcases h with h | h | h <;> subst y
  · exact (edges x).1
  · exact (edges x).2.1
  · exact (edges x).2.2

end CageWitness

-- Registered reduction blob c8d6e2b17edd334aca4e02370ba035aa93f27e95
namespace CageWitness.Examples
open Finset
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def b : Fin 3 → Vector (Fin 35) 35 := ![#v[3,0,13,17,22,23,5,15,1,10,29,33,2,28,32,16,14,8,31,4,30,26,24,34,12,20,25,11,27,6,7,9,18,19,21],
  #v[6,10,1,0,22,26,27,23,7,20,16,12,32,28,2,3,25,24,17,4,14,29,34,13,5,21,19,15,8,30,18,9,33,31,11],
  #v[6,8,1,17,0,23,29,15,34,10,16,2,24,22,13,11,3,28,26,4,25,30,21,33,9,5,32,31,27,7,18,19,12,20,14]]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
def c : Fin 3 → Vector (Fin 35) 35 := ![#v[5,10,0,16,3,25,27,1,26,24,19,2,30,34,13,11,29,12,17,28,4,22,32,15,23,14,33,9,8,21,6,20,7,18,31],
  #v[1,7,12,17,0,6,30,29,19,10,34,15,24,2,25,23,3,8,31,33,4,22,28,5,20,26,11,9,27,32,14,21,16,13,18],
  #v[1,10,13,0,21,6,27,8,28,31,20,25,2,33,19,3,14,24,17,7,4,9,32,15,23,34,5,11,22,12,29,26,16,18,30]]

end CageWitness.Examples

/-!
A completion certificate splits on open incidences, closes impossible nodes using
the girth and cubic-degree constraints, and closes positive nodes by certifying
an explicit isomorphism to a listed model. The packed bounds and their original
proof are by Sean McLellan (Oceanswave, PR 216508). The tail-count proof here
supports four leftover vertices by bounding the selected set using the input
row degree. A set of four candidate neighbors can contain at most three actual
neighbors even when all four candidate bits are set.
-/
namespace Cage70.Checker
open Finset Erdos64Cage35

private def actVert (i : ℕ) : ℕ := if i < 16 then i else i + 15
private def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
private def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
private def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
private def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

private def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

private def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

private def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

private def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

private def buildCand (n mat2 bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let rest := buildCand n mat2 bad i
    let u := actVert i
    if bad.testBit u then rest
    else if popLe3 (rowMask n mat2 u) < 3 then rest ||| (1 <<< u)
    else rest

private def checkDeadSide (n mat1 mat2 forb1 v : ℕ) : Bool :=
  if v < n then
    if v < 16 ∨ 31 ≤ v then
      let rv := rowMask n mat1 v
      let dv := popLe3 rv
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let m0 := if (cand &&& 255) = 0 then 0 else 1
      let m1 := if (cand &&& 65280) = 0 then 0 else 1
      let mE := popLe3 (cand >>> 31)
      decide (dv + m0 + m1 + mE < 3)
    else false
  else false

private def checkBlockL (n adjL forbL f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjL u == (1 <<< (23 + u / 2))) &&
    (rowMask n forbL u == f0) &&
    checkBlockL n adjL forbL f0 base j

private def checkBlockP (n adjP forbP f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjP u == (1 <<< (16 + u / 2))) &&
    (rowMask n forbP u == f0) &&
    checkBlockP n adjP forbP f0 base j

private def checkSym (n adjP adjL forbP forbL p l sym : ℕ) : Bool :=
  if sym = 0 then true
  else if sym ≤ 4 then
    if l < 16 then
      let sz := 1 <<< sym
      let base := (l >>> sym) <<< sym
      checkBlockL n adjL forbL (rowMask n forbL l) base sz
    else false
  else if sym ≤ 8 then
    let s := sym - 4
    if p < 16 then
      let sz := 1 <<< s
      let base := (p >>> s) <<< s
      checkBlockP n adjP forbP (rowMask n forbP p) base sz
    else false
  else false

private def forbBlockL (n p base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockL n p base j (setBit2 n fP p u) (setBit2 n fL u p)

private def forbBlockP (n l base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockP n l base j (setBit2 n fP u l) (setBit2 n fL l u)

private def applyForbOrbit (n forbP forbL p l sym : ℕ) : ℕ × ℕ :=
  if sym = 0 then (setBit2 n forbP p l, setBit2 n forbL l p)
  else if sym ≤ 4 then
    let sz := 1 <<< sym
    let base := (l >>> sym) <<< sym
    forbBlockL n p base sz forbP forbL
  else
    let s := sym - 4
    let sz := 1 <<< s
    let base := (p >>> s) <<< s
    forbBlockP n l base sz forbP forbL


private def treeEdgesList : List (ℕ × ℕ) :=
  [(20, 26), (20, 24), (20, 25), (16, 24), (17, 24), (18, 25), (19, 25),
   (16, 16), (16, 17), (17, 18), (17, 19), (18, 20), (18, 21), (19, 22), (19, 23),
   (0, 16), (1, 16), (2, 17), (3, 17), (4, 18), (5, 18), (6, 19), (7, 19),
   (8, 20), (9, 20), (10, 21), (11, 21), (12, 22), (13, 22), (14, 23), (15, 23),
   (21, 26), (22, 26), (21, 27), (21, 28), (22, 29), (22, 30),
   (23, 27), (24, 27), (25, 28), (26, 28), (27, 29), (28, 29), (29, 30), (30, 30),
   (23, 0), (23, 1), (24, 2), (24, 3), (25, 4), (25, 5), (26, 6), (26, 7),
   (27, 8), (27, 9), (28, 10), (28, 11), (29, 12), (29, 13), (30, 14), (30, 15)]

private lemma treeEdgesList_iff (x z : Fin 31) :
    (x.val, z.val) ∈ treeEdgesList ↔ treeEdge x.val z.val = true := by
  revert x z
  decide

private def addEdgeList (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], aP, aL => (aP, aL)
  | (p, l) :: rest, aP, aL => addEdgeList n rest (setBit2 n aP p l) (setBit2 n aL l p)

/- ### Section 6: Soundness of the bit-packed verifier -/

private lemma singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

private lemma rowMask_lt (n mat u : ℕ) : rowMask n mat u < 2 ^ n :=
  Nat.mod_lt _ (Nat.two_pow_pos n)

private lemma rowMask_testBit (n mat u v : ℕ) (hv : v < n) :
    (rowMask n mat u).testBit v = mat.testBit (n * u + v) := by
  rw [rowMask, Nat.testBit_mod_two_pow, decide_eq_true hv, Bool.true_and, Nat.testBit_shiftRight]

private lemma pos_inj {n u1 v1 u2 v2 : ℕ} (hv1 : v1 < n) (hv2 : v2 < n)
    (h : n * u1 + v1 = n * u2 + v2) : u1 = u2 ∧ v1 = v2 := by
  have hpos : 0 < n := by omega
  have hmod := congrArg (fun x => x % n) h
  simp only [Nat.mul_add_mod, Nat.mod_eq_of_lt hv1, Nat.mod_eq_of_lt hv2] at hmod
  have hdiv := congrArg (fun x => x / n) h
  simp only [Nat.mul_add_div hpos, Nat.div_eq_of_lt hv1, Nat.div_eq_of_lt hv2, Nat.add_zero] at hdiv
  exact ⟨hdiv, hmod⟩

private lemma setBit2_rowMask {n mat u v x y : ℕ} (hv : v < n) (hy : y < n) :
    (rowMask n (setBit2 n mat u v) x).testBit y =
      ((rowMask n mat x).testBit y || decide (x = u ∧ y = v)) := by
  rw [rowMask_testBit n _ x y hy, setBit2, Nat.testBit_or, singleBit, rowMask_testBit n _ x y hy]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := pos_inj hv hy h
    exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma bitDiff_testBit_imp {a b i : ℕ} (h : (bitDiff a b).testBit i = true) :
    a.testBit i = true := by
  rw [bitDiff, Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

private lemma testBit_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ∃ k < n, b.testBit k = true ∧
      ∀ j : ℕ, (b &&& (b - 1)).testBit j = if j = k then false else b.testBit j := by
  classical
  have hex : ∃ i, b.testBit i = true := by
    by_contra hall
    apply hb
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    cases hi : b.testBit i
    · rfl
    · exact (hall ⟨i, hi⟩).elim
  let k := Nat.find hex
  have hk : b.testBit k = true := Nat.find_spec hex
  have hk_lt : k < n := by
    by_contra hge
    have h1 : b < 2 ^ k := lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : b.testBit k = false := Nat.testBit_lt_two_pow h1
    rw [hk] at h2
    cases h2
  have hmod0 : b % 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hj : j < k
    · have hfalse : b.testBit j = false := by
        cases hbj : b.testBit j
        · rfl
        · exact (Nat.find_min hex hj hbj).elim
      simp [hj, hfalse]
    · simp [hj]
  set q := b / 2 ^ k with hq_def
  have hbq : b = 2 ^ k * q := by
    have := Nat.div_add_mod b (2 ^ k)
    rw [← hq_def, hmod0] at this
    omega
  have hqodd : q % 2 = 1 := by
    have h1 := hk
    rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, ← hq_def] at h1
    exact h1
  have hpos2k : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbsub : b - 1 = 2 ^ k * (q - 1) + (2 ^ k - 1) := by
    have hq1 : 1 ≤ q := by
      rw [← Nat.div_add_mod q 2, hqodd]
      exact Nat.le_add_left 1 _
    have h1 : 2 ^ k * q = 2 ^ k * (q - 1) + 2 ^ k := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hq1]
    omega
  have hdiv_sub : (b - 1) / 2 ^ k = q - 1 := by
    rw [hbsub, Nat.mul_add_div hpos2k, Nat.div_eq_of_lt (by omega : 2 ^ k - 1 < 2 ^ k),
      Nat.add_zero]
  refine ⟨k, hk_lt, hk, fun j => ?_⟩
  rw [Nat.testBit_and]
  by_cases hjlt : j < k
  · have hbj : b.testBit j = false := by
      cases h1 : b.testBit j
      · rfl
      · exact (Nat.find_min hex hjlt h1).elim
    simp [hbj, show j ≠ k by omega]
  · by_cases hjeq : j = k
    · subst hjeq
      have hsubk : (b - 1).testBit k = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_sub]
        simp [show (q - 1) % 2 ≠ 1 by omega]
      rw [hsubk, Bool.and_false, if_pos rfl]
    · have hgt : k < j := by omega
      let d := j - k - 1
      have hdiv1 : (b - 1) / 2 ^ j = (q - 1) / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdiv_sub]
      have hdiv2 : b / 2 ^ j = q / 2 ^ (d + 1) := by
        rw [show j = k + (d + 1) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← hq_def]
      have hqdiv2 : (q - 1) / 2 = q / 2 := by
        have hq_eq : q - 1 = 2 * (q / 2) := by
          conv_lhs => rw [← Nat.div_add_mod q 2, hqodd]
          exact Nat.add_sub_cancel (2 * (q / 2)) 1
        rw [hq_eq, Nat.mul_comm, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hdiv_eq : (q - 1) / 2 ^ (d + 1) = q / 2 ^ (d + 1) := by
        rw [show d + 1 = 1 + d by omega, Nat.pow_add, Nat.pow_one,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hqdiv2]
      have htest : (b - 1).testBit j = b.testBit j := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
          hdiv1, hdiv2, hdiv_eq]
      simp [htest, hjeq]

private lemma card_bits_and_sub_one {b n : ℕ} (hb : b ≠ 0) (hlt : b < 2 ^ n) :
    ((univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true)).card + 1 =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  obtain ⟨k, hk_lt, hk, hbits⟩ := testBit_and_sub_one hb hlt
  let kf : Fin n := ⟨k, hk_lt⟩
  have heq : (univ : Finset (Fin n)).filter (fun i => (b &&& (b - 1)).testBit i.val = true) =
      ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).erase kf := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_erase, hbits i.val]
    by_cases hi : i = kf
    · subst hi; simp [kf]
    · have hne : i.val ≠ k := fun e => hi (Fin.ext e)
      simp [hi, hne]
  have hmem : kf ∈ (univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true) :=
    mem_filter.mpr ⟨mem_univ _, hk⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 0 < ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card :=
    Finset.card_pos.mpr ⟨kf, hmem⟩
  omega

private lemma card_bits_zero (n : ℕ) :
    ((univ : Finset (Fin n)).filter (fun i => (0 : ℕ).testBit i.val = true)).card = 0 := by
  simp

private lemma popLe3_eq_min {b n : ℕ} (hlt : b < 2 ^ n) :
    popLe3 b = min 3 ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card := by
  let c := ((univ : Finset (Fin n)).filter (fun i => b.testBit i.val = true)).card
  change popLe3 b = min 3 c
  unfold popLe3
  by_cases h0 : b = 0
  · subst h0; simp [c, card_bits_zero]
  · simp only [h0, ↓reduceIte]
    have hlt1 : b &&& (b - 1) < 2 ^ n := lt_of_le_of_lt Nat.and_le_left hlt
    have hc1 := card_bits_and_sub_one h0 hlt
    by_cases h1 : b &&& (b - 1) = 0
    · simp only [h1, ↓reduceIte]
      rw [h1, card_bits_zero] at hc1
      change 1 = min 3 c; omega
    · simp only [h1, ↓reduceIte]
      have hc2 := card_bits_and_sub_one h1 hlt1
      by_cases h2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) = 0
      · simp only [h2, ↓reduceIte]
        rw [h2, card_bits_zero] at hc2
        change 2 = min 3 c; omega
      · simp only [h2, ↓reduceIte]
        have hlt2 : (b &&& (b - 1)) &&& ((b &&& (b - 1)) - 1) < 2 ^ n :=
          lt_of_le_of_lt Nat.and_le_left hlt1
        have hc3 := card_bits_and_sub_one h2 hlt2
        change 3 = min 3 c; omega

private lemma stepMask_sound (n mat fuel bits v : ℕ)
    (hv : (stepMask n mat fuel bits).testBit v = true) :
    ∃ u < n, bits.testBit u = true ∧ (rowMask n mat u).testBit v = true := by
  induction fuel generalizing bits with
  | zero => simp [stepMask] at hv
  | succ fuel ih =>
    unfold stepMask at hv
    by_cases hb : bits = 0
    · simp [hb] at hv
    · simp only [hb, ↓reduceIte] at hv
      by_cases hu : ctz34 bits < n
      · simp only [hu, ↓reduceIte] at hv
        by_cases hbit : bits.testBit (ctz34 bits) = true
        · rw [if_pos hbit, Nat.testBit_or, Bool.or_eq_true] at hv
          rcases hv with hrow | hrest
          · exact ⟨ctz34 bits, hu, hbit, hrow⟩
          · obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hrest
            rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
            exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
        · rw [if_neg hbit] at hv
          obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
          rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
          exact ⟨w, hw_lt, hw_bit.1, hw_row⟩
      · simp only [hu, ↓reduceIte] at hv
        obtain ⟨w, hw_lt, hw_bit, hw_row⟩ := ih _ hv
        rw [Nat.testBit_and, Bool.and_eq_true] at hw_bit
        exact ⟨w, hw_lt, hw_bit.1, hw_row⟩

private lemma no_walk3 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 l1 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l = true) : False := by
  have hl : l1 ≠ l := fun e => by subst e; rw [hno] at e1; cases e1
  have hp : p ≠ p1 := fun e => by subst e; rw [hno] at e3; cases e3
  exact h.no_4cycle hp hl (hsub _ _ e1) (hsub _ _ e2) hR (hsub _ _ e3)

private lemma no_walk5 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 l1 l2 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true)
    (e4 : A p2 l2 = true) (e5 : A p2 l = true) : False := by
  have hp2 : p ≠ p2 := fun e => by subst e; rw [hno] at e5; cases e5
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk3 h hsub hR hno e3 e4 e5
  · by_cases hl2 : l2 = l
    · subst hl2; exact no_walk3 h hsub hR hno e1 e2 e3
    · by_cases hp12 : p1 = p2
      · subst hp12; exact no_walk3 h hsub hR hno e1 e2 e5
      · by_cases hl12 : l1 = l2
        · subst hl12; exact no_walk3 h hsub hR hno e1 e4 e5
        · exact h.no_6cycle hp1 hp2 hp12 hl12
            (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4) (hsub _ _ e5) hR

private lemma no_walk7 {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {A : Fin n → Fin n → Bool} (hsub : ∀ x z, A x z = true → R x z = true)
    {p p1 p2 p3 l1 l2 l3 l : Fin n} (hR : R p l = true) (hno : A p l = false)
    (e1 : A p l1 = true) (e2 : A p1 l1 = true) (e3 : A p1 l2 = true) (e4 : A p2 l2 = true)
    (e5 : A p2 l3 = true) (e6 : A p3 l3 = true) (e7 : A p3 l = true) : False := by
  by_cases hp1 : p = p1
  · subst hp1; exact no_walk5 h hsub hR hno e3 e4 e5 e6 e7
  · by_cases hp2 : p = p2
    · subst hp2; exact no_walk3 h hsub hR hno e5 e6 e7
    · by_cases hp3 : p = p3
      · subst hp3; rw [hno] at e7; cases e7
      · by_cases hp12 : p1 = p2
        · subst hp12; exact no_walk5 h hsub hR hno e1 e2 e5 e6 e7
        · by_cases hp13 : p1 = p3
          · subst hp13; exact no_walk3 h hsub hR hno e1 e2 e7
          · by_cases hp23 : p2 = p3
            · subst hp23; exact no_walk5 h hsub hR hno e1 e2 e3 e4 e7
            · exact h.no_8cycle hp2 hp1 (Ne.symm hp12) hp3 hp23 hp13
                (hsub _ _ e1) (hsub _ _ e2) (hsub _ _ e3) (hsub _ _ e4)
                (hsub _ _ e5) (hsub _ _ e6) (hsub _ _ e7) hR

private lemma distForb_sound {n : ℕ} {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 : ℕ}
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    {p l : Fin n} (hR : R p l = true) (hno : (rowMask n mat1 p.val).testBit l.val = false)
    (hdf : (distForb n mat1 mat2 p.val).testBit l.val = true) : False := by
  let A : Fin n → Fin n → Bool := fun x z => (rowMask n mat1 x.val).testBit z.val
  have hA1 : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → A x z = true :=
    fun _ _ hx => hx
  have hA2 : ∀ z x : Fin n, (rowMask n mat2 z.val).testBit x.val = true → A x z = true :=
    fun z x hx => (hsym x z).trans hx
  unfold distForb at hdf
  simp only [Nat.testBit_or, Bool.or_eq_true] at hdf
  rcases hdf with ((h1 | h3) | h5) | h7
  · rw [hno] at h1; cases h1
  · have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l.val h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk3 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ l e3)
  · have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l.val h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk5 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ l e5)
  · obtain ⟨p3, hp3, h6, e7⟩ := stepMask_sound n mat1 n _ l.val h7
    have h6' := bitDiff_testBit_imp h6
    obtain ⟨l3, hl3, h5, e6⟩ := stepMask_sound n mat2 n _ p3 h6'
    have h5' := bitDiff_testBit_imp h5
    obtain ⟨p2, hp2, h4, e5⟩ := stepMask_sound n mat1 n _ l3 h5'
    have h4' := bitDiff_testBit_imp h4
    obtain ⟨l2, hl2, h3, e4⟩ := stepMask_sound n mat2 n _ p2 h4'
    have h3' := bitDiff_testBit_imp h3
    obtain ⟨p1, hp1, h2, e3⟩ := stepMask_sound n mat1 n _ l2 h3'
    have h2' := bitDiff_testBit_imp h2
    obtain ⟨l1, hl1, e1, e2⟩ := stepMask_sound n mat2 n _ p1 h2'
    exact no_walk7 h hsub hR hno
      (hA1 p ⟨l1, hl1⟩ e1) (hA2 ⟨l1, hl1⟩ ⟨p1, hp1⟩ e2) (hA1 ⟨p1, hp1⟩ ⟨l2, hl2⟩ e3)
      (hA2 ⟨l2, hl2⟩ ⟨p2, hp2⟩ e4) (hA1 ⟨p2, hp2⟩ ⟨l3, hl3⟩ e5)
      (hA2 ⟨l3, hl3⟩ ⟨p3, hp3⟩ e6) (hA1 ⟨p3, hp3⟩ l e7)

private lemma buildCand_testBit (n mat2 bad k i : ℕ) (hik : i < k)
    (hbad : bad.testBit (actVert i) = false)
    (hdeg : popLe3 (rowMask n mat2 (actVert i)) < 3) :
    (buildCand n mat2 bad k).testBit (actVert i) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold buildCand
    dsimp only
    by_cases heq : i = k
    · subst heq
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, hdeg, Nat.testBit_or, singleBit,
        beq_self_eq_true, Bool.or_true]
    · have hrec := ih (by omega)
      split_ifs
      · exact hrec
      · rw [Nat.testBit_or, hrec]; rfl
      · exact hrec

private lemma buildCand_lt (n mat2 bad k : ℕ) (hk : k ≤ n - 15) (hn : 32 ≤ n) :
    buildCand n mat2 bad k < 2 ^ n := by
  induction k with
  | zero => exact Nat.two_pow_pos n
  | succ k ih =>
    unfold buildCand
    dsimp only
    have hrec := ih (by omega)
    split_ifs
    · exact hrec
    · have hu : actVert k < n := by unfold actVert; split_ifs <;> omega
      have hbit : (1 : ℕ) <<< actVert k < 2 ^ n := by
        rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by omega) hu
      exact Nat.or_lt_two_pow hrec hbit
    · exact hrec

private lemma checkDeadSide_sound {n : ℕ} (hn1 : 32 ≤ n) (hn2 : n ≤ 35)
    {R : Fin n → Fin n → Bool} (h : ValidInc n R)
    {mat1 mat2 forb1 : ℕ}
    (hfull : ∀ (p l : Fin n), 16 ≤ l.val → l.val < 31 → R p l = true →
      (rowMask n mat1 p.val).testBit l.val = true)
    (hhalf : ∀ (p l1 l2 : Fin n), (p.val < 16 ∨ 31 ≤ p.val) →
      l1.val < 16 → l2.val < 16 → l1.val / 8 = l2.val / 8 →
      R p l1 = true → R p l2 = true → l1 = l2)
    (hsub : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n mat1 x.val).testBit z.val = (rowMask n mat2 z.val).testBit x.val)
    (hforb : ∀ x z : Fin n, (rowMask n forb1 x.val).testBit z.val = true → R x z = false)
    {v : ℕ} (hdead : checkDeadSide n mat1 mat2 forb1 v = true) : False := by
  unfold checkDeadSide at hdead
  by_cases hvn : v < n
  · simp only [hvn, ↓reduceIte] at hdead
    by_cases hv_act : v < 16 ∨ 31 ≤ v
    · simp only [hv_act, ↓reduceIte, decide_eq_true_eq] at hdead
      let p : Fin n := ⟨v, hvn⟩
      let rv := rowMask n mat1 v
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let S := univ.filter (fun l : Fin n => R p l = true)
      let S_old := S.filter (fun l => rv.testBit l.val = true)
      let S_new := S.filter (fun l => rv.testBit l.val = false)
      have hS : S.card = 3 := h.rows p
      have hsplit : S_old.card + S_new.card = 3 := by
        have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun l : Fin n => rv.testBit l.val = true)
        have hnot : S.filter (fun l => ¬ rv.testBit l.val = true) = S_new := by
          ext l; simp [S_new]
        rw [hnot, hS] at hpart
        exact hpart
      have hSold_eq : S_old = univ.filter (fun l : Fin n => rv.testBit l.val = true) := by
        ext l
        simp only [S_old, S, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
        exact hsub p l
      have hSold_le3 : S_old.card ≤ 3 := by omega
      have hdp : popLe3 rv = S_old.card := by
        rw [popLe3_eq_min (rowMask_lt n mat1 v), ← hSold_eq]
        omega
      have hSnew_act : ∀ l ∈ S_new, l.val < 16 ∨ 31 ≤ l.val := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        by_contra hmid
        have h16 : 16 ≤ l.val := by omega
        have h31 : l.val < 31 := by omega
        have hbit := hfull p l h16 h31 hRl
        rw [hl'.2] at hbit
        cases hbit
      have hSnew_cand : ∀ l ∈ S_new, cand.testBit l.val = true := by
        intro l hl
        have hl' := mem_filter.mp hl
        have hRl : R p l = true := (mem_filter.mp hl'.1).2
        have hno : rv.testBit l.val = false := hl'.2
        have hact := hSnew_act l hl
        have hforb_l : (rowMask n forb1 v).testBit l.val = false := by
          cases hf : (rowMask n forb1 v).testBit l.val
          · rfl
          · have := hforb p l hf; rw [hRl] at this; cases this
        have hdf_l : (distForb n mat1 mat2 v).testBit l.val = false := by
          cases hd : (distForb n mat1 mat2 v).testBit l.val
          · rfl
          · exact (distForb_sound h hsub hsym hRl hno hd).elim
        have hbad_l : bad.testBit l.val = false := by
          simp [bad, Nat.testBit_or, hno, hforb_l, hdf_l]
        have hdeg_l : popLe3 (rowMask n mat2 l.val) < 3 := by
          rw [popLe3_eq_min (rowMask_lt n mat2 l.val)]
          let T := univ.filter (fun x : Fin n => (rowMask n mat2 l.val).testBit x.val = true)
          have hTsub : T ⊆ (univ.filter (fun x : Fin n => R x l = true)).erase p := by
            intro x hx
            have hxb : (rowMask n mat1 x.val).testBit l.val = true :=
              (hsym x l).trans (mem_filter.mp hx).2
            have hxp : x ≠ p := by
              intro e; subst e; rw [hno] at hxb; cases hxb
            exact mem_erase.mpr ⟨hxp, mem_filter.mpr ⟨mem_univ _, hsub x l hxb⟩⟩
          have hTcard : T.card ≤ 2 := by
            have hle := Finset.card_le_card hTsub
            have hmem : p ∈ univ.filter (fun x : Fin n => R x l = true) :=
              mem_filter.mpr ⟨mem_univ _, hRl⟩
            rw [Finset.card_erase_of_mem hmem, h.cols l] at hle
            exact hle
          change min 3 T.card < 3
          omega
        rcases hact with hl16 | hl31
        · have hact_eq : actVert l.val = l.val := by simp [actVert, hl16]
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) l.val (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
        · have hact_eq : actVert (l.val - 15) = l.val := by
            unfold actVert; simp [show ¬ (l.val - 15 < 16) by omega]; omega
          rw [← hact_eq]
          exact buildCand_testBit n mat2 bad (n - 15) (l.val - 15) (by omega)
            (by simpa [hact_eq] using hbad_l) (by simpa [hact_eq] using hdeg_l)
      let S0 := S_new.filter (fun l => l.val < 8)
      let S1 := S_new.filter (fun l => 8 ≤ l.val ∧ l.val < 16)
      let SE := S_new.filter (fun l => 31 ≤ l.val)
      have hSnew_sub : S_new ⊆ S0 ∪ (S1 ∪ SE) := by
        intro l hl
        rcases hSnew_act l hl with hl16 | hl31
        · by_cases hl8 : l.val < 8
          · exact mem_union_left _ (mem_filter.mpr ⟨hl, hl8⟩)
          · exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hl, by omega, hl16⟩))
        · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hl, hl31⟩))
      have hSnew_le : S_new.card ≤ S0.card + S1.card + SE.card := by
        calc S_new.card ≤ (S0 ∪ (S1 ∪ SE)).card := Finset.card_le_card hSnew_sub
          _ ≤ S0.card + (S1 ∪ SE).card := Finset.card_union_le _ _
          _ ≤ S0.card + (S1.card + SE.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ = S0.card + S1.card + SE.card := by omega
      have hS0 : S0.card ≤ if (cand &&& 255) = 0 then 0 else 1 := by
        have hle1 : S0.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act (by omega) (by omega) (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S0.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h255 : (255 : ℕ).testBit l.val = true := by
            have : (255 : ℕ) = 2 ^ 8 - 1 := by decide
            rw [this, Nat.testBit_two_pow_sub_one, decide_eq_true hl'.2]
          have hnz : (cand &&& 255) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h255, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hS1 : S1.card ≤ if (cand &&& 65280) = 0 then 0 else 1 := by
        have hle1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
          have ha' := mem_filter.mp ha; have hb' := mem_filter.mp hb
          exact hhalf p a b hv_act ha'.2.2 hb'.2.2 (by omega)
            (mem_filter.mp (mem_filter.mp ha'.1).1).2 (mem_filter.mp (mem_filter.mp hb'.1).1).2
        by_cases hne : S1.Nonempty
        · obtain ⟨l, hl⟩ := hne
          have hl' := mem_filter.mp hl
          have hc := hSnew_cand l hl'.1
          have h65280 : (65280 : ℕ).testBit l.val = true := by
            have h1 : (65280 : ℕ) = (2 ^ 8 - 1) <<< 8 := by decide
            rw [h1, Nat.testBit_shiftLeft, decide_eq_true (by omega : l.val ≥ 8), Bool.true_and,
              Nat.testBit_two_pow_sub_one, decide_eq_true (by omega : l.val - 8 < 8)]
          have hnz : (cand &&& 65280) ≠ 0 := by
            intro hz
            have hb := congrArg (fun x => x.testBit l.val) hz
            rw [Nat.testBit_and, hc, h65280, Nat.zero_testBit] at hb
            cases hb
          simp [hnz, hle1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact Nat.zero_le _
      have hSE : SE.card ≤ popLe3 (cand >>> 31) := by
        have hcand_lt : cand < 2 ^ 35 :=
          lt_of_lt_of_le (buildCand_lt n mat2 bad (n - 15) le_rfl hn1)
            (Nat.pow_le_pow_right (by omega) hn2)
        have hshr_lt : cand >>> 31 < 2 ^ 4 := by
          rw [Nat.shiftRight_eq_div_pow]
          have : 2 ^ 35 = 2 ^ 4 * 2 ^ 31 := by decide
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 31)]
          omega
        rw [popLe3_eq_min hshr_lt]
        let f : Fin n → Fin 4 := fun l => ⟨min (l.val - 31) 3, by omega⟩
        have hinj : Set.InjOn f (SE : Set (Fin n)) := by
          intro a ha b hb eq
          have ha' := (mem_filter.mp ha).2
          have hb' := (mem_filter.mp hb).2
          have hv := congrArg Fin.val eq
          dsimp [f] at hv
          exact Fin.ext (by omega)
        let T3 := (univ : Finset (Fin 4)).filter (fun j => (cand >>> 31).testBit j.val = true)
        have hsub3 : SE.image f ⊆ T3 := by
          intro j hj
          obtain ⟨l, hl, rfl⟩ := mem_image.mp hj
          have hl' := mem_filter.mp hl
          have hbit := hSnew_cand l hl'.1
          have hfl : (f l).val = l.val - 31 := by dsimp [f]; omega
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          rw [Nat.testBit_shiftRight, hfl, show 31 + (l.val - 31) = l.val by omega]
          exact hbit
        have hcard3 : SE.card ≤ T3.card := by
          rw [← Finset.card_image_of_injOn hinj]
          exact Finset.card_le_card hsub3
        have hSEle3 : SE.card ≤ 3 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega : S_new.card ≤ 3)
        change SE.card ≤ min 3 T3.card
        omega
      change popLe3 rv + (if (cand &&& 255) = 0 then 0 else 1) +
        (if (cand &&& 65280) = 0 then 0 else 1) + popLe3 (cand >>> 31) < 3 at hdead
      omega
    · simp [hv_act] at hdead
  · simp [hvn] at hdead

/- ### Section 6B: Binary-tree XOR involutions and `runCert` soundness -/

private lemma xor16_self_cancel (a b : Fin 16) : a.val ^^^ (a.val ^^^ b.val) = b.val := by
  revert a b; decide

private lemma xor16_block_lt (s : Fin 4) (a b : Fin 16) :
    a.val / (2 ^ (s.val + 1)) = b.val / (2 ^ (s.val + 1)) →
    a.val ^^^ b.val < 2 ^ (s.val + 1) := by
  revert s a b; decide

private lemma block_mem_bounds {d x l : ℕ} (hd : 0 < d) (hdiv : x / d = l / d) :
    (l / d) * d ≤ x ∧ x - (l / d) * d < d := by
  have h1 := Nat.div_add_mod x d
  have h2 := Nat.mod_lt x hd
  rw [hdiv, Nat.mul_comm] at h1
  omega

private def bxLP (s base m x : ℕ) : ℕ :=
  if 23 ≤ x ∧ x < 31 ∧ 2 ≤ s ∧ (x - 23) / (2 ^ (s - 1)) = base / (2 ^ s) then
    23 + ((x - 23) ^^^ (m / 2))
  else if 21 ≤ x ∧ x < 23 ∧ s = 4 then
    21 + ((x - 21) ^^^ (m / 8))
  else x

private def bxLL (s base m z : ℕ) : ℕ :=
  if z < 16 ∧ z / (2 ^ s) = base / (2 ^ s) then
    z ^^^ m
  else if 27 ≤ z ∧ z < 31 ∧ 3 ≤ s ∧ (z - 27) / (2 ^ (s - 2)) = base / (2 ^ s) then
    27 + ((z - 27) ^^^ (m / 4))
  else z

private lemma bxL_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxLP sv base m x.val < 31 ∧ bxLP sv base m (bxLP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxLL sv base m z.val < 31 ∧ bxLL sv base m (bxLL sv base m z.val) = z.val) ∧
    (∀ x : Fin 16, bxLP sv base m x.val = x.val) ∧
    (∀ z : Fin 16,
      (z.val / 2 ^ sv = base / 2 ^ sv → bxLL sv base m z.val = z.val ^^^ m ∧
        bxLL sv base m z.val < 16 ∧ bxLL sv base m z.val / 2 ^ sv = base / 2 ^ sv) ∧
      (z.val / 2 ^ sv ≠ base / 2 ^ sv → bxLL sv base m z.val = z.val)) := by
  revert s k
  decide +kernel

private lemma bxL_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxLP sv base m e.1) (bxLL sv base m e.2) = true := by
  revert s k
  decide +kernel

private def bxPP (s base m x : ℕ) : ℕ :=
  if x < 16 ∧ x / (2 ^ s) = base / (2 ^ s) then
    x ^^^ m
  else if 16 ≤ x ∧ x < 20 ∧ 3 ≤ s ∧ (x - 16) / (2 ^ (s - 2)) = base / (2 ^ s) then
    16 + ((x - 16) ^^^ (m / 4))
  else x

private def bxPL (s base m z : ℕ) : ℕ :=
  if 16 ≤ z ∧ z < 24 ∧ 2 ≤ s ∧ (z - 16) / (2 ^ (s - 1)) = base / (2 ^ s) then
    16 + ((z - 16) ^^^ (m / 2))
  else if 24 ≤ z ∧ z < 26 ∧ s = 4 then
    24 + ((z - 24) ^^^ (m / 8))
  else z

private lemma bxP_props (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    (∀ x : Fin 31, bxPP sv base m x.val < 31 ∧ bxPP sv base m (bxPP sv base m x.val) = x.val) ∧
    (∀ z : Fin 31, bxPL sv base m z.val < 31 ∧ bxPL sv base m (bxPL sv base m z.val) = z.val) ∧
    (∀ z : Fin 16, bxPL sv base m z.val = z.val) ∧
    (∀ x : Fin 16,
      (x.val / 2 ^ sv = base / 2 ^ sv → bxPP sv base m x.val = x.val ^^^ m ∧
        bxPP sv base m x.val < 16 ∧ bxPP sv base m x.val / 2 ^ sv = base / 2 ^ sv) ∧
      (x.val / 2 ^ sv ≠ base / 2 ^ sv → bxPP sv base m x.val = x.val)) := by
  revert s k
  decide +kernel

private lemma bxP_treeEdge (s : Fin 4) (k : Fin 16) :
    let sv := s.val + 1
    let base := (k.val / 2 ^ sv) * 2 ^ sv
    let m := k.val % 2 ^ sv
    ∀ e ∈ treeEdgesList, treeEdge (bxPP sv base m e.1) (bxPL sv base m e.2) = true := by
  revert s k
  decide +kernel


private structure StateInv (n : ℕ) (R : Fin n → Fin n → Bool)
    (adjP adjL forbP forbL : ℕ) : Prop where
  adj_sub : ∀ x z : Fin n, (rowMask n adjP x.val).testBit z.val = true → R x z = true
  adj_sym : ∀ x z : Fin n,
    (rowMask n adjP x.val).testBit z.val = (rowMask n adjL z.val).testBit x.val
  tree_sub : ∀ x z : Fin n, treeEdge x.val z.val = true →
    (rowMask n adjP x.val).testBit z.val = true
  forb_disj : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true → R x z = false
  forb_sym : ∀ x z : Fin n,
    (rowMask n forbP x.val).testBit z.val = (rowMask n forbL z.val).testBit x.val
  forb_act : ∀ x z : Fin n, (rowMask n forbP x.val).testBit z.val = true →
    (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)

private lemma stateInv_addEdge {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = true) :
    StateInv n R (setBit2 n adjP p l) (setBit2 n adjL l p) forbP forbL where
  adj_sub x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.adj_sub x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  adj_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.adj_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  tree_sub x z ht := by
    rw [setBit2_rowMask hl z.isLt, hinv.tree_sub x z ht]
    rfl
  forb_disj := hinv.forb_disj
  forb_sym := hinv.forb_sym
  forb_act := hinv.forb_act

private lemma stateInv_addForb {n : ℕ} {R : Fin n → Fin n → Bool}
    {adjP adjL forbP forbL p l : ℕ} (hp : p < n) (hl : l < n)
    (hp_act : p < 16 ∨ 31 ≤ p) (hl_act : l < 16 ∨ 31 ≤ l)
    (hinv : StateInv n R adjP adjL forbP forbL) (hR : R ⟨p, hp⟩ ⟨l, hl⟩ = false) :
    StateInv n R adjP adjL (setBit2 n forbP p l) (setBit2 n forbL l p) where
  adj_sub := hinv.adj_sub
  adj_sym := hinv.adj_sym
  tree_sub := hinv.tree_sub
  forb_disj x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_disj x z h1
    · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
      have hzz : z = ⟨l, hl⟩ := Fin.ext hz
      subst hxx; subst hzz; exact hR
  forb_sym x z := by
    rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hinv.forb_sym x z]
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    tauto
  forb_act x z hb := by
    rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
    rcases hb with h1 | ⟨hx, hz⟩
    · exact hinv.forb_act x z h1
    · rw [hx, hz]; exact ⟨hp_act, hl_act⟩

private lemma checkBlockL_spec {n adjL forbL f0 base sz : ℕ}
    (h : checkBlockL n adjL forbL f0 base sz = true) :
    ∀ j < sz, rowMask n adjL (base + j) = (1 <<< (23 + (base + j) / 2)) ∧
      rowMask n forbL (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockL at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)

private lemma checkBlockP_spec {n adjP forbP f0 base sz : ℕ}
    (h : checkBlockP n adjP forbP f0 base sz = true) :
    ∀ j < sz, rowMask n adjP (base + j) = (1 <<< (16 + (base + j) / 2)) ∧
      rowMask n forbP (base + j) = f0 := by
  induction sz with
  | zero => intro j hj; omega
  | succ sz ih =>
    unfold checkBlockP at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    intro j hj
    by_cases heq : j = sz
    · subst heq; exact h.1
    · exact ih h.2 j (by omega)


private lemma addEdgeList_adj {n : ℕ} (es : List (ℕ × ℕ)) {aP aL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hsub : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true → R x z = true)
    (hsym : ∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = (rowMask n aL z.val).testBit x.val) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true → R x z = true) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es aP aL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n aP x.val).testBit z.val = true →
      (rowMask n (addEdgeList n es aP aL).1 x.val).testBit z.val = true) ∧
    (∀ e ∈ es, e.1 < n → e.2 < n →
      (rowMask n (addEdgeList n es aP aL).1 e.1).testBit e.2 = true) := by
  induction es generalizing aP aL with
  | nil =>
    exact ⟨hsub, hsym, fun _ _ h => h, fun _ h => by cases h⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hRpl⟩ := hes (p, l) (by simp)
    have hsub' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val = true → R x z = true := by
      intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hsub x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    have hsym' : ∀ x z : Fin n, (rowMask n (setBit2 n aP p l) x.val).testBit z.val =
        (rowMask n (setBit2 n aL l p) z.val).testBit x.val := by
      intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    obtain ⟨h1, h2, h3, h4⟩ := ih (fun e' he' => hes e' (by simp [he'])) hsub' hsym'
    refine ⟨h1, h2, fun x z hb => h3 x z (by rw [setBit2_rowMask hl z.isLt, hb]; rfl), ?_⟩
    intro e' he' hp' hl'
    rcases List.mem_cons.mp he' with rfl | hmem
    · exact h3 ⟨p, hp'⟩ ⟨l, hl'⟩ (by rw [setBit2_rowMask hl' hl']; simp)
    · exact h4 e' hmem hp' hl'

private lemma addEdgeList_forb {n : ℕ} (es : List (ℕ × ℕ)) {fP fL : ℕ}
    {R : Fin n → Fin n → Bool}
    (hes : ∀ e ∈ es, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false)
    (hdisj : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true → R x z = false)
    (hsym : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = (rowMask n fL z.val).testBit x.val)
    (hact : ∀ x z : Fin n, (rowMask n fP x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) :
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true → R x z = false) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val =
      (rowMask n (addEdgeList n es fP fL).2 z.val).testBit x.val) ∧
    (∀ x z : Fin n, (rowMask n (addEdgeList n es fP fL).1 x.val).testBit z.val = true →
      (x.val < 16 ∨ 31 ≤ x.val) ∧ (z.val < 16 ∨ 31 ≤ z.val)) := by
  induction es generalizing fP fL with
  | nil => exact ⟨hdisj, hsym, hact⟩
  | cons e rest ih =>
    rcases e with ⟨p, l⟩
    obtain ⟨hp, hl, hpa, hla, hRpl⟩ := hes (p, l) (by simp)
    refine ih (fun e' he' => hes e' (by simp [he'])) ?_ ?_ ?_
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hdisj x z h1
      · have hxx : x = ⟨p, hp⟩ := Fin.ext hx
        have hzz : z = ⟨l, hl⟩ := Fin.ext hz
        subst hxx; subst hzz; exact hRpl
    · intro x z
      rw [setBit2_rowMask hl z.isLt, setBit2_rowMask hp x.isLt, hsym x z]
      congr 1; apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; tauto
    · intro x z hb
      rw [setBit2_rowMask hl z.isLt, Bool.or_eq_true, decide_eq_true_eq] at hb
      rcases hb with h1 | ⟨hx, hz⟩
      · exact hact x z h1
      · rw [hx, hz]; exact ⟨hpa, hla⟩

private lemma treeIndices {p l : ℕ} (he : treeEdge p l = true) : p < 31 ∧ l < 31 := by
  unfold treeEdge at he
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at he
  omega

private lemma mkStateInv {n : ℕ} (hn : 32 ≤ n)
    {R : Fin n → Fin n → Bool} (ht : HasTree n R)
    (extraEdges extraForbs : List (ℕ × ℕ))
    (he : ∀ e ∈ extraEdges, ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true)
    (hf : ∀ e ∈ extraForbs, ∃ (hp : e.1 < n) (hl : e.2 < n),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = false) :
    let a := addEdgeList n (treeEdgesList ++ extraEdges) 0 0
    let f := addEdgeList n extraForbs 0 0
    StateInv n R a.1 a.2 f.1 f.2 := by
  have hall_e : ∀ e ∈ treeEdgesList ++ extraEdges,
      ∃ (hp : e.1 < n) (hl : e.2 < n), R ⟨e.1, hp⟩ ⟨e.2, hl⟩ = true := by
    intro e hmem
    rcases List.mem_append.mp hmem with hm | hm
    · have hb : e.1 < 31 ∧ e.2 < 31 ∧ treeEdge e.1 e.2 = true := by
        have : ∀ x ∈ treeEdgesList, x.1 < 31 ∧ x.2 < 31 ∧ treeEdge x.1 x.2 = true := by decide
        exact this e hm
      exact ⟨by omega, by omega, ht ⟨e.1, by omega⟩ ⟨e.2, by omega⟩ hb.2.2⟩
    · exact he e hm
  have hzero_row : ∀ x z : Fin n, (rowMask n 0 x.val).testBit z.val = false := by
    intro x z; rw [rowMask_testBit n 0 x.val z.val z.isLt, Nat.zero_testBit]
  obtain ⟨ha1, ha2, _, ha4⟩ := addEdgeList_adj (treeEdgesList ++ extraEdges) hall_e
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
  obtain ⟨hf1, hf2, hf3⟩ := addEdgeList_forb extraForbs hf
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
    (fun x z => by rw [hzero_row, hzero_row])
    (fun x z hb => by rw [hzero_row] at hb; cases hb)
  refine ⟨ha1, ha2, ?_, hf1, hf2, hf3⟩
  intro x z hte
  obtain ⟨hx31, hz31⟩ := treeIndices hte
  have hmem : (x.val, z.val) ∈ treeEdgesList := (treeEdgesList_iff ⟨x.val, hx31⟩ ⟨z.val, hz31⟩).mpr hte
  exact ha4 (x.val, z.val) (List.mem_append_left _ hmem) x.isLt z.isLt

/-- A branch refuting every counterexample at the representative also refutes
the whole binary-tree orbit. The invariant is transported under relabeling;
it may include the assertion that no listed cage model embeds. -/
private theorem orbit_forbidden {n : ℕ} (hn1 : 32 ≤ n)
    {bad : (Fin n → Fin n → Bool) → Prop}
    (stable : ∀ (σ τ : Equiv.Perm (Fin n)) R, bad R → bad (fun x l => R (σ x) (τ l)))
    {p l sym adjP adjL forbP forbL : ℕ} (hp_lt : p < n) (hl_lt : l < n)
    (hp_act : p < 16 ∨ 31 ≤ p) (hl_act : l < 16 ∨ 31 ≤ l) (hsym_le : sym ≤ 8)
    (hsym_ok : checkSym n adjP adjL forbP forbL p l sym = true)
    {R : Fin n → Fin n → Bool} (hR : ValidInc n R) (ht : HasTree n R)
    (hinv : StateInv n R adjP adjL forbP forbL) (hb : bad R)
    (hno_pl : ∀ R', ValidInc n R' → HasTree n R' →
      StateInv n R' adjP adjL forbP forbL → bad R' → R' ⟨p,hp_lt⟩ ⟨l,hl_lt⟩ = false) :
    StateInv n R adjP adjL
      (applyForbOrbit n forbP forbL p l sym).1 (applyForbOrbit n forbP forbL p l sym).2 := by
  unfold applyForbOrbit
  by_cases hs0 : sym = 0
  · simp only [hs0, ↓reduceIte]
    exact stateInv_addForb hp_lt hl_lt hp_act hl_act hinv (hno_pl R hR ht hinv hb)
  · simp only [hs0, ↓reduceIte]
    by_cases hs4 : sym ≤ 4
    · simp only [hs4, ↓reduceIte]
      unfold checkSym at hsym_ok
      simp only [hs0, hs4, ↓reduceIte] at hsym_ok
      have hl16 : l < 16 := by
        by_contra hge; simp [hge] at hsym_ok
      simp only [hl16, ↓reduceIte] at hsym_ok
      have hblk := checkBlockL_spec hsym_ok
      set sz := 1 <<< sym
      set base := (l >>> sym) <<< sym
      have hsz_eq : sz = 2 ^ sym := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
      have hbase_eq : base = (l / 2 ^ sym) * 2 ^ sym := by
        dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hbase_div : base / 2 ^ sym = l / 2 ^ sym := by
        rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos sym)]
      have hbase_le : base + sz ≤ 16 := by
        rw [hsz_eq, hbase_eq]
        rcases show sym = 1 ∨ sym = 2 ∨ sym = 3 ∨ sym = 4 by omega with
          hs | hs | hs | hs <;> rw [hs] <;> omega
      have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
          R ⟨p, hp_lt⟩ ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ = false := by
        intro j hj
        have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
        have hsame_div : l / 2 ^ sym = (base + j) / 2 ^ sym := by
          have hj0 : j / 2 ^ sym = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
            Nat.mul_add_div (Nat.two_pow_pos sym), hj0, Nat.add_zero]
        let sf : Fin 4 := ⟨sym - 1, by omega⟩
        have hsv : sf.val + 1 = sym := by dsimp [sf]; omega
        let m := l ^^^ (base + j)
        have hm_lt : m < 2 ^ sym := by
          have := xor16_block_lt sf ⟨l, hl16⟩ ⟨base + j, hu16⟩
            (by simpa [hsv] using hsame_div)
          simpa [hsv, m] using this
        have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
        let kf : Fin 16 := ⟨base + m, hkm_lt⟩
        have hk_div : kf.val / 2 ^ sym = l / 2 ^ sym := by
          dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym),
            Nat.mul_add_div (Nat.two_pow_pos sym),
            Nat.div_eq_of_lt hm_lt, Nat.add_zero]
        have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
          rw [hsv, hk_div, hbase_eq]
        have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
          rw [hsv]; dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (l / 2 ^ sym), Nat.mul_add_mod,
            Nat.mod_eq_of_lt hm_lt]
        have hprops := bxL_props sf kf
        have hte_eq := bxL_treeEdge sf kf
        dsimp only at hprops hte_eq
        rw [hk_base, hk_m, hsv] at hprops hte_eq
        let gPf : Fin n → Fin n := fun a =>
          if ha : a.val < 31 then
            ⟨bxLP sym base m a.val, by have h1 : bxLP sym base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
          else a
        let gLf : Fin n → Fin n := fun b =>
          if hb : b.val < 31 then
            ⟨bxLL sym base m b.val, by have h1 : bxLL sym base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
          else b
        have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
          intro a; apply Fin.ext; dsimp [gPf]
          by_cases ha : a.val < 31
          · have hlt := (hprops.1 ⟨a.val, ha⟩).1
            simp only [ha, ↓reduceDIte, hlt]
            exact (hprops.1 ⟨a.val, ha⟩).2
          · simp [ha]
        have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
          intro b; apply Fin.ext; dsimp [gLf]
          by_cases hb : b.val < 31
          · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
            simp only [hb, ↓reduceDIte, hlt]
            exact (hprops.2.1 ⟨b.val, hb⟩).2
          · simp [hb]
        let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
        let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
        let R' := fun a b => R (gP a) (gL b)
        have hR' : ValidInc n R' := hR.perm gP gL
        have hgP_act : ∀ a : Fin n, (a.val < 16 ∨ 31 ≤ a.val) → gP a = a := by
          intro a ha; apply Fin.ext; dsimp [gP, gPf]
          rcases ha with ha16 | ha31
          · simp only [show a.val < 31 by omega, ↓reduceDIte]
            exact hprops.2.2.1 ⟨a.val, ha16⟩
          · simp [show ¬ (a.val < 31) by omega]
        have ht' : HasTree n R' := by
          intro a b htab
          obtain ⟨ha31, hb31⟩ := treeIndices htab
          have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
          apply ht (gP a) (gL b)
          dsimp [gP, gL, gPf, gLf]
          simp only [ha31, hb31, ↓reduceDIte]
          exact hte_eq (a.val, b.val) hmem
        have hinv' : StateInv n R' adjP adjL forbP forbL := by
          refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
          · intro a b hab
            by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
            · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
            · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
              · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
              · by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
                · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
                  have hbj : b.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                  have hbe : base + (b.val - base) = b.val := by rw [hbase_eq]; omega
                  have hrow := (hblk (b.val - base) hbj).1
                  rw [hbe] at hrow
                  have hbit : (rowMask n adjL b.val).testBit a.val = true :=
                    (hinv.adj_sym a b).symm.trans hab
                  rw [hrow, singleBit, beq_iff_eq] at hbit
                  exact ht' a b (by unfold treeEdge; simp [hb_blk.1, hbit.symm])
                · have hga : gP a = a := hgP_act a (by omega)
                  have hgb : gL b = b := by
                    apply Fin.ext; dsimp [gL, gLf]
                    by_cases hb31 : b.val < 31
                    · simp only [hb31, ↓reduceDIte]
                      have hb16 : b.val < 16 := by omega
                      have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                        rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                      exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                    · simp [hb31]
                  dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
          · intro a b hab
            have hact_ab := hinv.forb_act a b hab
            have hga : gP a = a := hgP_act a hact_ab.1
            dsimp [R']; rw [hga]
            by_cases hb_blk : b.val < 16 ∧ b.val / 2 ^ sym = l / 2 ^ sym
            · have hb_bdiv : b.val / 2 ^ sym = base / 2 ^ sym := hb_blk.2.trans hbase_div.symm
              have h1 := (hprops.2.2.2 ⟨b.val, hb_blk.1⟩).1 hb_bdiv
              have hgb_val : (gL b).val = bxLL sym base m b.val := by
                dsimp [gL, gLf]; simp [show b.val < 31 by omega]
              have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos sym) hb_blk.2
              have hgb_div : (gL b).val / 2 ^ sym = l / 2 ^ sym := by
                rw [hgb_val, h1.2.2, hbase_div]
              have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos sym) hgb_div
              have hf1 := (hblk (b.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
              have hf2 := (hblk ((gL b).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
              rw [show base + (b.val - base) = b.val by rw [hbase_eq]; omega] at hf1
              rw [show base + ((gL b).val - base) = (gL b).val by rw [hbase_eq]; omega] at hf2
              have hflb : (rowMask n forbL b.val).testBit a.val = true :=
                (hinv.forb_sym a b).symm.trans hab
              rw [hf1, ← hf2] at hflb
              exact hinv.forb_disj a (gL b) ((hinv.forb_sym a (gL b)).trans hflb)
            · have hgb : gL b = b := by
                apply Fin.ext; dsimp [gL, gLf]
                by_cases hb31 : b.val < 31
                · simp only [hb31, ↓reduceDIte]
                  have hb16 : b.val < 16 := by rcases hact_ab.2 with h' | h' <;> omega
                  have hndiv : b.val / 2 ^ sym ≠ base / 2 ^ sym := by
                    rw [hbase_div]; exact fun hd => hb_blk ⟨hb16, hd⟩
                  exact (hprops.2.2.2 ⟨b.val, hb16⟩).2 hndiv
                · simp [hb31]
              rw [hgb]; exact hinv.forb_disj a b hab
        have hres := hno_pl R' hR' ht' hinv' (stable gP gL R hb)
        have hgp_fix : gP ⟨p, hp_lt⟩ = ⟨p, hp_lt⟩ := hgP_act _ hp_act
        have hgl_map : gL ⟨l, hl_lt⟩ = ⟨base + j, by omega⟩ := by
          apply Fin.ext; dsimp [gL, gLf]
          simp only [show l < 31 by omega, ↓reduceDIte]
          have h1 := ((hprops.2.2.2 ⟨l, hl16⟩).1 hbase_div.symm).1
          rw [h1]
          exact xor16_self_cancel ⟨l, hl16⟩ ⟨base + j, hu16⟩
        dsimp [R'] at hres
        rw [hgp_fix, hgl_map] at hres
        exact hres
      have hfold : ∀ k ≤ sz, ∀ fP fL,
          StateInv n R adjP adjL fP fL →
          StateInv n R adjP adjL (forbBlockL n p base k fP fL).1
            (forbBlockL n p base k fP fL).2 := by
        intro k hk
        induction k with
        | zero => intro fP fL hi; exact hi
        | succ k ihk =>
          intro fP fL hi
          unfold forbBlockL
          exact ihk (by omega) _ _
            (stateInv_addForb hp_lt (by omega) hp_act (Or.inl (by omega))
              hi (hR_orbit k (by omega)))
      exact hfold sz le_rfl forbP forbL hinv
    · -- Symmetric case: 5 ≤ sym ≤ 8 (block on A-side)
      simp only [hs4, ↓reduceIte]
      unfold checkSym at hsym_ok
      simp only [hs0, hs4, hsym_le, ↓reduceIte] at hsym_ok
      set s := sym - 4
      have hp16 : p < 16 := by
        by_contra hge; simp [hge] at hsym_ok
      simp only [hp16, ↓reduceIte] at hsym_ok
      have hblk := checkBlockP_spec hsym_ok
      set sz := 1 <<< s
      set base := (p >>> s) <<< s
      have hsz_eq : sz = 2 ^ s := by dsimp [sz]; rw [Nat.shiftLeft_eq, one_mul]
      have hbase_eq : base = (p / 2 ^ s) * 2 ^ s := by
        dsimp [base]; rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      have hbase_div : base / 2 ^ s = p / 2 ^ s := by
        rw [hbase_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
      have hbase_le : base + sz ≤ 16 := by
        rw [hsz_eq, hbase_eq]
        rcases show s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 by omega with
          hs | hs | hs | hs <;> rw [hs] <;> omega
      have hR_orbit : ∀ (j : ℕ) (hj : j < sz),
          R ⟨base + j, lt_of_lt_of_le (Nat.add_lt_add_left hj base) (hbase_le.trans (by omega))⟩ ⟨l, hl_lt⟩ = false := by
        intro j hj
        have hu16 : base + j < 16 := lt_of_lt_of_le (Nat.add_lt_add_left hj base) hbase_le
        have hsame_div : p / 2 ^ s = (base + j) / 2 ^ s := by
          have hj0 : j / 2 ^ s = 0 := Nat.div_eq_of_lt (hsz_eq ▸ hj)
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
            Nat.mul_add_div (Nat.two_pow_pos s), hj0, Nat.add_zero]
        let sf : Fin 4 := ⟨s - 1, by omega⟩
        have hsv : sf.val + 1 = s := by dsimp [sf]; omega
        let m := p ^^^ (base + j)
        have hm_lt : m < 2 ^ s := by
          have := xor16_block_lt sf ⟨p, hp16⟩ ⟨base + j, hu16⟩
            (by simpa [hsv] using hsame_div)
          simpa [hsv, m] using this
        have hkm_lt : base + m < 16 := by rw [hsz_eq] at hbase_le; omega
        let kf : Fin 16 := ⟨base + m, hkm_lt⟩
        have hk_div : kf.val / 2 ^ s = p / 2 ^ s := by
          dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s),
            Nat.mul_add_div (Nat.two_pow_pos s),
            Nat.div_eq_of_lt hm_lt, Nat.add_zero]
        have hk_base : (kf.val / 2 ^ (sf.val + 1)) * 2 ^ (sf.val + 1) = base := by
          rw [hsv, hk_div, hbase_eq]
        have hk_m : kf.val % 2 ^ (sf.val + 1) = m := by
          rw [hsv]; dsimp [kf]
          rw [hbase_eq, Nat.mul_comm (p / 2 ^ s), Nat.mul_add_mod,
            Nat.mod_eq_of_lt hm_lt]
        have hprops := bxP_props sf kf
        have hte_eq := bxP_treeEdge sf kf
        dsimp only at hprops hte_eq
        rw [hk_base, hk_m, hsv] at hprops hte_eq
        let gPf : Fin n → Fin n := fun a =>
          if ha : a.val < 31 then
            ⟨bxPP s base m a.val, by have h1 : bxPP s base m a.val < 31 := (hprops.1 ⟨a.val, ha⟩).1; omega⟩
          else a
        let gLf : Fin n → Fin n := fun b =>
          if hb : b.val < 31 then
            ⟨bxPL s base m b.val, by have h1 : bxPL s base m b.val < 31 := (hprops.2.1 ⟨b.val, hb⟩).1; omega⟩
          else b
        have hgP_inv : ∀ a : Fin n, gPf (gPf a) = a := by
          intro a; apply Fin.ext; dsimp [gPf]
          by_cases ha : a.val < 31
          · have hlt := (hprops.1 ⟨a.val, ha⟩).1
            simp only [ha, ↓reduceDIte, hlt]
            exact (hprops.1 ⟨a.val, ha⟩).2
          · simp [ha]
        have hgL_inv : ∀ b : Fin n, gLf (gLf b) = b := by
          intro b; apply Fin.ext; dsimp [gLf]
          by_cases hb : b.val < 31
          · have hlt := (hprops.2.1 ⟨b.val, hb⟩).1
            simp only [hb, ↓reduceDIte, hlt]
            exact (hprops.2.1 ⟨b.val, hb⟩).2
          · simp [hb]
        let gP : Equiv.Perm (Fin n) := ⟨gPf, gPf, hgP_inv, hgP_inv⟩
        let gL : Equiv.Perm (Fin n) := ⟨gLf, gLf, hgL_inv, hgL_inv⟩
        let R' := fun a b => R (gP a) (gL b)
        have hR' : ValidInc n R' := hR.perm gP gL
        have hgL_act : ∀ b : Fin n, (b.val < 16 ∨ 31 ≤ b.val) → gL b = b := by
          intro b hb; apply Fin.ext; dsimp [gL, gLf]
          rcases hb with hb16 | hb31
          · simp only [show b.val < 31 by omega, ↓reduceDIte]
            exact hprops.2.2.1 ⟨b.val, hb16⟩
          · simp [show ¬ (b.val < 31) by omega]
        have ht' : HasTree n R' := by
          intro a b htab
          obtain ⟨ha31, hb31⟩ := treeIndices htab
          have hmem := (treeEdgesList_iff ⟨a.val, ha31⟩ ⟨b.val, hb31⟩).mpr htab
          apply ht (gP a) (gL b)
          dsimp [gP, gL, gPf, gLf]
          simp only [ha31, hb31, ↓reduceDIte]
          exact hte_eq (a.val, b.val) hmem
        have hinv' : StateInv n R' adjP adjL forbP forbL := by
          refine ⟨?_, hinv.adj_sym, hinv.tree_sub, ?_, hinv.forb_sym, hinv.forb_act⟩
          · intro a b hab
            by_cases hb_int : 16 ≤ b.val ∧ b.val < 31
            · exact ht' a b (internal_line_full hn1 hR ht hb_int.1 hb_int.2 (hinv.adj_sub a b hab))
            · by_cases ha_int : 16 ≤ a.val ∧ a.val < 31
              · exact ht' a b (internal_point_full hn1 hR ht ha_int.1 ha_int.2 (hinv.adj_sub a b hab))
              · by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
                · have ⟨hlo, hhi⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
                  have haj : a.val - base < sz := by rw [hsz_eq, hbase_eq]; exact hhi
                  have hae : base + (a.val - base) = a.val := by rw [hbase_eq]; omega
                  have hrow := (hblk (a.val - base) haj).1
                  rw [hae] at hrow
                  have hbit := hab
                  rw [hrow, singleBit, beq_iff_eq] at hbit
                  exact ht' a b (by unfold treeEdge; simp [ha_blk.1, hbit.symm])
                · have hgb : gL b = b := hgL_act b (by omega)
                  have hga : gP a = a := by
                    apply Fin.ext; dsimp [gP, gPf]
                    by_cases ha31 : a.val < 31
                    · simp only [ha31, ↓reduceDIte]
                      have ha16 : a.val < 16 := by omega
                      have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                        rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                      exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                    · simp [ha31]
                  dsimp [R']; rw [hga, hgb]; exact hinv.adj_sub a b hab
          · intro a b hab
            have hact_ab := hinv.forb_act a b hab
            have hgb : gL b = b := hgL_act b hact_ab.2
            dsimp [R']; rw [hgb]
            by_cases ha_blk : a.val < 16 ∧ a.val / 2 ^ s = p / 2 ^ s
            · have ha_bdiv : a.val / 2 ^ s = base / 2 ^ s := ha_blk.2.trans hbase_div.symm
              have h1 := (hprops.2.2.2 ⟨a.val, ha_blk.1⟩).1 ha_bdiv
              have hga_val : (gP a).val = bxPP s base m a.val := by
                dsimp [gP, gPf]; simp [show a.val < 31 by omega]
              have ⟨hlo1, hhi1⟩ := block_mem_bounds (Nat.two_pow_pos s) ha_blk.2
              have hga_div : (gP a).val / 2 ^ s = p / 2 ^ s := by
                rw [hga_val, h1.2.2, hbase_div]
              have ⟨hlo2, hhi2⟩ := block_mem_bounds (Nat.two_pow_pos s) hga_div
              have hf1 := (hblk (a.val - base) (by rw [hsz_eq, hbase_eq]; exact hhi1)).2
              have hf2 := (hblk ((gP a).val - base) (by rw [hsz_eq, hbase_eq]; exact hhi2)).2
              rw [show base + (a.val - base) = a.val by rw [hbase_eq]; omega] at hf1
              rw [show base + ((gP a).val - base) = (gP a).val by rw [hbase_eq]; omega] at hf2
              have hfpb : (rowMask n forbP a.val).testBit b.val = true := hab
              rw [hf1, ← hf2] at hfpb
              exact hinv.forb_disj (gP a) b hfpb
            · have hga : gP a = a := by
                apply Fin.ext; dsimp [gP, gPf]
                by_cases ha31 : a.val < 31
                · simp only [ha31, ↓reduceDIte]
                  have ha16 : a.val < 16 := by rcases hact_ab.1 with h' | h' <;> omega
                  have hndiv : a.val / 2 ^ s ≠ base / 2 ^ s := by
                    rw [hbase_div]; exact fun hd => ha_blk ⟨ha16, hd⟩
                  exact (hprops.2.2.2 ⟨a.val, ha16⟩).2 hndiv
                · simp [ha31]
              rw [hga]; exact hinv.forb_disj a b hab
        have hres := hno_pl R' hR' ht' hinv' (stable gP gL R hb)
        have hgl_fix : gL ⟨l, hl_lt⟩ = ⟨l, hl_lt⟩ := hgL_act _ hl_act
        have hgp_map : gP ⟨p, hp_lt⟩ = ⟨base + j, by omega⟩ := by
          apply Fin.ext; dsimp [gP, gPf]
          simp only [show p < 31 by omega, ↓reduceDIte]
          have h1 := ((hprops.2.2.2 ⟨p, hp16⟩).1 hbase_div.symm).1
          rw [h1]
          exact xor16_self_cancel ⟨p, hp16⟩ ⟨base + j, hu16⟩
        dsimp [R'] at hres
        rw [hgp_map, hgl_fix] at hres
        exact hres
      have hfold : ∀ k ≤ sz, ∀ fP fL,
          StateInv n R adjP adjL fP fL →
          StateInv n R adjP adjL (forbBlockP n l base k fP fL).1
            (forbBlockP n l base k fP fL).2 := by
        intro k hk
        induction k with
        | zero => intro fP fL hi; exact hi
        | succ k ihk =>
          intro fP fL hi
          unfold forbBlockP
          exact ihk (by omega) _ _
            (stateInv_addForb (by omega) hl_lt (Or.inl (by omega)) hl_act
              hi (hR_orbit k (by omega)))
      exact hfold sz le_rfl forbP forbL hinv

abbrev Lab := Fin 35
abbrev Models := Fin 3 → Vector Lab 35

structure ModelWitness where
  model : Fin 3
  flip : Bool
  p : Lab → Lab
  invP : Lab → Lab
  l : Lab → Lab
  invL : Lab → Lab

inductive Cert where
  | deadPoint (x : Lab)
  | deadLine (x : Lab)
  | split (p l : Lab) (yes no : Cert)
  | symSplit (p l : Lab) (s : Fin 9) (yes no : Cert)
  | model (w : ModelWitness)

def known (adj : ℕ) (x z : Lab) : Bool := (rowMask 35 adj x.val).testBit z.val

def check (b c : Models) : Cert → ℕ → ℕ → ℕ → ℕ → Bool
  | .deadPoint x, ap, al, fp, _ => checkDeadSide 35 ap al fp x.val
  | .deadLine x, ap, al, _, fl => checkDeadSide 35 al ap fl x.val
  | .model w, ap, _, _, _ =>
      decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL)
  | .split p l yes no, ap, al, fp, fl =>
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)
  | .symSplit p l s yes no, ap, al, fp, fl =>
      let f := applyForbOrbit 35 fp fl p l s
      decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) &&
      checkSym 35 ap al fp fl p l s &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al f.1 f.2

theorem supports_mono {b c : Models} {S R : Lab → Lab → Bool}
    (sub : ∀ x l, S x l = true → R x l = true) (h : Supports b c S) : Supports b c R := by
  obtain ⟨t, flip, p, l, hs⟩ := h
  refine ⟨t, flip, p, l, ?_⟩
  intro x y eq
  cases flip <;> exact sub _ _ (hs x y eq)

set_option maxHeartbeats 0 in
private theorem check_sound {b c : Models} (cert : Cert) :
    ∀ {ap al fp fl : ℕ} {R : Lab → Lab → Bool},
      ValidInc 35 R → HasTree 35 R → StateInv 35 R ap al fp fl →
      check b c cert ap al fp fl = true → Supports b c R := by
  induction cert with
  | deadPoint x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv
      (fun p l hl1 hl2 hinc => inv.tree_sub p l (internal_line_full (by decide) hv ht hl1 hl2 hinc))
      (fun p l1 l2 hp hl1 hl2 hs h1 h2 => half_bound_L (by decide) hv ht hp hl1 hl2 hs h1 h2)
      inv.adj_sub inv.adj_sym inv.forb_disj ok).elim
  | deadLine x =>
    intro ap al fp fl R hv ht inv ok
    exact (checkDeadSide_sound (by decide) (by decide) hv.transpose
      (fun l p hp1 hp2 he => (inv.adj_sym p l).symm.trans
        (inv.tree_sub p l (internal_point_full (by decide) hv ht hp1 hp2 he)))
      (fun l p1 p2 hl hp1 hp2 hs h1 h2 => half_bound_P (by decide) hv ht hl hp1 hp2 hs h1 h2)
      (fun z x he => inv.adj_sub x z ((inv.adj_sym x z).trans he))
      (fun z x => (inv.adj_sym x z).symm)
      (fun z x he => inv.forb_disj x z ((inv.forb_sym x z).trans he)) ok).elim
  | model w =>
    intro ap al fp fl R hv ht inv ok
    change decide (CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL) = true at ok
    have positive : CageWitness.Checks b c (known ap) w.model w.flip w.p w.invP w.l w.invL :=
      of_decide_eq_true ok
    exact supports_mono (S := known ap) inv.adj_sub
      (CageWitness.sound b c (known ap) w.model w.flip w.p w.invP w.l w.invL positive)
  | split p l yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    change (decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (setBit2 35 fp p l) (setBit2 35 fl l p)) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨hp, hl⟩, hy⟩, hn⟩ := ok
    cases edge : R p l with
    | false => exact ihn hv ht (stateInv_addForb p.isLt l.isLt hp hl inv edge) hn
    | true => exact ihy hv ht (stateInv_addEdge p.isLt l.isLt inv edge) hy
  | symSplit p l s yes no ihy ihn =>
    intro ap al fp fl R hv ht inv ok
    by_contra hbad
    change ((decide ((p.val < 16 ∨ 31 ≤ p.val) ∧ (l.val < 16 ∨ 31 ≤ l.val)) && checkSym 35 ap al fp fl p l s) &&
      check b c yes (setBit2 35 ap p l) (setBit2 35 al l p) fp fl &&
      check b c no ap al (applyForbOrbit 35 fp fl p l s).1 (applyForbOrbit 35 fp fl p l s).2) = true at ok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hp, hl⟩, symOK⟩, hy⟩, hn⟩ := ok
    have stable : ∀ (σ τ : Equiv.Perm Lab) (S : Lab → Lab → Bool),
        (¬ Supports b c S) → ¬ Supports b c (fun x z => S (σ x) (τ z)) :=
      fun σ τ S hS hs => hS (supports_of_relabel σ τ hs)
    have orbit := orbit_forbidden (by decide) stable p.isLt l.isLt hp hl
      (by omega : s.val ≤ 8) symOK hv ht inv hbad (by
        intro S hs hst si hno
        cases edge : S p l with
        | false => rfl
        | true => exact (hno (ihy hs hst (stateInv_addEdge p.isLt l.isLt si edge) hy)).elim)
    exact hbad (ihn hv ht orbit hn)

def checkFrom (b c : Models) (cert : Cert) (edges absent : List (ℕ × ℕ)) : Bool :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  check b c cert a.1 a.2 f.1 f.2

theorem checkFrom_sound {b c : Models} {cert : Cert} {R : Lab → Lab → Bool}
    (hv : ValidInc 35 R) (ht : HasTree 35 R) (edges absent : List (ℕ × ℕ))
    (he : ∀ e ∈ edges, ∃ (hp : e.1 < 35) (hl : e.2 < 35), R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = true)
    (hf : ∀ e ∈ absent, ∃ (hp : e.1 < 35) (hl : e.2 < 35),
      (e.1 < 16 ∨ 31 ≤ e.1) ∧ (e.2 < 16 ∨ 31 ≤ e.2) ∧ R ⟨e.1,hp⟩ ⟨e.2,hl⟩ = false)
    (ok : checkFrom b c cert edges absent = true) : Supports b c R :=
  check_sound cert hv ht (mkStateInv (by decide) ht edges absent he hf) ok

end Cage70.Checker

/-! Row-major encoding of a four-by-four residual block. The seeds contain all
sixteen required positive or negative incidences. The support conclusion is
transportable to the original labels by the normalizer. -/
namespace Cage70.Checker
open Erdos64Cage35

def maskBit (mask : ℕ) (i j : Fin 4) : Bool := mask.testBit (4*i.val + j.val)

def allPairs : List (Fin 4 × Fin 4) :=
  (List.finRange 4).flatMap (fun i => (List.finRange 4).map fun j => (i,j))

def tailPair (ij : Fin 4 × Fin 4) : ℕ × ℕ := (31 + ij.1.val, 31 + ij.2.val)

def seed (mask : ℕ) (present : Bool) : List (ℕ × ℕ) :=
  ((allPairs.filter (fun ij => maskBit mask ij.1 ij.2 == present)).map tailPair)

theorem classify_mask {R : Lab → Lab → Bool} {b c : Models} (mask : ℕ)
    (h : ValidInc 35 R) (ht : HasTree 35 R)
    (hm : tailBlock R = maskBit mask) (cert : Cert)
    (ok : checkFrom b c cert (seed mask true) (seed mask false) = true) : Supports b c R := by
  have edge (i j : Fin 4) : R (excessIndex i) (excessIndex j) = maskBit mask i j :=
    congrFun (congrFun hm i) j
  apply checkFrom_sound h ht (seed mask true) (seed mask false) _ _ ok
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = true := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt, (edge i j).trans ev⟩
  · intro e he
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := List.mem_map.mp he
    have hb := (List.mem_filter.mp hij).2
    have ev : maskBit mask i j = false := by simpa using hb
    exact ⟨(excessIndex i).isLt, (excessIndex j).isLt,
      Or.inr (by change 31 ≤ 31 + i.val; omega),
      Or.inr (by change 31 ≤ 31 + j.val; omega), (edge i j).trans ev⟩

end Cage70.Checker

namespace Cage70.Checker
open Erdos64Cage35 Erdos64Cage35.TailCatalogue
open CageWitness.Examples

/-- A certificate for each of the 22 root masks suffices for the exact registered target. -/
theorem target_of_certificates (cert : Fin 22 → Cert)
    (checked : ∀ k, checkFrom b c (cert k) (seed (rep k) true) (seed (rep k) false) = true) :
    OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  intro R rows cols pair sq _columns
  have h : ValidInc 35 R := ⟨rows, cols, pair, sq⟩
  obtain ⟨σ, τ, k, hs, ht, hm⟩ := normalizeInCatalogue h
  exact supports_of_relabel σ τ (classify_mask (rep k) hs ht hm (cert k) (checked k))

end Cage70.Checker

namespace Cage70.Checker

/-- Low-first, 16 bits per preorder token. A reference is an ordinary Cert
and is checked in the caller's concrete adjacency and exclusion state. -/
def decodeCert (witness : Nat → ModelWitness) (refCert : Nat → Cert) :
    Nat → Nat → Cert × Nat
  | 0, data => (.deadPoint 0, data)
  | depth + 1, data =>
    let tok := data % 65536
    let rest := data >>> 16
    if tok < 35 then
      (.deadPoint (Fin.ofNat 35 tok), rest)
    else if tok < 70 then
      (.deadLine (Fin.ofNat 35 (tok - 35)), rest)
    else if 49152 ≤ tok then
      (refCert (tok - 49152), rest)
    else if 32768 ≤ tok then
      (.model (witness (tok - 32768)), rest)
    else
      let v := tok - 70
      let p := Fin.ofNat 35 (v / 35 % 35)
      let l := Fin.ofNat 35 (v % 35)
      let s := Fin.ofNat 9 (v / 1225)
      let (yes, tail) := decodeCert witness refCert depth rest
      let (no, done_) := decodeCert witness refCert depth tail
      (if s = 0 then .split p l yes no else .symSplit p l s yes no, done_)

def noRef (_ : Nat) : Cert := .deadPoint 0

def defaultWitness : ModelWitness :=
  ⟨0, false, id, id, id, id⟩

def packedMap (word : Nat) (i : Lab) : Lab :=
  Fin.ofNat 35 ((word >>> (6 * i.val)) % 64)

def indexedWitness (t : Fin 3) (flip : Bool) (p ip l il : Nat) : ModelWitness :=
  ⟨t, flip, packedMap p, packedMap ip, packedMap l, packedMap il⟩

structure InputState where
  adjP : Nat
  adjL : Nat
  forbP : Nat
  forbL : Nat

def checkSeed (b c : Models) (cert : Cert) (s : InputState) : Bool :=
  check b c cert s.adjP s.adjL s.forbP s.forbL

end Cage70.Checker

namespace Cage70.Checker
/-! The deterministic strategy produces an ordinary Cert. Its choices do not
enter the soundness proof; the ordinary semantic checker checks the result. -/
namespace Program

private def actVert (i : ℕ) : ℕ := if i < 16 then i else i + 15
private def rowMask (n mat u : ℕ) : ℕ := (mat >>> (n * u)) % (2 ^ n)
private def setBit2 (n mat u v : ℕ) : ℕ := mat ||| (1 <<< (n * u + v))
private def bitDiff (a b : ℕ) : ℕ := a &&& (a ^^^ b)

/-- O(1) lowest-set-bit index for `0 < bits < 2^36` via mod-37 lookup table (`ord_37(2) = 36`). -/
private def ctzTable37 : ℕ :=
  0x124c850524e56218c29d3df5998d11c43612dc79840381b5c2681000

private def ctz34 (bits : ℕ) : ℕ :=
  let p := bits - (bits &&& (bits - 1))
  (ctzTable37 >>> (6 * (p % 37))) % 64

private def popLe3 (b : ℕ) : ℕ :=
  if b = 0 then 0 else
    let b1 := b &&& (b - 1)
    if b1 = 0 then 1 else
      let b2 := b1 &&& (b1 - 1)
      if b2 = 0 then 2 else 3

private def stepMask (n mat : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, bits =>
    if bits = 0 then 0
    else
      let u := ctz34 bits
      let rest := stepMask n mat fuel (bits &&& (bits - 1))
      if u < n then
        if bits.testBit u then rowMask n mat u ||| rest
        else rest
      else rest

private def distForb (n mat1 mat2 v : ℕ) : ℕ :=
  let s1 := rowMask n mat1 v
  let v0 := 1 <<< v
  let s2 := bitDiff (stepMask n mat2 n s1) v0
  let s3 := bitDiff (stepMask n mat1 n s2) s1
  let s4 := bitDiff (stepMask n mat2 n s3) (s2 ||| v0)
  let s5 := bitDiff (stepMask n mat1 n s4) (s1 ||| s3)
  let s6 := bitDiff (stepMask n mat2 n s5) (s2 ||| s4 ||| v0)
  let s7 := stepMask n mat1 n s6
  s1 ||| s3 ||| s5 ||| s7

private def buildCand (n mat2 bad : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    let rest := buildCand n mat2 bad i
    let u := actVert i
    if bad.testBit u then rest
    else if popLe3 (rowMask n mat2 u) < 3 then rest ||| (1 <<< u)
    else rest

private def checkDeadSide (n mat1 mat2 forb1 v : ℕ) : Bool :=
  if v < n then
    if v < 16 ∨ 31 ≤ v then
      let rv := rowMask n mat1 v
      let dv := popLe3 rv
      let bad := rv ||| rowMask n forb1 v ||| distForb n mat1 mat2 v
      let cand := buildCand n mat2 bad (n - 15)
      let m0 := if (cand &&& 255) = 0 then 0 else 1
      let m1 := if (cand &&& 65280) = 0 then 0 else 1
      let mE := popLe3 (cand >>> 31)
      decide (dv + m0 + m1 + mE < 3)
    else false
  else false

private def checkBlockL (n adjL forbL f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjL u == (1 <<< (23 + u / 2))) &&
    (rowMask n forbL u == f0) &&
    checkBlockL n adjL forbL f0 base j

private def checkBlockP (n adjP forbP f0 base : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    let u := base + j
    (rowMask n adjP u == (1 <<< (16 + u / 2))) &&
    (rowMask n forbP u == f0) &&
    checkBlockP n adjP forbP f0 base j

private def checkSym (n adjP adjL forbP forbL p l sym : ℕ) : Bool :=
  if sym = 0 then true
  else if sym ≤ 4 then
    if l < 16 then
      let sz := 1 <<< sym
      let base := (l >>> sym) <<< sym
      checkBlockL n adjL forbL (rowMask n forbL l) base sz
    else false
  else if sym ≤ 8 then
    let s := sym - 4
    if p < 16 then
      let sz := 1 <<< s
      let base := (p >>> s) <<< s
      checkBlockP n adjP forbP (rowMask n forbP p) base sz
    else false
  else false

private def forbBlockL (n p base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockL n p base j (setBit2 n fP p u) (setBit2 n fL u p)

private def forbBlockP (n l base : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, fP, fL => (fP, fL)
  | j + 1, fP, fL =>
    let u := base + j
    forbBlockP n l base j (setBit2 n fP u l) (setBit2 n fL l u)

private def applyForbOrbit (n forbP forbL p l sym : ℕ) : ℕ × ℕ :=
  if sym = 0 then (setBit2 n forbP p l, setBit2 n forbL l p)
  else if sym ≤ 4 then
    let sz := 1 <<< sym
    let base := (l >>> sym) <<< sym
    forbBlockL n p base sz forbP forbL
  else
    let s := sym - 4
    let sz := 1 <<< s
    let base := (p >>> s) <<< s
    forbBlockP n l base sz forbP forbL


private def treeEdgesList : List (ℕ × ℕ) :=
  [(20, 26), (20, 24), (20, 25), (16, 24), (17, 24), (18, 25), (19, 25),
   (16, 16), (16, 17), (17, 18), (17, 19), (18, 20), (18, 21), (19, 22), (19, 23),
   (0, 16), (1, 16), (2, 17), (3, 17), (4, 18), (5, 18), (6, 19), (7, 19),
   (8, 20), (9, 20), (10, 21), (11, 21), (12, 22), (13, 22), (14, 23), (15, 23),
   (21, 26), (22, 26), (21, 27), (21, 28), (22, 29), (22, 30),
   (23, 27), (24, 27), (25, 28), (26, 28), (27, 29), (28, 29), (29, 30), (30, 30),
   (23, 0), (23, 1), (24, 2), (24, 3), (25, 4), (25, 5), (26, 6), (26, 7),
   (27, 8), (27, 9), (28, 10), (28, 11), (29, 12), (29, 13), (30, 14), (30, 15)]

private def addEdgeList (n : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], aP, aL => (aP, aL)
  | (p, l) :: rest, aP, aL => addEdgeList n rest (setBit2 n aP p l) (setBit2 n aL l p)



private def active35 : List Nat := (List.range 16) ++ [31, 32, 33, 34]

private def count20 : Nat → Nat → Nat
  | 0, _ => 0
  | fuel+1, v => if v = 0 then 0 else 1 + count20 fuel (v &&& (v-1))

private def roomMask (mat : Nat) : Nat :=
  active35.foldl (fun r v => if popLe3 (rowMask 35 mat v) < 3 then r ||| (1 <<< v) else r) 0

private def selectDomain (cand deficit : Nat) : Nat × Nat :=
  let left := cand &&& 255
  let right := cand &&& 65280
  let tail := cand >>> 31
  let cap := (if left = 0 then 0 else 1) + (if right = 0 then 0 else 1) + popLe3 tail
  if cap = deficit then
    let d := if left ≠ 0 ∧ count20 20 left < count20 20 cand then left else cand
    let d := if right ≠ 0 ∧ count20 20 right < count20 20 d then right else d
    (cap, if tail = 0 then d else 1 <<< (31 + ctz34 tail))
  else (cap,cand)

private inductive Choice where
  | model
  | dead (side : Bool) (v : Nat)
  | edge (rate p l : Nat)

private def consider (side : Bool) (a b f room : Nat) (old : Choice) (v : Nat) : Choice :=
  match old with
  | .dead side' v' => .dead side' v'
  | _ =>
    let row := rowMask 35 a v
    let degree := popLe3 row
    if degree = 3 then old else
    let cand := bitDiff room (rowMask 35 f v ||| distForb 35 a b v)
    let deficit := 3 - degree
    let (cap,dom) := selectDomain cand deficit
    if cap < deficit then .dead side v else
    let rate := (if v < 31 then 1000000 else 0) + 1000 * count20 20 dom + (if v < 31 then 100 else 0) + v
    let i := ctz34 dom
    let edge := Choice.edge rate (if side then i else v) (if side then v else i)
    match old with
    | .edge oldRate _ _ => if rate < oldRate then edge else old
    | .model => edge
    | .dead side' v' => .dead side' v'

private def choose (ap al fp fl : Nat) : Choice :=
  let pRoom := roomMask ap
  let lRoom := roomMask al
  let r := active35.foldl (consider false ap al fp lRoom) .model
  active35.foldl (consider true al ap fl pRoom) r

private def blockLevel (point : Bool) (ap al fp fl p l : Nat) : Nat :=
  let codes := [4,3,2,1]
  (codes.find? (fun d => checkSym 35 ap al fp fl p l (if point then d+4 else d))).getD 0

private def chooseSym (ap al fp fl p l : Nat) : Nat :=
  let sp := blockLevel true ap al fp fl p l
  let sl := blockLevel false ap al fp fl p l
  if sp > sl then sp+4 else sl

def build (modelAt : Nat → ModelWitness) : Nat → Nat → Nat → Nat → Nat → Cert
  | 0, _, _, _, _ => .deadPoint 0
  | fuel+1, ap, al, fp, fl =>
    match choose ap al fp fl with
    | .dead side v =>
      if side then .deadLine (Fin.ofNat 35 v) else .deadPoint (Fin.ofNat 35 v)
    | .model => .model (modelAt ap)
    | .edge _ p l =>
      let sym := chooseSym ap al fp fl p l
      let yes := build modelAt fuel (setBit2 35 ap p l) (setBit2 35 al l p) fp fl
      let f := applyForbOrbit 35 fp fl p l sym
      let no := build modelAt fuel ap al f.1 f.2
      let p := Fin.ofNat 35 p
      let l := Fin.ofNat 35 l
      if sym = 0 then .split p l yes no else .symSplit p l (Fin.ofNat 9 sym) yes no

def fromSeed (modelAt : Nat → ModelWitness) (fuel : Nat) (edges absent : List (Nat × Nat)) : Cert :=
  let a := addEdgeList 35 (treeEdgesList ++ edges) 0 0
  let f := addEdgeList 35 absent 0 0
  build modelAt fuel a.1 a.2 f.1 f.2

end Program

open Erdos64Cage35.TailCatalogue CageWitness.Examples


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket0 : Nat → ModelWitness
  | 88709152 => indexedWitness 1 false 0x1f86280920b28e3cd31b71e7576196830800451061d24d6550454 0x2085f8944d558f4114840c014604265a61771b79d1c828938d2cc 0x831f0542c95571421dd28f3406c418e8108928434d959e71161a 0xb24d8045834401816856de1ca08c50e4e17557225cf6502187d2
  | 1357003584 => indexedWitness 2 false 0x2285f80718510100309b71e75969760d30e3cb288251416553494 0x2285f8144d559148f4040c00811852cc38d2891c879d71b617699 0x1f80884a4c74843c644974e3057000c15a20952d435841e6d765a 0xc7e18845510c004608d28875b5c56541d325e5a071849a3cb390
  | 2624241088 => indexedWitness 1 false 0x1d89715655044a2c920165c81e0df19b0181e110269448f38d313 0x2129341289438754c81e7460056dc10308165a6172cf7c944858d 0xc05b39a7106152021c414b85e3c04dd7c336049119950a889597 0x34ca35239d81e19b0016853c921c45f2e25040995c7556318850
  | 2844890400 => indexedWitness 2 true 0x2284a8086c770534674b48c3844410c061f09925a3d6793417554 0x2285f3055db74828d0860401154431d36545a025e7186923cb40e 0x1f82284920b28f38d3155165d24d04430800451061dd79961b71a 0x207e18851810801034d45954523d069961771b79d1c828938d2cc
  | 3326552352 => indexedWitness 2 false 0x227e085761a65d79c6cf38d30a2c82400420c4147195593490454 0x227e08596985dc6dd7851801030425955134523d020724a2cc34e 0xe20c1016c770d3cb7465e280056125f4021522930da796511619 0x144133855db74600154444320a08d6626a06093e17162df1cc792
  | 3364912672 => indexedWitness 1 true 0x31e260800224a79971004419755d6c580f7cc85a3522d158e4d4 0x2024d2d94173c861f4834400461163021ca15a6de85339489c55d 0x8c0c17c62623852914124db71e74f84420d8072d4558697599 0x1a3497503d14830040811464d45953992a01d76cb21c60c7e17a2
  | 3598088960 => indexedWitness 0 true 0x217c02453476435c161008418849338c70a3dd80b89a55151b796 0x788984128d0866d76401434111162cf74e20c7d2713794695620 0x2089f8461c51000430904524d45565cb28920d30f39c6d865d79a 0x217e28010861400c43d04524d455620728938d30b75e71b61765a
  | 3601285152 => indexedWitness 2 false 0x2189f80d30f38b28921b71e7596976010020c7184153496550454 0x2189f8144d559148f4040c018504271b79d6996172891c82cc38d 0x207c884a5875c43c650974e3057000c14220932d235955e6d161a 0xc7e28445510c01816dd15728808d6541d325e5a071849a3cb390
  | 3792540864 => indexedWitness 2 false 0x1f8a180d30f38b28921c6de7596976010020c7184153496550454 0x2181f8944d655148f4040c018504271b79d6996172891c82cc38d 0x227ca8485875c43c650b74e3057010c042009325235955e6d161a 0x227cc8445510c01816dd15728808d6541d35a025e71849a3cb40e
  | 3933903968 => indexedWitness 1 false 0x208627c920b28e3cd3185da65b71d7830800451071924d5590454 0x208627cf4114944d654310014604265a61771b79d20728938d2cc 0x211f21404355734a3db00714974c38681085288b4d959c79161a 0x92cd8034445801816856de1ca08c5cf65021849f50e4e1722755
  | 4042647328 => indexedWitness 0 false 0x227e180c34f38a2c921d79c6d7619681003087185113496550454 0x2281f8555944cf4114840c018504271b75e65a61728920730b38d 0x1f88c04b1495cf54d51e38a2006dc1c440219384381665d691498 0x212478961104431406c665728108d6956207947133cb74e20c7d2
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket1 : Nat → ModelWitness
  | 195686945 => indexedWitness 2 false 0x420628980d08b84f01c6de7524d140588e0c77cc0596965185d5 0xd65d2544d654518204400345240f60c70869f7a12a03a22db1d7 0x207cb8891161553971ca74f3546534120a144020131c19e6036da 0x1f32284454604044361c69240e2cf5194c78167895c56dd08d20a
  | 717348993 => indexedWitness 2 false 0x1b38c2a25de2e070969f20f62174d6461c4153496543080051510 0x1e49a59c4598973d37481c12890805214206df61534e2cc1850c4 0x1d1a154801e3e02cd1ce8970df3167094c115951a6d1282112610 0x1581a49c88f1c82815107c93421806d661164539e5e12c34c431d
  | 1274682177 => indexedWitness 1 true 0x805029445b59838210718d8522c07537c326279c1555cc80f699 0xa4c33493c870101a15b19e39276009950445f2e25951d7318850 0x148903d961d7820c10094d68152e131721135f38a49a6c510719c 0x2141329b70014679d3944a25473207c92cf44858d08110365a617
  | 1526206785 => indexedWitness 1 true 0x93e16042881467997122cc39755d6cd8817c281a0d11d3580414 0xd8092d94173c861f48344011618185339455d89c15a6de1ca302 0xcc0818072623c52945565db71e74e7c420d8462d24d9690458 0x1a25d3503d14831004d455614604264e2a01d76cb70860c85f7a2
  | 1593698945 => indexedWitness 1 false 0x2181f89761a65b71e7400430861c414c34e3c824b295590453494 0x1f8a18185d969c6dd7851800810c42cc34e20724a4523d0513556 0x208427db0c771d2cf35028e2404e214131721410655a791496658 0x108627c569b7860403021ca4431166145cd6554cb7083c9760392
  | 1673416097 => indexedWitness 2 true 0xa3081024064492cf4c771f8437a236064015739805449b75a556 0x104ce5110d51023482800465c56dd6093e16626a059c2df49e1cc 0x2189f81141349455758b28824e3cc3441461c004309865d79c6da 0x2189f80310204014661765a71b79d4523d05954d42cc34e20724a
  | 1888313793 => indexedWitness 2 false 0x228217dd79c6d761a6461c41420c004824b28c34e3d65514124d4 0x228217dd79c6d85d96861400421031c824a30b34e5564d44523d0 0x210120d78a7400c670b4e188c46015f50e2561d73da6d2415658 0x1351039d6d714604020a08d5444431cc79259c2df2583e166281a
  | 2204704193 => indexedWitness 1 false 0x41c81858823612813976196914124cb7c03098033de75551b716 0x1d6893461410935155801033d04911d76cb3992a085f7a221c60c 0x11df4ce0803cc5505db0c419261458588980a8512de35c64875a 0xd24b8060445800d15cf6507d22186de15a1ca30285339455d89c
  | 2428048929 => indexedWitness 1 false 0xa24420b80e02118d09761a6524d14077cc04588f0dd79551b716 0x969d3451810944d558010345240f21c60c7a285f3992a01d72db 0x116150c08034e4d645b0c611565240788980a7d72de3dc60875a 0xd80b24604458044321849f6505cf15a6de1ca30239485355d89c
  | 2548106913 => indexedWitness 1 false 0x1f8a18051071820c101761a65b71d78920a2cd30f3914155924d4 0x2181f88f4114944d55831000421852072892cc38d71b79d65a617 0x1202520c14d134a39b08614874c3c77d589684b5d841c79465a 0xb2603434445800461ca3026de6853d76502187d23944e1755722
  | 2793932481 => indexedWitness 0 false 0x2281f84e3cd30a2c921b71e757619681003085107193496550454 0x227e18144d558f4114840c018504275e71b65a61720728930b38d 0x1f84804f14d58b54951d28e3006dc1c440219280389765e6914d8 0x784988459044314019b65704a08d7947136956203cb74e20c7d2
  | 3335456545 => indexedWitness 1 false 0x82c42897ce06218d09c6dd7924d140780c00584f0d7616519695 0x1a24d75351654108518400345240f21c60c85f7a23992a01d76cb 0xb3e254020a0424d645d24c39465240d8457c68171db0de60471a 0x203492c45811804432187d26505cf85339489c55d1ca30215a6de
  | 3431600737 => indexedWitness 1 false 0x1989b15559044a2c920175881a0df19701c1e110279448f38d313 0x2129340754c81289439d7860056dc10308165a6172cf7c944858d 0x425d19a79061500a3cc34385c1c84db7cb160491399502881597 0x34ca35d81239e19b0016853c921c5c755631885045f2e2504099
  | 3596208673 => indexedWitness 1 true 0x50e070c18434e69d6111c009b5995c184b7c889e2533d054a494 0x93602c861f4994173d10c018158415a6de3021ca55d89c853394 0x82842c984f0621cd0924d045d79c6c680c0057ce0d65d8695519 0x1a74d2514903c30041460815564d470860c7e17a264e2a01d76cb
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket2 : Nat → ModelWitness
  | 94530978 => indexedWitness 1 false 0x41881c58833612c13996976114124ca8003097c23de75551c6d6 0x1d68d2461420555935001033d04911d76cb64e2a07e17a270860c 0x50df4ce1843cc5505dc1c009261458184b80889125e35b64a75a 0x934b8060561000d15cf6507d22186de15a3021ca55d89c853394
  | 206042146 => indexedWitness 1 true 0x2181d89679755228e3412cf21b0df69c3062446581544c0087450 0x1f8a141d80e48f24871e6c615a0405185cd5592d308c1ca443584 0x87cc11d79b71455758038a8490e218b04d1e01423da650453498 0x104ca85d79b70614061765a0810c41d53203944a22cf25f448356
  | 285888354 => indexedWitness 0 true 0x600b7a14df0e22201d83493dd59445229c40e09b10c697541159 0x1a79871f48c2050161110d074e3cb4ca54680d5195e20476c90a1 0xf30d3a058845f50a4c20c101e75961588b4178494861db68415c 0xd25e69244010340f29d3995c76cb89f82131821c146042556513
  | 565554146 => indexedWitness 1 true 0x402021c1c56dd34b3d118204948c3838998577ca6167904da554 0xd2e024569e6c23072860400d15845cf65060849f7557223944e1 0x207e188b28920c34f3924d14145565c71841410020dd79865c6da 0x1f8228451820400c43d045255651361765a79d71b38d2cc1c8289
  | 605106850 => indexedWitness 1 true 0x832105e2c975c1421d228f34040418e7d88998036966d3457554 0xb80935e6da14728c0860401160d150e4e17557225cf6502187d2 0x1f8a084f38d30a2c92145575904524c10020c51061de75961b71a 0x217e08861410801035135563d045279d71b65a6171c82892cc38d
  | 629725730 => indexedWitness 1 false 0x208627c10030861c51185da65b71d78b28824d30f3904555924d4 0x208627cf4114944d654310004214620728938d2cc65a61771b79d 0x211f21004345334b3db00714974c38681485688a5d849c79565a 0x92cd8034445800461ca08c6856de5cf65060849f50e4e1722755
  | 657025154 => indexedWitness 1 false 0x217e280920b28c34f39a6585db71d7830800451061d24d5590454 0x2089f84f4114965544c310014604261765a71b79d1c828938d2cc 0x601f21414755634a3dc10304974c38289081284b4d95db79161a 0xd24b80345610018115a6de1ca08c5cf65021849f72275550e4e1
  | 1020178050 => indexedWitness 1 false 0x1b8973d65524c20c100969d81c2e131e21835f38a654405107191 0x2141328e5128951cc81e7466dc0057c92cf44858d08110365a617 0x805b29a71465138210718d85d2c059e7c32625d515840c80f4d2 0xa4c334e49d81e6c624f21c04068509950445f2e25951d7318850
  | 1052734946 => indexedWitness 0 true 0x2188e04b1895cd68f65330a20041114774311b7c281855251e716 0x218872423412995c66c014358441162069579471339d3cb3087d2 0x207e18820c10061c511759551045348d30f38920b29b71961e75a 0x1f82284204518010359551340f45230b38d20728965a61775e71b
  | 1085571362 => indexedWitness 0 false 0x227e084e3cd30a2c921d79c6d7619681003085107193496550454 0x227e08555944cf4114840c018504275e71b65a61720728930b38d 0x1f88c04b14958f54d51e38a2006dc1c440219280385765d6914d8 0x211c989611044314019b65704a08d6956207947133cb74e20c7d2
  | 1276469122 => indexedWitness 1 true 0x77560555066420dc4d142229785e35839b7c800b49a3c5320244 0x144422d08583066ce4a079d5c759514d3c321304a89c10065a7c9 0x31e41b68512244b5d360334128e58285d20f7d565c192809507 0x1a34326030679d1d55cf20158465f2904e161108b00571b50e4a2
  | 1472608002 => indexedWitness 2 true 0xe20c10140644d3ca4876a280062125f6c215d2de0d44d95dc595 0x144133882823551110c10061576dd6626a02583e159c2df1cc792 0x227e08504534965d55071851020c004824b28c34f39865c6dd79a 0x227e08410840c014665a61771b75e20724a30b34e5955134523d0
  | 1491000162 => indexedWitness 0 true 0xa30776241f3e11202d80450de59449119c4c239b20065754d25a 0x1e6987127cc2001561110d02cf39d6c90a15e204780d5194ca546 0xc38f35f4085e048a5420c101e75865388b59184950415b68719c 0xd25a7924401033d06cb5c739929d8217e231821c081146556513
  | 1905137442 => indexedWitness 1 true 0xc22215a3cd6580460d338a24444008b7dc85d8077955d241b594 0x202c934728c09e6da1411805844437557223944e12187d25cf650 0x2089f8471851020c10165d55124d044920b28d30f39c6d961d79a 0x217e28010861401035565134523d020728930b38d79d71b65a617
  | 1907689442 => indexedWitness 2 true 0x2284a7c86065c534764b48c3844410807a00db25c3d569341d594 0x2284c7cd0882855dd6c11801154431d36545a025e61c6922cf40e 0x1f8218830810071851155165d24d044f38c34920a2db71961e75a 0x1f8218820451801034d45954523d038d2cc1c828969961779d71b
  | 2114530818 => indexedWitness 1 true 0x212121904369834a39000614948c3c77dc81d88b7955d14db594 0x980b34728c09b79a1411800d11163d765021849f3944e1722755 0x218a07c51071820c10114134945565c920b28d30f39c6d865d79a 0x218a07c10861400c43d045251359520728930b38d71b79d65a617
  | 2297659170 => indexedWitness 0 true 0x2088c04b1096cf78d75338a2004111856431d77c285c59251a615 0x211e22595c66c23412850035844116956207947132cf39d3087d2 0x217e088a2c920e3cd3165d55104524c510718100309d79961c6da 0x1f8a08451820401035565133d045265a61775e71b30b38d207289
  | 2827331778 => indexedWitness 1 false 0x207e18830810061c51196985db71d78f38c34920a2d0455593494 0x1f82284f4114955944c310008114638d2cc1c828965a61779d71b 0x40202111c541334b39c18304974c3c28968547ca55849b79765a 0xd2e024345610004608c1ca68579b3d765060849f75572250e4e1
  | 3210139458 => indexedWitness 2 true 0x1f84880a78674534770948c3844400816620d82d73d66d341a554 0xc85f89d6d714234a2060401154431d365425e5a061c6922cf390 0x2281f84f38d30920b2945565d24d04451061c308005e75961c6da 0x227e18061420401034d45564523d079d71b6176992cc38d2891c8
  | 3460333410 => indexedWitness 1 false 0x1f8608830810061c511761a65b71d78d30e3c920b290455593494 0x1f86088f4114944d55831000811462cc38d20728965a61779d71b 0x1212510c141334b3db08714874c3868178947ca55849c79665a 0xb80d2434445800463021ca68579b5cf6506087d250e4e1755722
  | 3521366498 => indexedWitness 1 false 0x218a07cf38d30a2c92185da65b71d781003085107193495590454 0x218a07cf4114944d654310018504279d71b65a61720728930b38d 0x212121704359534a3db00714974c3867d181288b4d951c79061a 0x980b34344458018179b6851ca3025cf65021849f50e4e1722755
  | 3574314786 => indexedWitness 1 true 0x93606c62881c469d6122ce31c5995cf8818427de0d1153540414 0xd2e02486127d94173d10c011618139485355d89c6de15a1ca302 0xa24420b84e0201cd09455759d79c6c67cc04588f0d3499690458 0x975a3514903c310051355618504221c60c7a285f64e2a01d72db
  | 3791772674 => indexedWitness 1 true 0x31e270800224a69d61004419b5995c580f7cc85e3522d154e4d4 0x2024d2c861f4994173d10c00461163021ca15a6de85339489c55d 0x82842c97ce06218d0914124dd79c6c784c00580f0d4558697599 0x1a3497514903c30040811464d459521c60c7e17a23992a01d76cb
  | 3949997218 => indexedWitness 1 false 0xcc0818072623c529b71d79045348e7c420d8462d9696517615 0x1a25d35351558518108400340f45264e2a01d76cb70860c85f7a2 0x93e14442881465d255d2cc39061650d8817c28130dc1de6406da 0xd8092c45860400d16505cf2187d285339455d89c15a6de1ca302
  | 4024385282 => indexedWitness 2 false 0x1f86280920b28f38d31c6de7596976030800451061d24d6550454 0x2085f8944d655148f4040c014604269961771b79d1c828938d2cc 0x2280a8485075443c658b74e3057010c045f0922533595de6d061a 0x227e13045510c01811576dd20a3426541d35a025e71849a3cb40e
  | 4073125218 => indexedWitness 1 false 0x217e280920b28c34f39e75c6d76196830800451061d24d6550454 0x2089f8565544cf4114840c014604261765a71b79d1c828938d2cc 0xe21f01434f5561421de30b2416c418a8908128434d95dd71161a 0xd24b81610344018115a6de1ca08c72275550e4e15cf65021849f
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket3 : Nat → ModelWitness
  | 106576899 => indexedWitness 2 true 0x1f84080268f64d14e60140418c4c82897622dc0db1d55d149e594 0xc85f88234a21d6d71411804431157186922cf3901d365425e5a0 0x2281f8471851010030904524d65d454d30e3cb28825c6d865e75a 0x227e18020461400c44523d04d45562cc38d2891c879d71b617699
  | 331726851 => indexedWitness 1 true 0xc2210183cd5d91431d338b24140418a89d81b7c271569245e594 0xd80b24230728569e6c11805840d175572250e4e15cf65060849f 0x217e08830810041471965d55104524cf38d30920a2db71961e75a 0x1f8a08420451801035565133d045238d30b1c828961765a79d71b
  | 655269859 => indexedWitness 0 true 0xa38576242135f1a02d70470de59449111c4c231b20065854f25a 0x1e7186927cc2001445910d02cf39d0a16c95e204751980d4ca546 0xc38f35f4095a24ca54100309e75865280b5d184850415b68719c 0x1a24d7924401033d02db5c764e29d8217e2318708081146513595
  | 720032835 => indexedWitness 1 true 0x831f0572c961a1421d228f34040418e85b89d80379565345c594 0xb34980728231a15b7811801160d150e4e17557225cf6502187d2 0x1f8228410030861c51145575904524cb28824d30e3db71961d79a 0x207e18810851801035135563d04521c828938d2cc65a61771b79d
  | 744993475 => indexedWitness 1 false 0x2085f8830810061c511d79c6d969760d30e3c920b290456553494 0x1f8628155944d148f4040c00811462cc38d20728965a61779d71b 0xc2221513cd4130470de38b24470008a8178547c655849d6d665a 0x202cd2561110c00463021ca68579b75572250e4e16087d25cf650
  | 750534531 => indexedWitness 1 true 0xc05039445b59820210718b8533c07927c336075c1555ca88965a 0x34ca34f24870005a15b19e48e76045f2e25040995951d7318850 0x1689035961d7820c10094d58172df3942113e130a49a6c718511c 0x2129341b70014679d4a250e5473202cf7c944858d10308165a617
  | 853152387 => indexedWitness 1 true 0xa32001924b69814219220f3414041ce7dc85d8837955d345b594 0x92e034728c09b79a1411801160d150e4e17227553d765021849f 0x208a17c51071820c10155175904524c920a2cd30f39c6d961d79a 0x218227c10861401035135953d04522072892cc38d71b79d65a617
  | 950786179 => indexedWitness 1 false 0xa15169250e3e064071854810b0476c98500c689d5933577c278c 0x935a0c12173df65610755d19e80c6dc1404a239440a8532c2458 0x34981d96825c415075b71f31589325429184e18d7962c12203c0 0x112c25075d559d7a06c648e42131804a21314d3c37c965a89c100
  | 1269016483 => indexedWitness 1 true 0x93e07062881c469d6122cc39b5995cd8817c285e0d1153540414 0xd2602c861f4994173d10c011618185339455d89c6de15a1ca302 0x82c428984e0621cd0945565dd79c6c67cc00580f0d3499690458 0x1a7493514903c31004d455618504221c60c85f7a264e2a01d76cb
  | 1753853027 => indexedWitness 1 false 0x2281f84f38d30824b29a6585dd79b7030810051061d3495590454 0x227e181148f4165544c310018504279d71b61765a1c828938d30b 0x602231714759424e2dc10304d7882828507d280f4d955b75161a 0x203492d10d610018179b15a1ca08c21849f5cf65072275550e4e1
  | 1818212291 => indexedWitness 2 true 0x208407c260e5cd14f68140418c4c82c976229b0dc1d565149e594 0xc8627c234829715d6c118044311561c6923cb3901d365425e5a0 0x2181f8830810051071904524d65d454d30e3c920a2db71865e75a 0x1f8a18020451800c44523d04d45562cc38d1c828961769979d71b
  | 1896472835 => indexedWitness 2 false 0x230038d88b18f7c911e75b7134904438481c180a1585d651a655 0x1d3496565535020461440034913d069f7a170860c2db1d73a22a0 0x2280f84d0950d721404e7892d665049119f4c430529b01d60771a 0x227e13151011804436927182cf3908167894c751908d20a6dd5c5
  | 1943918243 => indexedWitness 1 true 0x402121c1c56dd34b3d118204948c3838998177ca6167904da554 0xd80b24569e6c23072860400d15845cf65060849f7557223944e1 0x217e088b28920c34f3924d14145565c71851010020dd79865c6da 0x1f8a08451820400c43d045255651361765a79d71b38d30b1c8289
  | 2439247299 => indexedWitness 1 false 0x82842c97ce06218d0985d96924d140784c00580f0db71551e756 0x1a34974204519351654010345240f21c60c7e17a23992a01d76cb 0x31e254800224a4d645b04419465240580f7cc85735d2dc60e79a 0x2024d2c11845804432187d26505cf3021ca15a6de85339489c55d
  | 2522568099 => indexedWitness 1 true 0x115f74e0803cc61b6900c611e59764788984a81c2d3351548494 0xd2c98127c86173d94110c01811166de15a1ca30239485355d89c 0xe34030f88a12008919045349e75b7037c814184b1d7598694559 0x1d25a35244f4030041850425135567a285f21c60c1d72db3992a0
  | 2657157475 => indexedWitness 1 true 0xb3e260020a04279971224c39755d6cd8457c681a1d00d3584454 0x203492d94173c861f48344011604685339489c55d1ca30215a6de 0xcc0817c62623852955165db71e74f80420d8472d04596924d8 0x1a24d7503d14831004d45950421463992a01d76cb21c60c85f7a2
  | 2798150883 => indexedWitness 0 true 0x218d7a24a015f3a10d724f2dd59441331c44a11b008698547059 0x1e61c69f48c2050045910d039d2cf51980d4ca5460a16c95e2047 0xe34c3df5094a25ca44100309e75961684b4d580840719b68511c 0x1a34979244010340f64e29d2db5c77e2860318708185081513595
  | 3444576771 => indexedWitness 1 true 0xc21f0173cd6191431d338b24140418a89b85d80279569245c594 0xd2c980728230569b7811805840d175572250e4e15cf65060849f 0x207e28410030841471965d55104524cb28824d30e3db71961d79a 0x207e28410851801035565133d04521c828938d2cc61765a71b79d
  | 3550038787 => indexedWitness 0 true 0x210d7a24a11df3a00d724f2dd59441331c44a19b008698545059 0x1e71869f48c2050045910d039d2cf51980d4ca5466c90a15e2047 0xe34c3df5094e25ca44100309e75961680b49584840719b68511c 0x1a24d79244010340f64e29d6cb5c77e2860318708185081513595
  | 3878152867 => indexedWitness 1 false 0x204c00380622138529761a65045348f7c424d8872dd79551b716 0x969d3451810944d558010340f4523992a01d72db21c60c7a285f 0x116140c08034e5d255b0c611161650788980a7d32de3dc64875a 0xd80b2460445800d16505cf21849f15a6de1ca30239485355d89c
  | 4197569667 => indexedWitness 1 true 0xb3e270020a04269d61224c39b5995cd8077c485e1500d3546454 0x2024d2c861f4994173d10c011604685339489c55d3021ca15a6de 0x82842c97ce06218d0955165dd79c6c784c00580f0d0459693498 0x1a3497514903c31004d459508114621c60c7e17a23992a01d76cb
  | 4294877955 => indexedWitness 1 false 0xa1d16d250e3e170369e58918b0856488900447d855335d8005cc 0xd6832561197d73c80551dd19e80c6dc1404a250e85340a6112c2 0xf4d825968e5ca2d171e7620958521541908002036d61cd11f04c 0x1444b0965571dd7a06c648e85060c89c10065a7c914d3c321304a
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket4 : Nat → ModelWitness
  | 227363236 => indexedWitness 0 false 0x217e28000430861c511a6585db71d78d30f38b289210455593494 0x2089f84f4114965544c310008114630b38d28920765a61771b75e 0x208862433014454c749c10200875e3cd58b39584a7d061b697519 0x212621d045610300508d2816576c63cb39d3087d2620695794713
  | 433189348 => indexedWitness 1 false 0x217e088308100414719d79c6d761968f38d30920a2d0456553494 0x1f8a08555944cf4114840c008114638d30b1c828961765a79d71b 0xc2210113cd4121431de38b2416c418a8968147c25584dd71765a 0xd80b25610344004608c1ca15a79b75572250e4e15cf65060849f
  | 1044719460 => indexedWitness 1 true 0xa32101924b69814219220f3414041ce7dc81d8837955d345b594 0x980b34728c09b79a1411801160d150e4e17227553d765021849f 0x218a07c51071820c10155175904524c920b28d30f39c6d961d79a 0x218a07c10861401035135953d045220728930b38d71b79d65a617
  | 1142706980 => indexedWitness 1 false 0x2085f88b28920e3cd31d79c6d96976051061c10020d24d6551414 0x1f8628155944d148f4040c014608165a61779d71b2cc38d1c8289 0xc2221553cd5170470de38a24470008b8138507c645959d6d261a 0x202cd2561110c018168579b3021ca7557223944e16087d25cf650
  | 1351488580 => indexedWitness 1 true 0x805029445955e38310718d8522c05d380226261a15674c7cf71b 0xa4cd0da1410087093c66de39276009950445f2e25951d760c850 0x148500d961c6ce3cd3054d68151e201711105f08649a78920b29d 0x1085328501c6c679d3944a254732065a61708110344858d7c92cf
  | 1589411940 => indexedWitness 1 true 0x402235e1c575c24e2d118304c4c82827d885980f6966d0497554 0x202c935e6da14728c0860404435842187d25cf65075572250e4e1 0x2089f84f38d30a2c92124d14165d45410030851061de75865b71a 0x217e28061410800c44523d055651379d71b65a6171c828930b38d
  | 2049472740 => indexedWitness 1 false 0x2181f88b28920c34f3996985dd79b7071851010020d24d5591414 0x1f8a181148f4155944c310014608161765a79d71b38d30b1c8289 0x40223151c551624f2dc18204d7882838528107ce4595db75361a 0x2034b2510d610018115a79b08c1ca60849f5cf6507557223944e1
  | 2562952420 => indexedWitness 1 false 0x204c00384622038529761a65045348f7c424d8872de75551b716 0x975a3461410944d558010340f4523992a01d72db21c60c7a285f 0x116040e0803cc5d255b0c611161650788984a7d32de35c64875a 0xd2e02460445800d16505cf21849f6de15a1ca30239485355d89c
  | 2717104836 => indexedWitness 1 false 0x8c0c18472623c529969761045348e80420d7c62dd79551c6d6 0x1a74d24518205559350010340f45264e2a01d76cb70860c7e17a2 0x50e044c18434e5d255c1c009061650184b7c889325e3db64a75a 0x93602c60561000d16505cf2187d215a6de3021ca55d89c853394
  | 3055557668 => indexedWitness 1 true 0x31e260800224a79971004419755d6c584d7ce81a3d22d158c4d4 0x203492d94173c861f4834400461161ca30215a6de85339489c55d 0xcc0817c62623852914124db71e74f80420d8472d45586965d9 0x1a24d7503d14830040421464d45953992a01d76cb21c60c85f7a2
  | 3301771140 => indexedWitness 1 false 0x1f8228410030861c511761a65b71d78b28824d30f3904555924d4 0x207e188f4114944d558310004214620728938d2cc65a61771b79d 0x11f2500c145334b3db08714874c38685489680a5d849c79565a 0xb3498034445800461ca08c6856de5cf6506087d250e4e1755722
  | 3413278052 => indexedWitness 1 true 0x601f21714761934b3d110304948c38289b81d84a7956904dc594 0xd24b80728230569b7811800d15845cf65060849f72275550e4e1 0x217e28010030841471934914145565cb28824d30f39b71865d79a 0x2089f8410851800c43d045259551320728938d2cc61765a71b79d
  | 3432858308 => indexedWitness 1 false 0xa24420b80e0211cd09b71e7524d14067cc04588f0d9696517615 0x969d3544d558518108400345240f21c60c7a285f64e2a01d72db 0x93615042881464d645d2ce31565240f8818027d70dc1de6006da 0xd80b24458604044321849f6505cf39485355d89c15a6de1ca302
  | 3477555428 => indexedWitness 2 false 0x2285f8185da65b71e74f38c34a2c82400420c4147195593490454 0x2285f8185d969c6de7451801030425954d44523d020724a2cc34e 0xa3081036c77092cf7865e084256235f40015239305a756511619 0x104d439715b74600154444320a08d6093e16626a07162df7921cc
  | 3621984676 => indexedWitness 1 true 0xd2df68638c1c47177933c829955b749843800898051152582414 0x934b8173d941f48860344058418155d89c8533946de15a3021ca 0x41881c58823612c13965d455c6dd78a8003097c33d3499691418 0x1d68d24f4124431005564d41850811d76cb64e2a07e17a221c60c
  | 3851187908 => indexedWitness 1 false 0x61481078833202c139b71e7514124ca7c03498423da656517615 0x1d25a3544d55861410840033d04911d72db64e2a07a285f70860c 0x935f4862881c45505dd2ce31361458f8818428110dc15e6406da 0xd2c98045860400d15cf65049f21839485355d89c6de15a1ca302
  | 4095075652 => indexedWitness 1 false 0x1785b0d559140e3cd3057998181e201a11c05f0867544c920b292 0x108532951cc80e51289d78614071b65a61708110344858d7c92cf 0x25d09a79261718b30f38585b0c841c80a0624533595847c7554 0xa4cd0dd80e49e19b68504021c24f5951d760c85009950445f2e2
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket5 : Nat → ModelWitness
  | 65235397 => indexedWitness 1 false 0x1a85b05559140e3cd3057588191df09711c0e20067944cb289212 0xa85340754c82249439d78614071b65a61710308144858d2cf7c9 0x625d11a79261700b38d30385c14845b80a1df4133d9582881515 0x34cd29d81239e19b68500121c3c91d759560c8502e245f504099
  | 159563877 => indexedWitness 1 true 0x11df78e0803cc61b6900c419d59764588980a85c2d3351548494 0xd24b81f4886173d94110c01811166de15a1ca30285339455d89c 0xc3c038d88a1610891904524de75b7037c810180b1d7598694559 0x1d68935244f4030041850424d455685f7a221c60c1d76cb3992a0
  | 297519397 => indexedWitness 1 false 0x208627c10030861c511c6de75761968b28824d30e3d04565524d4 0x208627d44d654f4114840c00421461c828938d2cc65a61771b79d 0xa31f01024b4531421dd20f3416c418e8148568835d849e71565a 0x92cd8045834400461ca08c6856de50e4e17227555cf65021849f
  | 652735749 => indexedWitness 1 false 0x2285f80718510004309e75c6d969760b28920d30f3914165524d4 0x2285f8165544d148f4040c004218520728938d30b79d71b61765a 0xe22211334f4900460de30a24570008b8147d68475d845d6d565a 0x2024d2d61110c00461ca08c79b15a7227553944e121849f5cf650
  | 803136389 => indexedWitness 1 true 0x93df7862881c461b6922cc39d59764d88180285c0d1153540414 0xd24b81f4886173d94110c011618185339455d89c6de15a1ca302 0xc3c038d88a1610c91945565de75b7027c810180b1d3499690458 0x1d68935244f4031004d455618504285f7a221c60c1d76cb64e2a0
  | 895710213 => indexedWitness 2 true 0x600430948e4c51c240f6a280862105f6ca35d0de2d44595dc595 0x144133882823551110c10066dd15759c2df1cc7926626a02583e1 0x227e08545575924d14071851020c004824a2cc34f39961c6dd79a 0x227e08410840c018571b75e65a61720724a2cc34e5955134523d0
  | 1327248261 => indexedWitness 2 true 0x210030b48f4c10c744e7a180a72215f5c835919a25441d6d8556 0x105133951110c82823400466dd5c57162df7921cc6093e16626a0 0x2281f85551759045348e3cd30a2c82400420c41461d961e75b71a 0x227e18040c108018571b79d61765a5565134523d01c824a2cc34e
  | 1346410021 => indexedWitness 1 true 0x11e170c08034e69d6100c419b5995c58897ca81e2d33d1548494 0xd8092c861f4994173d10c018111615a6de1ca30285339455d89c 0x82c428980e06218d0904524dd79c6c77cc00584f0d65d8694559 0x1a25d3514903c30041460424d455621c60c85f7a23992a01d76cb
  | 1508063461 => indexedWitness 1 true 0xe22211a34f6570460d330a24544008b81b7dd84779561241c594 0x2024d2c728231e6c56811805844437227553944e121849f5cf650 0x2285f8071851000430975955124d044b28920d30f39c6d961d79a 0x2285f8010861401035955134523d020728938d30b79d71b61765a
  | 2069938565 => indexedWitness 0 false 0xc3ce36178966270b5c10020d349655b7ca69d808605110507191 0x1a78935d29938b6c75d03c34910048607e260c7080811854d4595 0x1895a07a215f2a10503cb35765a6dd21570c11408e4916070d3 0x1c61e69d38b3d044349f3080051165464ca51980d0a16c90475e2
  | 2956253317 => indexedWitness 1 false 0xcc0817c626238529c6dd79045348f80420d8472d7616519695 0x1a24d75351654108518400340f4523992a01d76cb21c60c85f7a2 0xb3e244020a0425d255d24c39061650d8457c68131db0de64471a 0x203492c45811800d16505cf2187d285339489c55d1ca30215a6de
  | 3270608645 => indexedWitness 1 false 0x1f8a18051071820c101b71e75761968920a2cd30e3d14165524d4 0x2181f8944d558f4114840c00421851c82892cc38d71b79d65a617 0x83200522c94d114219d28f3406c41ce7d58968435d841e71465a 0xb2603445834400461ca3026de68550e4e17557223d76502187d2
  | 3518186021 => indexedWitness 1 true 0x212121904369734a39000614948c3c781b7dd88b7956114dc594 0x980d2c728231b7856811800d11163d765021849f3944e1722755 0x228607c51071800430914134945565cb28920d30f39c6d865d79a 0x228607c10861400c43d045251359520728938d30b71b79d61765a
  | 3533602853 => indexedWitness 2 false 0x620428980f08b7cd01e75b7124d140788c0c584e0585d651a655 0xd25d65655350204614400345240f70860c69f7a13a22a02db1d7 0x227cf80d0970d521604e7892d46524131a144430529b01d60771a 0x2231f8551011804437186923902cf8167894c751908d20a6dd5c5
  | 3553757701 => indexedWitness 1 true 0x805029445d59a3831c414d8522c06d380226271e19564c7cf617 0xa4cd0c87093da14101b19e39276009950445f2e25c755660c850 0x148502d961e7461c510d4968153e221731125f28e4da70100309b 0x1085329c6c500679d3944a21d532044858d7c92cf65a617081103
  | 3991994053 => indexedWitness 2 true 0x228427c070e6cd14f74340418c4c92886a02d70581d6791499554 0x2284c7c55dd6cd08828604044311561c6922cf40e1d36545a025e 0x1f82188b28920f38d3114124d65d45471841410020dd79865c6da 0x1f8218851820400c44523d04d459569961779d71b38d2cc1c8289
  | 4240765861 => indexedWitness 2 false 0x2189f8185da65b71e7430800461c414c34e3c824b295590453494 0x2189f8185d969c6de7451800810c42cc34e20724a4523d05954d4 0xa3081026c77092cf78645f8434e236058015439505a750497658 0x104ce51715b74604008d20a4435446093e16626a07162df49e1cc
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket6 : Nat → ModelWitness
  | 180944870 => indexedWitness 0 true 0xa38776241f3601212d80450de59449119c4c231b20065754f25a 0x1e61a7127cc2001561110d02cf39d0a16c95e204780d5194ca546 0xc38f35f4085a148a54308101e75865388b5d180950415b68719c 0xd6897924401033d02db5c739929d8217e231821c081146595513
  | 480216038 => indexedWitness 2 true 0x2280a7c86065c534764b48c3844410807610db25c3d569341e594 0x223217c23482855dd6c11801154431d36545a025e61c6922cf40e 0x1f8608830810071851155165d24d044d30e3c920a2db71961e75a 0x1f8608820451801034d45954523d02cc38d1c828969961779d71b
  | 1124517638 => indexedWitness 1 false 0x2089f84f38d30a2c92196985dd79b7010030851061d3495590454 0x217e281148f4155944c310018504279d71b65a6171c828930b38d 0x40223571c559524e2dc18304c7882827d185280f4d951b75061a 0x202c93510d610018179b6851ca3022187d25cf65075572250e4e1
  | 1232706022 => indexedWitness 0 true 0x40a27cf34b48340745e3008606dc14164625720a39351d59a615 0x204d27d611044234128300519b5d97877557082c960c3e26a1394 0x2281f85759551141348e3cd30824a2c41471800420d961e75c6da 0x227e18040c204018579d71b6176995565133d045230b34e1c824a
  | 1284996230 => indexedWitness 1 true 0x31e25c800224a79971004419855d6c584d80e7da3d22d158c4d4 0x2034b2594173c86127c34400461161ca30215a6de85339489c55d 0x204c0037c62213852914124db71e74f80424d8872d45586965d9 0x968d7503d14830040421464d45953992a01d72db21c60c7a285f
  | 1311364038 => indexedWitness 1 false 0x1a85b2555934861c510d7988193df29731c2e220e754443081010 0xa8534151cc82249439d78671b14044858d2cf7c965a617103081 0x625d11a79665300b34e3c385c14855b80a1df517318482881411 0x34cd29d81239e6c621c3c96850015565c760c8502e245f504099
  | 1471449638 => indexedWitness 0 false 0x2281f8461c51020c101761a65b71e74920b28d30f3914155924d4 0x227e18103d14944d558310004218520728930b38d75e71b65a617 0x1f8402473c548344141b08610875e30e50a35680b89361c6955d9 0x784989044458300504a08d19b65774e2cf20c7d2794713695620
  | 1853362246 => indexedWitness 1 true 0x212021d04379b34a3d000714948c3868577d988b6967114d8554 0x93602db7856872823060400d11165cf65021849f50e4e1722755 0x228217cd30f38824b2914134945565c308100510719e75865b71a 0x228217c61410800c43d045251359571b79d61765a20728938d30b
  | 1875745734 => indexedWitness 1 true 0x12125e0c175c34a3d008714848c3867d889980b6966d14d7554 0xb80935e6da14728c0860400d11165cf6502187d250e4e1755722 0x1f8a084f38d30a2c92104534945565c10020c510719e75865b71a 0x217e08861410800c43d045251355679d71b65a6172072892cc38d
  | 2078102726 => indexedWitness 1 false 0x228217cf38d30824b2985da65b71d783081005107193495590454 0x228217cf4114944d654310018504279d71b61765a20728938d30b 0x212021704359434a3db00714974c3868507d288b4d955c79161a 0x93602c344458018179b15a1ca08c5cf65021849f50e4e1722755
  | 2244984230 => indexedWitness 1 true 0x402231c1c56dd24f2d118204d4c82838598177ce61679049a554 0x2034b24569e6c230728604044358460849f5cf6507557223944e1 0x2181f88b28920c34f3924d14165d45471851010020dd79865c6da 0x1f8a18051820400c44523d055651361765a79d71b38d30b1c8289
  | 2293291558 => indexedWitness 1 true 0xa32001924b6971421d220f34140418e85b7dd88379561345c594 0x93602c728231b7856811801160d150e4e17227555cf65021849f 0x228217c51071800430955175904524cb28920d30e3dc6d961d79a 0x228217c10861401035135953d04521c828938d30b71b79d61765a
  | 2574668006 => indexedWitness 0 true 0x208842433016c778575118200849338d64b3d77ca85c59051a615 0x211e22595c66c23412850034115842cf39d3087d2695620794713 0x217e088a2c920e3cd3124d14145565c510718100309d79865c6da 0x1f8a08451820400c43d045255651365a61775e71b30b38d207289
  | 2790542214 => indexedWitness 0 false 0x2281f85e75c6d85da6420c10041461cc34f38824a2d6550453494 0x227e181e75c6d85da6461400810c430b34e1c824a3d0452556513 0x40a27cf34b7436c771130086049314158625420a39e690617559 0x204d27c66d764500308d04a4115847877557082c960c3e26a1394
  | 3046359910 => indexedWitness 1 true 0x211f21704361934b3d000714948c38685b81d88a7956914dc594 0x934b80728230569b7811800d11165cf65060849f50e4e1722755 0x218227c10030841471914134945565cb28824d30f39b71865d79a 0x208a17c10851800c43d045251359520728938d2cc61765a71b79d
  | 3402096774 => indexedWitness 2 false 0x218a07de75c6d761a64a2c824e3cc3441471800420d65524d1414 0x218a07de75c6d85d96861400c40814523d05564d430b34e1c824a 0x210120e78b7400c770a55f88f5e116048c25019135a6d4593619 0x1340e51d6d714600144354408d20a49e1cc7162df6093e166281a
  | 3424986086 => indexedWitness 2 true 0xa3090074424082ce4c36a088662135f6c405d3de1544995dc595 0x134143882823551110c10065c575b2583e166281a7921cc59c2df 0x228607d34914145575861c41420c004824b28c34e3d865c6dd79a 0x228607c10840c014661765a79d71b1c824a30b34e5564d44523d0
  | 3447852678 => indexedWitness 1 false 0x218227c10030841471985da65b71d78b28824d30f3904555924d4 0x208a17cf4114944d654310004214620728938d2cc61765a71b79d 0x211f21004345234b3db00714974c38685481688a5d84dc79565a 0x934b8034445800461ca08c15a6de5cf65060849f50e4e1722755
  | 3465512230 => indexedWitness 2 false 0x2089f8585da65b71e7430800461c414c34e3c824b295590453494 0x217e28185d969c6de7451800810c42cc34e20724a4523d05954d4 0xa3081026c77092cf78645f8034e236158015439505a750497658 0x1039351715b74604008d20a4435446093e16626a07162df49e1cc
  | 3485833318 => indexedWitness 0 false 0x217e280824b28e3cd31a6585db71e7451071830810124d5591414 0x2089f8503d14965544c310014608165a61771b75e30b38d289207 0x208862433815455c759c10200875e30f48b35184a7d465b693418 0x212621d04561031406576c608d28139d2cf3087d2620695794713
  | 3529956326 => indexedWitness 0 true 0x218002473855c364169008610849334f78b31b7ca89855151d716 0x78a124d0812976466c014341111639d3cb3087d2794713695620 0x2085f8820c100414719045349455758f38d30920b29b71865e75a 0x1f8628020451800c440f45251355638d30b20728961765a75e71b
  | 3914088614 => indexedWitness 1 false 0x41c81858833612c139b71d7914124ca7c03098023da656517615 0x1d6893535155861410840033d04911d76cb64e2a085f7a270860c 0x93df4c62881c45505dd2cc39261458d8818028510dc15e6406da 0xd24b8045860400d15cf6507d221885339455d89c6de15a1ca302
  | 4060092006 => indexedWitness 1 true 0xc05039445b59820210718b8133c07927c336175c1555ca88965a 0x329334f24870005a15b19e48e76045f2e25040995951d7318850 0x1689035961d7820c10094d58572df3942113e030a49a6c718511c 0x214ca41b70014679d4a250e5473202cf7c944858d10308165a617
  | 4073265958 => indexedWitness 0 true 0x208402473855c368165008610849334f74b31b7ca89855151e716 0x78622423412995c66c014341111639d3cb3087d2794713695620 0x2181f8820c10061c511045349455758d30f38920b29b71865e75a 0x1f8a18020451800c440f45251355630b38d20728965a61775e71b
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket7 : Nat → ModelWitness
  | 105056039 => indexedWitness 1 true 0x2520944d955e18b30f3858500c85d180a06261a3567447c771b 0xa4cd0da1410087093c66de7603925951d760c85009950445f2e2 0x108540d865c6ce3cd3055d28111e201311505f08659a78920b29d 0x1085328501c6c675e5473203944a265a61708110344858d7c92cf
  | 560501927 => indexedWitness 1 true 0x602121a14765734a39110304948c3c289b7dd80b7956104dc594 0xd8092c728231e6c56811800d15843d765021849f72275550e4e1 0x227e08471851000430934914145565cb28920d30f39c6d865d79a 0x227e08410861400c43d045259551320728938d30b79d71b61765a
  | 1029563975 => indexedWitness 2 true 0x210030a48f4c10c744e71f80b7a216164835719825441b75a556 0x103935110d51023482800466dd5c57162df49e1cc6093e16626a0 0x2089f85551759045348a2c824e3cc3441461c00420d961d79c6da 0x217e280310204018571b79d61765a4523d05564d42cc34e1c824a
  | 1112653575 => indexedWitness 2 false 0x227e085761a65d79c6c71851020c004824a2cc34f3955914124d4 0x227e08596985dc6dd78518004210320724a2cc34e5955134523d0 0xe20c1016c670d3ca7474e280046125f5021562d70da792415658 0x144133855db74604020a08d5444436626a02583e159c2df1cc792
  | 1216395175 => indexedWitness 2 true 0xe20d10140744c3cb4867a284072025f5c215929a0d44dd6d8556 0x144d03951110c82823400461576dd66281a6093e17162df1cc792 0x227e18104534965d550f38d30a2c824004308414719865e75b71a 0x2281f8440c108014665a61771b75e5955134523d020724a30b34e
  | 1334006855 => indexedWitness 2 false 0x2089f8585da65b71e74b28824e3cc3441461c00430955924d1414 0x217e28185d969c6de7451800c40814523d05954d42cc34e20724a 0xa3081026c67092cf78755f8035e236148015039105a754593619 0x1039351715b74600144354408d20a6093e16626a059c2df49e1cc
  | 1825391623 => indexedWitness 2 false 0x2089f84f38d30b28921761a65d79b7010020c51061d3495590454 0x217e281148f4144d558310018504279d71b6996171c82892cc38d 0x217c08025cf58c1ce5016c610d7882c94222920d315955c75161a 0xc89f8510c454018175b15720a08d71849a3cb3906541d325e5a0
  | 1932375079 => indexedWitness 1 true 0x87c281b3c571d18339988b3615c904711001228c4d679a611515 0x1549f84569b7845834460011ca08c7574c850942239970d6203cb 0x208627c824b28d30f3851071800420d34914145565dd79c6d865a 0x208627c51840c00421c824a38d30b61769971b75e5135953d0452
  | 2152413255 => indexedWitness 1 false 0x207e188b28920e3cd3196985db71d7871841410020d24d5591414 0x1f82284f4114955944c310014608165a61779d71b38d2cc1c8289 0x40202151c551734b3dc18204974c3838928507ca45959b79361a 0xd2e024345610018168579b08c1ca5cf65060849f7557223944e1
  | 3359464647 => indexedWitness 1 false 0x1d89715655044a2c920165c85e0df19b0181e010269448f38d313 0x214ca41289438754c81e7460056dc10308165a6172cf7c944858d 0xc05b39a7106152021c414b81e3c04dd7c336149119950a889597 0x329335239d81e19b0016853c921c45f2e25040995c7556318850
  | 3969461063 => indexedWitness 1 true 0x12025d0c179c34a3d008714848c3867d889984b6966d14d7554 0xb26035b79a14728c0860400d11165cf6502187d250e4e1755722 0x1f8a180d30f38a2c92104534945565c10020c510719e75865b71a 0x2181f8861410800c43d045251355671b79d65a6172072892cc38d
  | 4005659399 => indexedWitness 1 true 0xc22215c3cd6de0470d338a24444008b81a8577c6616752419554 0x202cd25a15e6cc0872860405844437557223944e16087d25cf650 0x2085f88b28920e3cd3165d55124d04451071810020dd79961c6da 0x1f8628051820401035565134523d065a61779d71b30b38d1c8289
  | 4175069607 => indexedWitness 0 false 0x2285f80c34f38a2c921761969b71d781003087185113495590454 0x2285f80f41149351558310018504271b75e65a61728920730b38d 0x1f8002453475c354151b08418875e3cc40a39384b89665c691498 0x72618904445831406c665728108d3cb74e20c7d2713794695620
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket8 : Nat → ModelWitness
  | 708196744 => indexedWitness 1 false 0x207e28410030861c511d79c6d761968b28824d30e3d04565524d4 0x207e28555944cf4114840c00421461c828938d2cc65a61771b79d 0xc21f0103cd4531421de38b2416c418a8948568035d849d71565a 0xd2c98161034400461ca08c6856de75572250e4e15cf65021849f
  | 1012749224 => indexedWitness 1 false 0x1f8a08471851020c101b71e75761968920b28d30e3d14165524d4 0x217e08944d558f4114840c00421851c828930b38d79d71b65a617 0x83210532c949114219d28f3406c41ce7d58968035d841e71465a 0xb8093445834400461ca30279b68550e4e17557223d76502187d2
  | 1105734856 => indexedWitness 1 false 0xa15169250e3e064271854910b0c76c889004685d5933577c078c 0xd25a0c12173df65610755d19e80c6dc1404a250e40a8534582c2 0x34981d96825c415175b72031589325429084e18d7962c121f3c0 0x112d40875d559d7a06c648e42160c04a21314d3c37c965a89c100
  | 1419158760 => indexedWitness 1 false 0x1b8971d655044a2c920165d81c0e111e01815f18269448d30f393 0x2141328e51288754c81e7460056dc08110365a6177c92cf44858d 0x805b29a7106153821c414d85d2c049e7c32624d119950c80f5d6 0xa4c334e49d81e19b04068524f21c09950445f2e25c7556318850
  | 1457510408 => indexedWitness 2 true 0x210030a48f4c10c744e71f84b7a216064835719825441b75a556 0x104ce5110d51023482800466dd5c57162df49e1cc6093e16626a0 0x2189f81551759045348a2c824e3cc3441461c00420d961d79c6da 0x2189f80310204018571b79d61765a4523d05564d42cc34e1c824a
  | 1687962760 => indexedWitness 2 false 0x1f8628010030871851185da65d79b70b28824d30e3d04555924d4 0x2085f89148f4144d65431000421461c828938d2cc69961771b79d 0x2280284040e44c1cf4836c610d7892c855f2960571584dc75465a 0x227e13110c454004620a3421576dd61c49a3cb40e6541d35a025e
  | 1739891432 => indexedWitness 1 true 0x602021914769734a39110304948c3c289b7dd84b7956104dc594 0xd2602c728231b7856811800d15843d765021849f72275550e4e1 0x227e18051071800430934914145565cb28920d30f39c6d865d79a 0x2281f8410861400c43d045259551320728938d30b71b79d61765a
  | 2028760648 => indexedWitness 1 false 0x228607cd30f38824b2985da65b71d783081005107193495590454 0x228607cf4114944d654310018504271b79d61765a20728938d30b 0x21212160435d434a3db00714974c3868107d288b4d955c79161a 0x980d2c34445801816de15a1ca08c5cf65021849f50e4e1722755
  | 2169330792 => indexedWitness 2 false 0x1f86280100308718511c6de75969760b28824d30e3d04565524d4 0x2085f8944d655148f4040c00421461c828938d2cc69961771b79d 0x2280a8484064443c748b74e30570108055f0d62573584de6d465a 0x227e13045510c004620a3421576dd6541d35a025e61c49a2cf40e
  | 2532430152 => indexedWitness 1 false 0x2089f84f38d30a2c921d79c6d9697601003085107193496550454 0x217e28155944d148f4040c018504279d71b65a61720728930b38d 0xc2221573cd5950460de38b24470008a7d18528074d951d6d061a 0x202c93561110c018179b6851ca30275572250e4e12187d25cf650
  | 3167804392 => indexedWitness 1 true 0x2520944db59818a30f3858500c87517cb06279c3555c4807699 0xa4c33493c870101a15b19e7603925951d731885009950445f2e2 0x108943d865d7820c10095d28112e131321535f38a59a6c510719c 0x2141329b70014675e5473203944a27c92cf44858d08110365a617
  | 3334709960 => indexedWitness 2 false 0x2089f84718510308101761a65d79b70920a2cd30e3d14155924d4 0x217e281148f4144d55831000421851c82892cc38d79d71b699617 0x217c08024cf48c1ce4016c610d7882895222d60d715845c75565a 0xc89f8510c454004620a08d75b15771849a2cf3906541d325e5a0
  | 3480366408 => indexedWitness 2 true 0x208407c270e6cd14f78140418c4c82896622d70d81d675149a554 0xc8627d715d6c234828604044311561c6922cf3901d365425e5a0 0x2181f88b28920d30f3904524d65d45451061c10020dd79865c6da 0x1f8a18051820400c44523d04d455661769979d71b2cc38d1c8289
  | 3504673704 => indexedWitness 1 true 0xc2221583cd5da0470d338b24444008a81e85b7c671565241d594 0x202cd24c08729a15e6c118058444375572250e4e16087d25cf650 0x2085f8830810061c51165d55124d044d30f38920b29b71961e75a 0x1f8628020451801035565134523d030b38d20728965a61779d71b
  | 3539306056 => indexedWitness 1 false 0xa19179250d32074061c5881cb0445c98500c589955339b7c268f 0x935a0df6561012173d51dd19e80c00571b4a23944e12902c2458 0xb4d83d968a58c3506dd79f1158920540918463857170c90201c8 0x112c25155875dd7a019b48e8503187c965a89c10004a21314d3c3
  | 3818231816 => indexedWitness 2 false 0x1f8a180d30f38b2892185da65d79b7010020c7184153495590454 0x2181f89148f4144d654310018504271b79d6996172891c82cc38d 0x227c284058f5cc1ce5036c610d7892c842029305215955c75161a 0x227cc8510c45401816dd15728808d71849a3cb40e6541d35a025e
  | 3845733640 => indexedWitness 0 false 0x227e084e3cd30a2c92196985db71d781003085107193495590454 0x227e084f4114955944c310018504275e71b65a61720728930b38d 0x1f88424334158754551c18200875e3cc40a39280b85765b6914d8 0x211c989045610314019b65704a08d3cb74e20c7d2695620794713
  | 4243480616 => indexedWitness 0 true 0x218862433815c568765110200849334f74b31b7ca81855051e716 0x218872423412995c66c014341158439d3cb3087d2620695794713 0x207e18820c10061c511349141455758d30f38920b29b71865e75a 0x1f8228420451800c440f45259551330b38d20728965a61775e71b
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket9 : Nat → ModelWitness
  | 68325673 => indexedWitness 2 true 0x210120d4ca4800c644b6a188c62015f6ce25d1de3d44195dc595 0x135103882823551110c100675b5c51cc79259c2df2583e166281a 0x228217d65d55104534861c41420c004824b28c34f39961c6dd79a 0x228217c10840c018575e71b61765a20724a30b34e5564d44523d0
  | 305171561 => indexedWitness 0 true 0x83a27c304744f4cb49800c86065a24d74a15b10609051755e716 0x204d27c23412904561000c56576c66a139460c3e27082c9787755 0x2181f8914134975955020c10041461cc34e3c824b29865b71e75a 0x1f8a180204310014669961771b79d2cc34e20724a3d0452556513
  | 445126121 => indexedWitness 2 true 0xa3081034074492cf4c66217c26a23606c015d39e05449765c595 0x1050e4c82823510d51010065c56dd6093e16626a07162df7921cc 0x2181f8914134945575830810061c414824a2cc34f39865b71d79a 0x1f8a180108310014661765a71b79d20724a2cc34e4523d0595513
  | 515757641 => indexedWitness 1 true 0xf79625550e68a2dc4534a209785d15819b7c02034191cd12004c 0x144422e141831b18e4a079d5955c789c10065a7c914d3c321304a 0x3de51b6861e254b4d764338128d48285d20c7d161c156809404 0x1a34326030679d54758465f5cf20185340a61108b6dc14050e4a2
  | 619913129 => indexedWitness 1 true 0xe22211e34f75b0460d330b24544008a8177d9847696712418554 0x2024d2de6c568728230604058444372275550e4e121849f5cf650 0x2285f80f38d30824b2975955124d044308100510719e75961b71a 0x2285f8061410801035955134523d079d71b61765a20728938d30b
  | 892530281 => indexedWitness 2 true 0x2284a7c87066c534774b48c3844410806a00d72583d6793419554 0x2284c7c55dd6cd0882860401154431d36545a025e61c6922cf40e 0x1f82188b28920f38d3155165d24d04471841410020dd79961c6da 0x1f8218851820401034d45954523d069961779d71b38d2cc1c8289
  | 913462601 => indexedWitness 0 false 0xe30d3e06096e268b78100309349559984a7177c87461d0505111 0x1a35e2571cb6d939d28f4034910047e282160c708146081513595 0xe2855e16e025f1a23d00c705665a79c1157402143024d160b352 0x1879c68f2ce7504437d23081401165e20470a16c951980d5464ca
  | 1121393865 => indexedWitness 1 false 0x217e280100308414719e75c6d761968b28824d30e3d04565524d4 0x2089f8565544cf4114840c00421461c828938d2cc61765a71b79d 0xe21f01034f4521431de30b2416c418a8948168425d84dd71565a 0xd24b8161034400461ca08c15a6de72275550e4e15cf65060849f
  | 1243143081 => indexedWitness 2 true 0x600430948f4c51c340e7227c87a10605ca35909a2d445b758556 0x1440e4d10d51082823400466dd1577162df1cc7926626a06093e1 0x217e08945575924d140a2c920f38c3400420c41461d961d79b71a 0x1f8a084310108018571b75e65a6174913d05565131c824a2cc34e
  | 1788563273 => indexedWitness 2 true 0x218007c270e6cd14f74140418c4c82896622d70d81d679149a554 0xc8a17c55dd6c234828604044311561c6922cf3901d365425e5a0 0x2085f88b28920f38d3104524d65d45451061c10020dd79865c6da 0x1f8628051820400c44523d04d455669961779d71b2cc38d1c8289
  | 1909749001 => indexedWitness 1 false 0x8c0c18472623c529d79b71045348e80420d7c62d96965185d5 0x1a74d25559350518204400340f45264e2a01d76cb70860c7e17a2 0xd2e044438c1465d255e3c82906165098437c089305c1dd6426da 0x93602d61060400d16505cf2187d255d89c85339415a6de3021ca
  | 1935947049 => indexedWitness 1 false 0xc3803cd88b1610c91996976134904428081017ca1de75551c6d6 0x1d68d2461420555935001034913d07e17a270860c1d76cb64e2a0 0x50df5ce1843cc4544dc1c009665048184b80889525e35b60a75a 0x934b8060561004437d22185cf6506de15a3021ca55d89c853394
  | 2288414953 => indexedWitness 1 false 0x1f8228410030861c511b71e75761968b28824d30e3d04565524d4 0x207e18944d558f4114840c00421461c828938d2cc65a61771b79d 0x831f0502c94531421dd28f3406c418e8548968035d849e71565a 0xb3498045834400461ca08c6856de50e4e17557225cf6502187d2
  | 2293668745 => indexedWitness 2 false 0x1f8a18051071830810185da65d79b70920a2cf38c3514155924d4 0x2181f89148f4144d65431000421852891c82cc38d71b79d699617 0x227c284048f4cc1ce4036c610d7892885202d705615845c75565a 0x227cc8510c454004628808d6dd15771849a2cf40e6541d35a025e
  | 2836363337 => indexedWitness 1 true 0xf2e170430e14669d61334829b5995c98037c089e0511d2542414 0x980d2c861f4994173d10c058418189c55d85339415a6de3021ca 0x82842c980e0621cd09759455d79c6c684c0057cf0d24d9691418 0x1a35d2514903c31005954d414608121c60c7e17a264e2a01d76cb
  | 2923617865 => indexedWitness 2 false 0x2285f81c6de75761a64e3cc34a2c82400420c41461d6553490454 0x2285f81c6de7585d96861401030425564d44523d01c824a2cc34e 0x210030b74f7810c770e5e084a56215f40835219325a6d6511619 0x104d439b75714600154444320a08d7162df7921cc6093e16626a0
  | 3037487593 => indexedWitness 1 false 0x2181f8830810041471996985dd79b70f38d30920a2d0455593494 0x1f8a181148f4155944c310008114638d30b1c828961765a79d71b 0x40223111c541224f29c18304d7882c28568147ce5584db75765a 0x2034b2510d610004608c1ca15a79b60849f3d765075572250e4e1
  | 3498296329 => indexedWitness 2 false 0x2181f8985da65b71e7430810061c414824a2cc34f3955904524d4 0x1f8a18185d969c6de7451800420c420724a2cc34e4523d0595513 0xa3081036c77092cf7864617c24e236050015639705a750495658 0x1050e4d715b74604020a08d4435446093e16626a07162df7921cc
  | 3583816201 => indexedWitness 1 false 0x1f8a180d30f38a2c921b71e7576196810020c51061d3496550454 0x2181f8944d558f4114840c018504271b79d65a6171c82892cc38d 0x83200562c95d51421dd28f3406c418e7d18928434d951e71061a 0xb2603445834401816de6851ca30250e4e17557225cf6502187d2
  | 3848502505 => indexedWitness 1 true 0xe21f01734f6191431d330b24140418a89b81d84279569245c594 0xd24b80728230569b7811805840d172275550e4e15cf65060849f 0x217e28010030841471975955104524cb28824d30e3db71961d79a 0x2089f8410851801035955133d04521c828938d2cc61765a71b79d
  | 4128727241 => indexedWitness 2 true 0x210120e4cb4800c744a7a088f72115f5cc25919a35441d6d8556 0x134143951110c828234004675b5c549e1cc7162df6093e166281a 0x228607d759551045348e3cc34a2c82400430841461d961e75b71a 0x228607c40c108018579d71b61765a5564d44523d01c824a30b34e
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket10 : Nat → ModelWitness
  | 36552394 => indexedWitness 2 false 0x1f86280920b28f38d3185da65d79b7030800451061d24d5590454 0x2085f89148f4144d654310014604269961771b79d1c828938d2cc 0x2280284050f54c1ce5836c610d7892c845f2920531595dc75061a 0x227e13110c45401811576dd20a34271849a3cb40e6541d35a025e
  | 146117034 => indexedWitness 1 false 0x2181f88b28920c34f39d79c6d96976071851010020d24d6551414 0x1f8a18155944d148f4040c014608161765a79d71b38d30b1c8289 0xc2221153cd5160470de38a24570008b8528107c64595dd6d361a 0x2034b2561110c018115a79b08c1ca7557223944e160849f5cf650
  | 441835626 => indexedWitness 2 false 0x620428984f08b7cd01e75b7124d140788c0c580e0585d651a655 0xd74965655350204614400345240f70860c69f7a13a22a02db1d7 0x227cf84d0970d521604e7892d46524131a044430529b01d60771a 0x227cc8551011804437186923902cf8167894c751908d20a6dd5c5
  | 557705546 => indexedWitness 1 false 0x1f8a084f38d30a2c921b71e7576196810030851061d3496550454 0x217e08944d558f4114840c018504279d71b65a6171c828930b38d 0x83210572c95951421dd28f3406c418e7d18928034d951e71061a 0xb80934458344018179b6851ca30250e4e17557225cf6502187d2
  | 661206346 => indexedWitness 2 false 0x42062897cd08b80f01e75c6d24d140588e0c784c05761651a655 0xd2597565544c204518400345240f60c70869f7a12a03a22db1d7 0x217cf80d0160552970ce78b2546534121a244430521b09d60771a 0xc89f85510118044361c69240e2cf8167895194c708d20a5c56dd
  | 823512042 => indexedWitness 0 false 0x227e08461c51020c101d79c6d761a64920b28d30f3914165524d4 0x227e08555944d03d14840c004218520728930b38d75e71b65a617 0x1f88c04b1c948f44d41e38a2006dc10650215680385361d6955d9 0x211c989611044300504a08d19b65769562079471374e2cf20c7d2
  | 945880010 => indexedWitness 2 false 0x171840a26da0e060175f00772164578c34f39141558b288253512 0x1e49a58f5d375c45988720108028930b34e1850c45214206df615 0x1b32144021c1e00c53468932df1127815893d841a75508a397654 0x1581a48f1dc88804a08d1805107c92c35e14c431d6d661164539e
  | 1186400010 => indexedWitness 1 true 0xa32001d24b79b1421d220f34140418e8577d9883696713458554 0x93602db7856872823060401160d150e4e17227555cf65021849f 0x228217cd30f38824b2955175904524c30810051061de75961b71a 0x228217c61410801035135953d045271b79d61765a1c828938d30b
  | 1286636106 => indexedWitness 1 false 0x2089f8471851020c101d79c6d969760920b28d30f3914165524d4 0x217e28155944d148f4040c004218520728930b38d79d71b65a617 0xc2221533cd4910460de38a24470008b7d58568075d841d6d465a 0x202c93561110c00461ca30279b6857557223944e12187d25cf650
  | 1289710602 => indexedWitness 2 true 0x210030a48e4c10c644f6a084b62215f6c835d1de2544195dc595 0x104d43882823551110c10066dd5c559c2df49e1cc2583e16626a0 0x2285f8155175904534861c41420c004824b28c34f39961c6dd79a 0x2285f8010840c018571b79d61765a20724a30b34e5564d44523d0
  | 1382177386 => indexedWitness 2 false 0x1f8a084718510308101c6de75969760920a2cd30e3d14165524d4 0x217e08944d655148f4040c00421851c82892cc38d79d71b699617 0x227ca8084c74843c640b74e3057010805210d625735845e6d565a 0x2231f8445510c004620a08d75b1576541d35a025e71849a2cf40e
  | 1484456490 => indexedWitness 0 false 0xe30d3e16096e268b7410020d349559980a7177c87861d0505111 0x1a78d2475cb6d939d28f4034910047e282160c7081460814d4595 0xc2855e06e125f1a23500c705665a79c1157402143824d160b3d2 0x1871e68f2ce7504437d23081401160475e20a16c951980d5464ca
  | 1722332394 => indexedWitness 1 false 0x2285f80718510004309a6585dd79b70b28920d30f3914155924d4 0x2285f81148f4165544c310004218520728938d30b79d71b61765a 0x602231314749024e29c10204d7882c38147d684f5d845b75565a 0x2024d2d10d61000461ca08c79b15a21849f3d76507227553944e1
  | 1864406410 => indexedWitness 2 false 0x42062897cd08b84f01e75c6d24d140588e0c780c05761651a655 0xd6497565544c204518400345240f60c70869f7a12a03a22db1d7 0x207cf84d0160552970ce78b2546534121a244430521b09d60771a 0xc7e285510118044361c69240e2cf8167895194c708d20a5c56dd
  | 2040656106 => indexedWitness 1 true 0x93df6862881c47177922cc39955b74d8818028580d1153580414 0xd24b8173d941f48860344011618185339455d89c6de15a1ca302 0x41c81858833612c13945565dc6dd78a7c03098023d3499690458 0x1d68934f4124431004d45561850421d76cb64e2a085f7a270860c
  | 2244185322 => indexedWitness 1 true 0x50df68e1843cc7177911c009955b74184b80889825335058a494 0x934b8173d941f4886034401815846de15a3021ca55d89c853394 0x41881c58833612c13924d045c6dd78a8003097c23d7598695519 0x1d68d24f4124430041850815564d41d76cb64e2a07e17a270860c
  | 2431849802 => indexedWitness 1 true 0x935f7462881c461b6922ce31e59764f88184281c0d1153540414 0xd2c98127c86173d94110c011618139485355d89c6de15a1ca302 0xe34030f88a1200c919455759e75b7027c814184b1d3499690458 0x1d25a35244f4031005135561850427a285f21c60c1d72db64e2a0
  | 2442221994 => indexedWitness 2 false 0x228607da6585db71e74e3cc34a2c82400430841461d5593490454 0x228607d85d969e75c6c51801030425564d44523d01c824a30b34e 0xa3090077036c82cf7825e088656135f40405239315a756511619 0x1341439715d6c600154444320a08d6093e166281a7921cc7162df
  | 2690240362 => indexedWitness 1 true 0x1202580c15da34b3d008714848c38685d89b7ca7156514de594 0xb36024230729a15e6c11800d11165cf6506087d250e4e1755722 0x1f8218830810061c51104534945565cf38c34920b29b71865e75a 0x1f8218820451800c43d045251355638d2cc20728965a61779d71b
  | 2710520234 => indexedWitness 2 false 0x2281f8585da65b71e7471851020c004824a2cc34f3955914124d4 0x227e18185d969c6de74518004210320724a2cc34e5955134523d0 0xa3081036c67092ce7874e180246235f5001563d705a752415658 0x1051339715b74604020a08d5444432583e16626a059c2df7921cc
  | 2868700138 => indexedWitness 1 true 0x401f21b1c571d34a3d118304948c38289785980b6967904d8554 0xd2c980569b7872823060400d15845cf65021849f75572250e4e1 0x207e284920b28c34f3924d14145565c30800451061dd79865b71a 0x207e28451810800c43d045255651361765a71b79d1c828938d2cc
  | 3186998474 => indexedWitness 2 true 0x210030a48f4c10c744e6207cb6a21616c835d19e25441765c595 0x103944c82823510d51010066dd5c57162df49e1cc6093e16626a0 0x2085f8955175904534820c10061c414824a2cc34e3d961b71d79a 0x1f86280108310018571b79d61765a1c824a2cc34e4523d0556513
  | 3187854602 => indexedWitness 1 true 0x77560555066420dc4d142229881e35739b84800b49a3c531f244 0x142d10908583066d23a079d5c759514d3c321304a89c10065a7c9 0x331e41b68512044b5d360134228e58089d24f7d565c192848507 0xd0da26030679d1d55cf20158465f2904e16112c200571b89250e
  | 3312703146 => indexedWitness 2 true 0x208487ca6065c534768948c3844400c176209b2dc3d565341e594 0xc8627c234829715d6c11801154431d365425e5a061c6923cb390 0x2181f8830810051071945565d24d044d30e3c920a2db71961e75a 0x1f8a18020451801034d45564523d02cc38d1c828961769979d71b
  | 3534101898 => indexedWitness 1 false 0x218227c004308510718d30f38824a2da6585db71e750453495594 0x208a17c81c928e34c2c10801031465135953d045261769971b75e 0x87c28503054521c335688b3e050904611b01d28e7984d755c699 0x157d28472823010061160d115a6de4c85dd50942264e70d6203cb
  | 3637944202 => indexedWitness 2 true 0x600430948f4c51c240e6227c86a10606ca35d0de2d445765c595 0x1440e4c82823510d51010066dd1577162df1cc7926626a02583e1 0x217e08945575924d14030810061c414824b28c34e3d961b71d79a 0x1f8a084108310018571b75e65a6171c824a30b34e4523d0595513
  | 3665193802 => indexedWitness 0 false 0x2181f89c6de75a6585ce3cd30824b2841471800420d6553491414 0x1f8a181c6de75a6585c614010308155651340f45230b34e1c824a 0x1a27cb24f7877036d720486051504548235030e29d696653458 0x204d27db1995c50c058441108d04a7082c97877556a139460c3e2
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket11 : Nat → ModelWitness
  | 230375819 => indexedWitness 1 false 0x82c42897ce06218d0985d96924d140780c00584f0db71551d796 0x1a24d74108519351654010345240f21c60c85f7a23992a01d76cb 0x31e254800224a4d645b04419465240584d7ce8173dd2dc60c79a 0x203492c11845804432187d26505cf1ca30215a6de85339489c55d
  | 263824075 => indexedWitness 2 false 0x217e089b71e7596985c30810061c414824a2cc34e3d65504524d4 0x1f8a085c6dd7996985c61400420c41c824a2cc34e4523d0595513 0x600430974f7851c26ce4627c84e106050a3560d72da710495658 0x1440e4db7455c604020a08d4435447162df1cc7926626a02583e1
  | 553557803 => indexedWitness 2 true 0x210120e4cb4800c744a61f88f6a116074c25b19c35441765e595 0x1340e5023482910d510100675b5c549e1cc7162df6093e166281a 0x218a07d75955104534820c00461c414c34f38824a2d961b71e75a 0x218a07c204310018579d71b61765a30b34e1c824a4523d05564d4
  | 974770699 => indexedWitness 1 false 0x228217c71851000430985da65b71d78b28920d30f3914155924d4 0x228217cf4114944d654310004218520728938d30b79d71b61765a 0x212021304349034a39b00614974c3c78547d688b5d845c79565a 0x93602c34445800461ca08c79b15a3d765021849f3944e1722755
  | 1113837227 => indexedWitness 1 false 0x1f8628010030861c511761a65b71d78b28824d30f3904555924d4 0x2085f88f4114944d558310004214620728938d2cc65a61771b79d 0x11f2500c145334b3db08714874c38681489684a5d849c79565a 0xb24d8034445800461ca08c6856de5cf6506087d250e4e1755722
  | 1332503723 => indexedWitness 1 true 0x935f6462881c47177922ce31a55b74f8818428180d1153580414 0xd2c98173d94127c860344011618139485355d89c6de15a1ca302 0x61481078833202c139455759c6dd78a7c03498423d3499690458 0x1d25a34f4124431005135561850421d72db64e2a07a285f70860c
  | 2003071947 => indexedWitness 1 false 0x207e284920b28e3cd31d79c6d76196830800451061d24d6550454 0x207e28555944cf4114840c014604265a61771b79d1c828938d2cc 0xc21f0143cd5571421de38b2416c418a8908528034d959d71161a 0xd2c98161034401816856de1ca08c75572250e4e15cf65021849f
  | 2341890955 => indexedWitness 0 false 0x217e280824b28e3cd31e75c6d761a6451071830810124d6551414 0x2089f8565544d03d14840c014608165a61771b75e30b38d289207 0x2088e04b18954d5cf59e30a2006dc1074831518427d465d693418 0x212621d61104431406576c608d28162069579471339d2cf3087d2
  | 2465349995 => indexedWitness 2 true 0xa3081024074492cf4c67a084372235f5c015939a05449d6d8556 0x104d43951110c82823400465c56dd6093e16626a07162df49e1cc 0x2285f81141349455758f38c34a2c824004308414719865e75b71a 0x2285f8040c108014661765a71b79d5954d44523d020724a30b34e
  | 3126840939 => indexedWitness 1 false 0x217e280100308414719a6585db71d78b28824d30f3904555924d4 0x2089f84f4114965544c310004214620728938d2cc61765a71b79d 0x601f21014745234b3dc10304974c38289481684a5d84db79565a 0xd24b8034561000461ca08c15a6de5cf65060849f72275550e4e1
  | 3322807371 => indexedWitness 1 false 0x980c0124d14185da64438b8881e108a14d0df0463d455c6de756 0x134212820440d85da64014675e71b1d532050e8924483562cf25f 0x227d68595d261b00614b04709426045510e0cc41335a70a20f79d 0x227d084100568679b76039221c3c908c1ca5844435185cd2d3559
  | 3397286475 => indexedWitness 0 false 0xd38f3207095e278b68100309349655d84a61b7c86441505061d1 0x1a35e25939d2971cb6d03c349100482189f60c708042146513595 0x608d5a176005f3a21d02cf25765a71e3156c801410a491603153 0x1879c68e74f2d044349f30800511651980d5464ca5e20470a16c9
  | 3854583115 => indexedWitness 2 false 0x227e181761a65d79c6c71851020c004824a2cc34f3955914124d4 0x2281f8596985dc6dd78518004210320724a2cc34e5955134523d0 0xe20d1016c670c3ca7474e284046025f5021562d70da792415658 0x144d03855db74604020a08d54444366281a2583e159c2df1cc792
  | 4032285419 => indexedWitness 1 false 0xc3c038d88a1610c919b71d7934904427c810180b1da656517615 0x1d6893535155861410840034913d085f7a221c60c1d76cb64e2a0 0x93df5c62881c44544dd2cc39665048d8818028550dc15e6006da 0xd24b8045860404437d22185cf65085339455d89c6de15a1ca302
  | 4046849803 => indexedWitness 2 false 0x2285f80718510100309761a65d79b70d30e3cb288251415593494 0x2285f81148f4144d55831000811852cc38d2891c879d71b617699 0x1f8008424cf48c1ce4416c610d7882895a22d50d415841c75765a 0xc7e18910c454004608d28875b5c571849a2cf3906541d325e5a0
  | 4072114283 => indexedWitness 1 true 0x1202590c169834a39008614848c3c77dc89d84b7955d14db594 0xb26034728c09b79a1411800d11163d76502187d23944e1755722 0x1f8a18051071820c10104534945565c920a2cd30f39c6d865d79a 0x2181f8810861400c43d04525135562072892cc38d71b79d65a617
  | 4085603659 => indexedWitness 1 false 0x1e8572565534861c510d69c81d3df29b3182e220e654443081010 0xa8534224943951cc81e74671b14044858d2cf7c965a617103081 0xe05b31a7166532031461cb85e34055d8023df51711848a889411 0x34cd29239d81e6c621c3c96850012e245f5040995565c760c850
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket12 : Nat → ModelWitness
  | 41562092 => indexedWitness 2 false 0x2181f89c6de75761a64a2c920e3cc3400430841461d65524d0454 0x1f8a181c6de7585d96861400c40424523d05565131c824a30b34e 0x210030b74f7810c670e5617ca5e21604083521d325a6d4591619 0x1050e4db75714600144354420a08d7162df7921cc2583e16626a0
  | 606961068 => indexedWitness 1 false 0xa19175250d32178261c5891cb0c45c889004581a55339b7c064f 0xd6890d97d61080573d51dd19e80c00571b4a250e4e12904582c2 0xb4d835968a58e3d16dd7a11958920540908043077170c901f148 0x1150b0955875dd7a019b48e85060c65a7c989c10021304a14d3c3
  | 1391223404 => indexedWitness 0 true 0x217c804d14f64b5c961228c3804111847021dd80389a55351b796 0x788984128d0866d76401431164117137946956202cf74e20c7d2 0x2089f8461c51000430945565d04524cb28920d30f39c6d961d79a 0x217e28010861401034d45563d045220728938d30b75e71b61765a
  | 1786307340 => indexedWitness 0 false 0x2281f85a6585dc6de7420c100414718c34e3c824b295590453494 0x227e18185da65e75c6c51800810c42cc34e20724a40f452556513 0xc2a27c71436cb74f79110886049334958e05400219c690617559 0x204d27d76466c500308d04a41158460c3e26a13947877557082c9
  | 1888522060 => indexedWitness 1 true 0x2181989569b5900861490c70172df79810e04c75c35444828f4d2 0x1f8a140f24871d80e49b78604015a08c1ca4435845185cd5592d3 0x7c431b71d7904534881838412e23c22453a034a1da614557599 0x104ca85b71d7860050810c461765a3cb25f4483561d532050e4a2
  | 1938870252 => indexedWitness 1 false 0xa24420b7ce02118d09c6de7524d140780c04588f0d7616519695 0x968d7544d654108518400345240f21c60c7a285f3992a01d72db 0xb36250020a0424d645d24e31565240f8458067d71db0de60471a 0x2034b24458118044321849f6505cf39485389c55d1ca30215a6de
  | 2656284300 => indexedWitness 2 false 0x2281f85c6de75761a6461c51020c004824a2cc34e3d65514124d4 0x227e181c6de7585d96861400421031c824a2cc34e5565134523d0 0x210030b74e7810c670f4e180a46215f5083561d725a6d2415658 0x1051339b75714604020a08d54444359c2df7921cc2583e16626a0
  | 2782470380 => indexedWitness 1 true 0x832105c2c96de14219228e3404041cf81a8977c3616753459554 0xb80d25a15e6cc0872860401160d13944e17557223d76502187d2 0x1f86088b28920e3cd3145575904524c51061c10020dd79961c6da 0x1f8608851820401035135563d045265a61779d71b2cc38d1c8289
  | 3876142892 => indexedWitness 2 true 0xa3090054434082cf4c27a188472035f5c605939a1d449d6d8556 0x135103951110c82823400465c575b6093e166281a1cc7927162df 0x228217d24d141455758e3cc34a2c82400430841461d865e75b71a 0x228217c40c108014661765a75e71b5564d44523d01c824a30b34e
  | 4144322316 => indexedWitness 2 false 0x228217d96985db71e7461c41420c004824b28c34e3d55914124d4 0x228217d85d969d79c6c51800421031c824a30b34e5564d44523d0 0xa3090057026c82ce7834e188446035f5060563d71da752415658 0x1351039715d6c604020a08d5444432583e166281a1cc79259c2df
  | 4213376076 => indexedWitness 1 true 0x70e170c10634e69d61114009b5995c180b7c889e2533d054a494 0x980d2c861f4994173d10c018158415a6de3021ca89c55d853394 0x82842c980f0621cd09349045d79c6c684c0057ce0d65d8695519 0x1a35d2514903c30041460815954d470860c7e17a264e2a01d76cb
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket13 : Nat → ModelWitness
  | 151040749 => indexedWitness 1 true 0xd2e060438c1467997133c829755d6c98437c089a0511d2582414 0x93602d94173c861f48344058418155d89c85339415a6de3021ca 0x8c0c18472623c52965d455b71e74e80420d7c62d24d9691418 0x1a74d2503d14831005564d414608164e2a01d76cb70860c7e17a2
  | 360459021 => indexedWitness 0 false 0x2285f8041471820c101761969b71e74920b28f38d3114155924d4 0x2285f8103d149351558310004218528920730b38d71b75e65a617 0x1f8002453c74c344141b08418875e30e50a35784b89261c695599 0x726189044458300528108d6c665774e2cf20c7d2713794695620
  | 509064621 => indexedWitness 1 false 0x82842c984f0621cd0996976124d140680c0057ce0dd79551c6d6 0x1a74d24518205559350010345240f70860c7e17a264e2a01d76cb 0x50e054c18434e4d645c1c009465240184b7c889725e3db60a75a 0x93602c60561004432187d26505cf15a6de3021ca55d89c853394
  | 1229363917 => indexedWitness 1 true 0x602021d14779b34a3d110304948c3828977d984b6967104d8554 0xd2602db7856872823060400d15845cf65021849f72275550e4e1 0x227e180d30f38824b2934914145565c30810051061de75865b71a 0x2281f8461410800c43d045259551371b79d61765a1c828938d30b
  | 1270348109 => indexedWitness 2 false 0x227e181b71e7596985cf38d30a2c82400420c4147196553490454 0x2281f85c6dd7996985c61401030425955134523d020724a2cc34e 0x600530974f7841c36ce5e284856005f40a3520932da716511619 0x144d039b7455c600154444320a08d7162df1cc79266281a6093e1
  | 1448268941 => indexedWitness 2 true 0xa3081024064492cf4c771f8037a236164015739805449b75a556 0x103935110d51023482800465c56dd6093e16626a059c2df49e1cc 0x2089f85141349455758b28824e3cc3441461c004309865d79c6da 0x217e280310204014661765a71b79d4523d05954d42cc34e20724a
  | 1933866189 => indexedWitness 1 false 0x207e18830810061c511d79c6d761968f38c34920a2d0456553494 0x1f8228555944cf4114840c008114638d2cc1c828965a61779d71b 0xc2200113cd4131421de38b2416c418a8968547c355849d71765a 0xd2e025610344004608c1ca68579b75572250e4e15cf65021849f
  | 2057840333 => indexedWitness 1 false 0xcc08184626238529761969045348f7c420d8072dd79551b716 0x1a74934518109351558010340f4523992a01d76cb21c60c85f7a2 0x11e044c08034e5d255b0c41906165058897ca8532de3dc64875a 0xd2602c60445800d16505cf2187d215a6de1ca30285339455d89c
  | 2307169421 => indexedWitness 1 false 0x218a07c71851020c10185da65b71d78920b28d30f3914155924d4 0x218a07cf4114944d654310004218520728930b38d79d71b65a617 0x212121304349134a39b00614974c3c77d581688b5d841c79465a 0x980b3434445800461ca30279b6853d765021849f3944e1722755
  | 2881116525 => indexedWitness 2 false 0x217e089761a65d79c6c30810061c414824a2cc34f3955904524d4 0x1f8a08596985dc6dd7851800420c420724a2cc34e4523d0595513 0xe20c1016c770d3cb7464627c04e12605021562970da790495658 0x1440e4c55db74604020a08d4435446626a06093e17162df1cc792
  | 2984732749 => indexedWitness 0 true 0xe20376145f2e20203d81411de5944d009c48629b30465754935a 0x1a7987127cc2001561110d03cb74e5e20476c90a14ca54680d519 0xd3ce32048855f40a5c20c101e75865188b51384958511b6861dc 0xd25e6924401033d05c76cb29d39986089f31821c042185556513
  | 3089177421 => indexedWitness 2 true 0x210030a48f4c10c744e61f80b6a216174835b19c25441765e595 0x103935023482910d51010066dd5c57162df49e1cc6093e16626a0 0x2089f8555175904534820c00461c414c34f38824a2d961b71e75a 0x217e280204310018571b79d61765a30b34e1c824a4523d05564d4
  | 3140120557 => indexedWitness 1 false 0x204c0037c62213852985da65045348f80424d8872db71551d796 0x968d7410851944d654010340f4523992a01d72db21c60c7a285f 0x316240800224a5d255b04611161650784d80e7d33dd2dc64c79a 0x2034b2411845800d16505cf21849f1ca30215a6de39485389c55d
  | 3254508173 => indexedWitness 1 true 0xb3e260020a04279971224c39755d6cd8077c485a1500d3586454 0x2024d2d94173c861f48344011604685339489c55d3021ca15a6de 0x8c0c17c62623852955165db71e74f84420d8072d0459693498 0x1a3497503d14831004d45950811463992a01d76cb21c60c7e17a2
  | 3268814381 => indexedWitness 0 true 0x218f7a249f1603210d824d2dd59441339c44a11b008697547059 0x1e61a71f48c2050161110d039d2cf80d5194ca5460a16c95e2047 0xe34c3df5084a158a44308101e75961788b4d580940719b68511c 0xd68979244010340f39929d2db5c77e286031821c185081595513
  | 3269638157 => indexedWitness 1 false 0xe34030f88a1200c919b71e7534904427c814184b1da656517615 0x1d25a3544d55861410840034913d07a285f21c60c1d72db64e2a0 0x935f5862881c44544dd2ce31765048f8818428150dc15e6006da 0xd2c980458604044349f2185cf65039485355d89c6de15a1ca302
  | 3499261357 => indexedWitness 1 true 0x11616cc08034e69d6100c611c5995c788980a7de2d33d1548494 0xd80b2486127d94173d10c018111615a6de1ca30239485355d89c 0xa24420b80e02118d09045349d79c6c77cc04588f0d65d8694559 0x969d3514903c300414604251355621c60c7a285f3992a01d72db
  | 3697210669 => indexedWitness 2 false 0x2189f80d30f38b28921761a65d79b7010020c7184153495590454 0x2189f81148f4144d558310018504271b79d6996172891c82cc38d 0x207c084258f5cc1ce5016c610d7882c94222930d215955c75161a 0xc7e28510c45401816dd15728808d71849a3cb3906541d325e5a0
  | 3855631245 => indexedWitness 1 true 0xc22001c3cd6dd1431d338a24140418b8998577c261679245a554 0xd2e024569e6c23072860405840d17557223944e15cf65060849f 0x207e188b28920c34f3965d55104524c71841410020dd79961c6da 0x1f8228451820401035565133d045261765a79d71b38d2cc1c8289
  | 3905332077 => indexedWitness 0 false 0x2285f8041471820c101b71d79761a64920b28f38d3114165524d4 0x2285f8135155903d14840c004218528920730b38d71b75e65a617 0x1f80804d1cf4cb44941d28c3806dc10650215784389261e695599 0x726188459044300528108d6c665771379469562074e2cf20c7d2
  | 3912910093 => indexedWitness 1 false 0x2281f84f38d30824b29e75c6d9697603081005107193496550454 0x227e18165544d148f4040c018504279d71b61765a20728938d30b 0xe22211734f5940460de30b24570008a8507d28074d955d6d161a 0x203492d61110c018179b15a1ca08c72275550e4e121849f5cf650
  | 3948617645 => indexedWitness 1 true 0x11606ce0803cc69d6100c611c5995c788984a7de2d3351548494 0xd2e02486127d94173d10c01811166de15a1ca30239485355d89c 0xa24420b84e02018d09045349d79c6c77cc04588f0d7598694559 0x975a3514903c300418504251355621c60c7a285f3992a01d72db
  | 4182651245 => indexedWitness 1 true 0xf7562d550e64825c4534a101881e15719b88228141a1cd11f0cc 0xb5110908583066d23a079d5955c789c1007c965a14d3c304a213 0x335e55b68415f50b4d764130228f48089d24e81061c1d6848446 0xd0c96a030679d5475847d95cf04840a8536112c21406dc89250e
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket14 : Nat → ModelWitness
  | 260876398 => indexedWitness 1 false 0x1f82284920b28e3cd31761a65b71d7830800451071924d5590454 0x207e188f4114944d558310014604265a61771b79d20728938d2cc 0x11f2540c155734a3db08714874c38685089280b4d959c79161a 0xb3498034445801816856de1ca08c5cf6502187d250e4e1755722
  | 344283086 => indexedWitness 1 false 0x1f86088b28920e3cd31b71e7576196851061c10020d24d6551414 0x1f8608944d558f4114840c014608165a61779d71b2cc38d1c8289 0x83210552c951714219d28e3406c41cf8138907c345959e71261a 0xb80d24458344018168579b3021ca3944e17557223d76502187d2
  | 384058350 => indexedWitness 1 true 0x42521944db59800a30f3838511c87907cb16075c3555c288165a 0x34ca34f24870005a15b19e76048e5951d731885045f2e2504099 0x1289435865d7820c10095d18132df3902153e130a59a6c718511c 0x2129341b70014675e5473204a250e2cf7c944858d10308165a617
  | 762126894 => indexedWitness 2 true 0xa3090054424082ce4c36a188462035f6c605d3de1d44995dc595 0x135103882823551110c10065c575b2583e166281a1cc79259c2df 0x228217d24d14145575861c41420c004824b28c34e3d865c6dd79a 0x228217c10840c014661765a75e71b1c824a30b34e5564d44523d0
  | 1074506222 => indexedWitness 2 true 0x210120d4cb4800c744a7a188c72015f5ce25919a3d441d6d8556 0x135103951110c828234004675b5c51cc7927162df6093e166281a 0x228217d65d551045348e3cc34a2c82400430841461d961e75b71a 0x228217c40c108018575e71b61765a5564d44523d01c824a30b34e
  | 1429125422 => indexedWitness 2 false 0x227e181b71e7596985c71851020c004824a2cc34f3965514124d4 0x2281f85c6dd7996985c614004210320724a2cc34e5955134523d0 0x600530974e7841c26cf4e284846005f50a3560d72da712415658 0x144d039b7455c604020a08d54444359c2df1cc79266281a2583e1
  | 1473243918 => indexedWitness 1 false 0x82842c97ce06218d09c6dd7924d140784c00580f0d761651a655 0x1a34975351654204518400345240f21c60c7e17a23992a01d76cb 0xb3e254020a0424d645d24c39465240d8077c485715b0de60671a 0x2024d2c45811804432187d26505cf85339489c55d3021ca15a6de
  | 1598895950 => indexedWitness 2 true 0x210030a48f4c10c644e7207cb7a21615c83591da25441b758556 0x103944d10d51082823400466dd5c57162df49e1cc2583e16626a0 0x2085f89551759045348a2c920e3cc3400430841461d961d79b71a 0x1f86280310108018571b79d61765a4523d05565131c824a30b34e
  | 1845016750 => indexedWitness 1 false 0x1d8973565524c20c100969c81e2df39b2183e130a654407185111 0x212934128943951cc81e7466dc0052cf7c944858d10308165a617 0xc05b39a71465120210718b85e3c05dd7c336059515840a889493 0x34ca35239d81e6c63c921c00168545f2e25040995951d7318850
  | 2760277038 => indexedWitness 0 true 0x2180804f10d6cb74979228e3004111856831d77c289c593519615 0x78a12576466cd0812850031164117947136956202cf39d3087d2 0x2085f88a2c920c34f3945575904524c718510100309d79961c6da 0x1f8628051820401035135563d045261765a75e71b38d30b207289
  | 3245647598 => indexedWitness 1 true 0xc22101c3cd6dd1431d338a24140418b8998177c261679245a554 0xd80b24569e6c23072860405840d17557223944e15cf65060849f 0x217e088b28920c34f3965d55104524c71851010020dd79961c6da 0x1f8a08451820401035565133d045261765a79d71b38d30b1c8289
  | 3277843918 => indexedWitness 1 true 0x62521144d955e00b38d30385114861080a1df5da3d67428816dc 0x34cd29a14004870f2466de76048e1d759560c8502e245f504099 0x1385405865c6ce3cd3055918121df0901150e20065da78b28921d 0xa85340501c6c675e1d532089250e65a61710308144858d2cf7c9
  | 3729681454 => indexedWitness 1 false 0x1f8a180d30f38a2c921761a65b71d7810020c5107193495590454 0x2181f88f4114944d558310018504271b79d65a6172072892cc38d 0x1202560c15d534a3db08714874c3867d189284b4d951c79061a 0xb2603434445801816de6851ca3025cf6502187d250e4e1755722
  | 3759054862 => indexedWitness 1 false 0x217e088b28920c34f39d79c6d76196871851010020d24d6551414 0x1f8a08555944cf4114840c014608161765a79d71b38d30b1c8289 0xc2210153cd5161431de38a2416c418b8928107c24595dd71361a 0xd80b25610344018115a79b08c1ca7557223944e15cf65060849f
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket15 : Nat → ModelWitness
  | 87137487 => indexedWitness 0 true 0x2188624338170578775110200849330f64b35880a7db59051a5d5 0x218891d95db18234a04500341158439d2cf3087d2620695794713 0x207e284824b28e3cd31349141455758510718308101d79865c6da 0x207e28451820400c440f45259551365a61771b75e30b38d289207
  | 358830863 => indexedWitness 1 true 0x2181d8967975500861490c701b2df69c10e04c65835444828f4d2 0x1f8a141d80e48f24871e6c604015a08c1ca4435845185cd5592d3 0x87cc11d79b71045348038b8490e218a04d1e01423da614557599 0x104ca85d79b7060050810c461765a1d532050e4a22cf25f448356
  | 652392399 => indexedWitness 2 true 0x210030b48e4c10c644f6a180a62215f6c835d1de2544195dc595 0x105133882823551110c10066dd5c559c2df7921cc2583e16626a0 0x2281f8555175904534861c51020c004824b28c34f39961c6dd79a 0x227e18010840c018571b79d61765a20724a30b34e5565134523d0
  | 901366543 => indexedWitness 1 false 0x1f8218830810061c511b71e75761968f38c34920a2d0456553494 0x1f8218944d558f4114840c008114638d2cc1c828965a61779d71b 0x83200512c941314319d28f3406c41ce8568947c255849e71765a 0xb36024458344004608c1ca68579b50e4e17557223d76506087d2
  | 1011529103 => indexedWitness 2 true 0xa3090064434082cf4c261f8876a136074405b39c15449765e595 0x1340e5023482910d51010065c575b6093e166281a49e1cc7162df 0x218a07d349141455758308004718414c34e3c824b29865b71e75a 0x218a07c204310014661765a79d71b2cc34e20724a4913d05954d4
  | 1442925295 => indexedWitness 1 false 0xa15165250e3e168271854910b0c76c889004681e5933577c074c 0xd6890c80573d97d610755d19e80c6dc1404a250e40a8534582c2 0x34981596825c61d175b72139589325429080c10f7962c121f340 0x1150b0875d559d7a06c648e42160c21304a14d3c365a7c989c100
  | 1651842831 => indexedWitness 1 true 0xf79625550e68a2dc4534a209881d15719b8402034191cd11f04c 0x142d10a141831b1923a079d5955c789c10065a7c914d3c321304a 0x33de51b6861e054b4d764138228d48089d24c7d161c156848404 0xd0da26030679d54758465f5cf20185340a6112c26dc14089250e
  | 2102512303 => indexedWitness 0 false 0x2281f85a6585dc6de74e3cd30824b2841461c0043095593491414 0x227e18185da65e75c6c518010308155651340f4522cc34e20724a 0xc2a27c71436cb74e79710886051534948f05000219c696653458 0x204d27d76466c50c058441108d04a3183e26a13947877557082c9
  | 2711300463 => indexedWitness 1 false 0x2089f8471851020c10196985dd79b70920b28d30e3d14155924d4 0x217e281148f4155944c31000421851c828930b38d79d71b65a617 0x40223531c549124e29c18304c7882c27d585680f5d841b75465a 0x202c93510d61000461ca30279b6852187d23d765075572250e4e1
  | 2785059727 => indexedWitness 2 true 0x210030b48f4c10c644e7217ca7a21605c83591da25441b758556 0x1050e4d10d51082823400466dd5c57162df7921cc2583e16626a0 0x2181f89551759045348a2c920e3cc3400430841461d961d79b71a 0x1f8a180310108018571b79d61765a4523d05565131c824a30b34e
  | 2860337199 => indexedWitness 1 false 0x204c0038472203c529b71e75045348e7c424d8862da656517615 0x975a3544d558614108400340f45264e2a01d72db70860c7a285f 0x93604062881c45d255d2ce31161650f8818427d30dc15e6406da 0xd2e02445860400d16505cf21849f39485355d89c6de15a1ca302
  | 2942672527 => indexedWitness 2 true 0xa3081034064492ce4c76a180262235f6c015d3de0544995dc595 0x105133882823551110c10065c56dd2583e16626a059c2df7921cc 0x2281f8514134945575871851020c004824b28c34f39865c6dd79a 0x227e18010840c014661765a71b79d20724a30b34e5955134523d0
  | 3271519663 => indexedWitness 1 true 0x7ca81710d61938b15d8831e16c124f31221008645569e713516 0x1549f84458344569b78018108c1ca39970d6203cb4c85dd509422 0x208627c00430851061cd30f38824a2d759551045349b71e75961a 0x208627c40c518008138d30b20724a5135953d04525d869971b75e
  | 3416410607 => indexedWitness 1 false 0x1b8971d655044a2c920165e85c0e011d01815f18269448d30f393 0x214d029439288754c81e7460056dc08110365a6177c92cf44858d 0x805b29a7106153021c414f81d2c049e7c32624d119950e84d5d6 0xa0d334e49d81e19b04068524f21c50409945f2e25c7556318850
  | 3748766223 => indexedWitness 1 true 0x70e160c10634e79971114009755d6c180b7c889a2533d058a494 0x980d2d94173c861f48344018158415a6de3021ca89c55d853394 0x8c0c18072623c529349045b71e74e84420d7c62d65d8695519 0x1a35d2503d14830041460815954d464e2a01d76cb70860c7e17a2
  | 3848023695 => indexedWitness 2 false 0x1f8a084f38d30b2892185da65d79b7010020c51061d3495590454 0x217e089148f4144d654310018504279d71b6996171c82892cc38d 0x227c28005cf58c1ce5036c610d7892c842129205315955c75161a 0x2231f8510c454018175b15720a08d71849a3cb40e6541d35a025e
  | 3902568175 => indexedWitness 2 false 0x217e089b71e7596985ca2c920f38c3400420c41461d65524d0454 0x1f8a085c6dd7996985c61400c40424913d05565131c824a2cc34e 0x600430974f7851c36ce5627c85e106040a3520932da714591619 0x1440e4db7455c600144354420a08d7162df1cc7926626a06093e1
  | 3910463407 => indexedWitness 2 false 0x2281f85c6de75761a64e3cd30a2c82400420c41461d6553490454 0x227e181c6de7585d96861401030425565134523d01c824a2cc34e 0x210030b74f7810c770e5e180a56215f40835219325a6d6511619 0x1051339b75714600154444320a08d7162df7921cc6093e16626a0
  | 4053741967 => indexedWitness 0 true 0x40a27cf34b48340745830086065a14174625b20a39351755e716 0x204d27c23412904561000c519b5d97877557082c960c3e26a1394 0x2281f8575955114134820c10041461cc34f38824a2d961b71e75a 0x227e180204310018579d71b61769930b34e1c824a3d0452556513
  | 4136583919 => indexedWitness 1 true 0x218027d00c74522cf35728e2406a214131e21b1067144d865d595 0x108a17cc0872910c458100615a6de6145cd6554cb7083c9760392 0x2085f8904534945575800430861c414c34e3c824b29865b71e75a 0x1f86280204310014661765a71b75e2cc34e20724a4523d0513556
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket16 : Nat → ModelWitness
  | 167512688 => indexedWitness 1 false 0xa24420b7ce02118d0985da6524d140780c04588f0db71551d796 0x968d7410851944d654010345240f21c60c7a285f3992a01d72db 0x316250800224a4d645b04611565240784d80e7d73dd2dc60c79a 0x2034b24118458044321849f6505cf1ca30215a6de39485389c55d
  | 177866096 => indexedWitness 2 true 0x210120e4cb4800c744a71f88f7a116064c25719835441b75a556 0x1340e5110d510234828004675b5c549e1cc7162df6093e166281a 0x218a07d759551045348a2c824e3cc3441471800420d961d79c6da 0x218a07c310204018579d71b61765a4523d05564d430b34e1c824a
  | 214040880 => indexedWitness 2 true 0xa3081024074492cf4c661f8436a236074015b39c05449765e595 0x104ce5023482910d51010065c56dd6093e16626a07162df49e1cc 0x2189f8114134945575830800461c414c34e3c824b29865b71e75a 0x2189f80204310014661765a71b79d2cc34e20724a4523d05954d4
  | 593190544 => indexedWitness 0 false 0x2181f89c6de75a6585c20c100414718c34f38824a2d6550453494 0x1f8a181c6de75a6585c61400810c430b34e1c824a40f452556513 0x1a27cb24f7877036d120486049304558235430e29d690617559 0x204d27db1995c500308d04a4115847082c97877556a139460c3e2
  | 943366000 => indexedWitness 1 true 0x11605ce0803cc7997100c611855d6c788984a7da2d3351588494 0xd2e02594173c86127c34401811166de15a1ca30239485355d89c 0x204c00384622038529045349b71e74f7c424d8872d7598694559 0x975a3503d14830041850425135563992a01d72db21c60c7a285f
  | 1169020656 => indexedWitness 2 true 0xe20c10140744d3cb4866227c06a12606c215d29e0d44d765c595 0x1440e4c82823510d51010061576dd6626a06093e17162df1cc792 0x217e08904534965d55030810061c414824a2cc34f39865b71d79a 0x1f8a084108310014665a61771b75e20724a2cc34e4523d0595513
  | 1208107152 => indexedWitness 2 true 0xa3081034074492cf4c67a180272235f5c015939a05449d6d8556 0x105133951110c82823400465c56dd6093e16626a07162df7921cc 0x2281f85141349455758f38d30a2c824004308414719865e75b71a 0x227e18040c108014661765a71b79d5955134523d020724a30b34e
  | 1680045808 => indexedWitness 1 false 0x207e28410030861c51196985db71d78b28824d30e3d04555924d4 0x207e284f4114955944c31000421461c828938d2cc65a61771b79d 0x401f2101c545334b39c18304974c3c289485680a5d849b79565a 0xd2c98034561000461ca08c6856de3d765060849f75572250e4e1
  | 1744619568 => indexedWitness 0 true 0x2188e04b1096cd78f75330a2004111856431d77c281c59251a615 0x218872595c66c23412850035844116206957947132cf39d3087d2 0x207e188a2c920e3cd3175955104524c510718100309d79961c6da 0x1f8228451820401035955133d045265a61775e71b30b38d207289
  | 1919350960 => indexedWitness 2 false 0x1f8a180510718308101c6de75969760920a2cf38c3514165524d4 0x2181f8944d655148f4040c00421852891c82cc38d71b79d699617 0x227ca8484874c43c640b74e3057010805200d725635845e6d565a 0x227cc8445510c004628808d6dd1576541d35a025e71849a2cf40e
  | 1970433520 => indexedWitness 0 true 0x83817a146235f0a02571431dd59449001c4c631b28469854f2d9 0x1c79869f48c2050045910d02cf74e0a16c90475e24ca54651980d 0xf34c3a04895a244a5010020de7586507cb5d384854719b68415c 0x1a25e3524401033d02db1d729d64e89f8603187081850424d4595
  | 2179472592 => indexedWitness 2 false 0x2281f8585da65b71e74f38d30a2c82400420c4147195593490454 0x227e18185d969c6de7451801030425955134523d020724a2cc34e 0xa3081036c77092cf7865e180256235f40015239305a756511619 0x1051339715b74600154444320a08d6093e16626a07162df7921cc
  | 3008114192 => indexedWitness 1 false 0x2281f84718510004309a6585dd79b70b28920d30f3914155924d4 0x227e181148f4165544c310004218520728938d30b79d71b61765a 0x602231314749024e29c10204d7882c38547d680f5d845b75565a 0x203492d10d61000461ca08c79b15a21849f3d76507227553944e1
  | 3080481072 => indexedWitness 1 true 0x42521944db59800a30f3838111c87907cb16175c3555c288165a 0x329334f24870005a15b19e76048e5951d731885045f2e2504099 0x1289435865d7820c10095d18532df3902153e030a59a6c718511c 0x214ca41b70014675e5473204a250e2cf7c944858d10308165a617
  | 3211129104 => indexedWitness 2 false 0x2189f80510718308101761a65d79b70920a2cf38c3514155924d4 0x2189f81148f4144d55831000421852891c82cc38d71b79d699617 0x207c084248f4cc1ce4016c610d7882895222d70d615845c75565a 0xc7e28510c454004628808d6dd15771849a2cf3906541d325e5a0
  | 3530688400 => indexedWitness 0 true 0x2088c04b1895cf68d65338a20041114774311b7c285855251e716 0x211e22423412995c66c014358441169562079471339d3cb3087d2 0x217e08820c10061c51165d551045348d30f38920b29b71961e75a 0x1f8a084204518010355651340f45230b38d20728965a61775e71b
  | 3623742544 => indexedWitness 1 true 0x831f0572c961a1421d228f34040418e81b89d84379565345c594 0xb24d80728231a15b7811801160d150e4e17557225cf6502187d2 0x1f8628010030861c51145575904524cb28824d30e3db71961d79a 0x2085f8810851801035135563d04521c828938d2cc65a61771b79d
  | 3788551856 => indexedWitness 1 true 0x77560555066420dc4d142229885e35739b80800b49a3c531f244 0x1444b0908583066d23a079d5c759514d3c321304a89c10065a7c9 0x231e41b68512144b5d360134328e58089d24f7d565c192808507 0xd68326030679d1d55cf20158465f2904e16112c200571b4a250e
  | 3809631152 => indexedWitness 1 true 0x602231e14775b24e2d110304d4c82828177d984f696710498554 0x2024d2de6c568728230604044358421849f5cf65072275550e4e1 0x2285f80f38d30824b2934914165d45430810051061de75865b71a 0x2285f8061410800c44523d059551379d71b61765a1c828938d30b
  | 3814547504 => indexedWitness 0 false 0x2281f85e75c6d85da64e3cd30824a2c41471800420d6553491414 0x227e181e75c6d85da6461401030815565133d045230b34e1c824a 0x40a27cf34b7436c771730086051514148625020a39e696653458 0x204d27c66d76450c058441108d04a7877557082c960c3e26a1394
  | 3873031600 => indexedWitness 0 false 0x227e180c34f38a2c92196985db71d781003087185113495590454 0x2281f84f4114955944c310018504271b75e65a61728920730b38d 0x1f8842433415c754551c18200875e3cc40a39384b81665b691498 0x212478904561031406c665728108d3cb74e20c7d2695620794713
  | 4101821424 => indexedWitness 0 false 0xd38f3217085e074b68308101349655e88a61b7c96441505061d1 0xd79a24e65d2971cb6d03c349100482189f60c21c042146595513 0x608f5a075f0613221d12cd25765a71e3956c801410a490603153 0x1869e70e74f2d044349f30800558480d5195464ca5e20470a16c9
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket17 : Nat → ModelWitness
  | 7891057 => indexedWitness 1 true 0x11e060e0803cc7997100c419755d6c58897ca85a2d3351588494 0xd2602d94173c861f4834401811166de15a1ca30285339455d89c 0xcc0818462623852904524db71e74f7c420d8072d7598694559 0x1a7493503d14830041850424d45563992a01d76cb21c60c85f7a2
  | 266213617 => indexedWitness 1 false 0x18042104534985da64c1838803e12c234529f24e1d455c6de756 0x134212820440d85da64014671b75e4483563cb25f1d532050e892 0x227d28584d665b00614b04709026055110e0cc51735a70a20f79d 0x227d08410056866de21c3c976039208c1ca5844435185cd2d3559
  | 405813393 => indexedWitness 0 true 0x2188e04b10960d68f65330a2004111c574319c8027d755251e6d6 0x218891c234a0595db1801435844116206957947133cb39d3087d2 0x207e28400430861c51175955104524cd30f38b28921b71961e75a 0x207e28420451801035955133d045230b38d28920765a61771b75e
  | 418357041 => indexedWitness 1 false 0x2189f80f38d30a2c921a6585dd79b7010030851061d3495590454 0x2189f81148f4165544c310018504279d71b65a6171c828930b38d 0x602231714759524e2dc10304d7882827d181284f4d951b75061a 0x2024b3510d610018179b6851ca30221849f5cf65072275550e4e1
  | 749706321 => indexedWitness 1 true 0x832105a2c965814219228f3404041ce7dc89d8037955d345b594 0xb80934728c09e6da1411801160d150e4e17557223d76502187d2 0x1f8a08471851020c10145575904524c920a2cd30e3dc6d961d79a 0x217e08810861401035135563d04521c82892cc38d79d71b65a617
  | 1167032401 => indexedWitness 1 false 0x1f8a084f38d30a2c921761a65b71d781003085107193495590454 0x217e088f4114944d558310018504279d71b65a61720728930b38d 0x1212570c159534a3db08714874c3867d189280b4d951c79061a 0xb80934344458018179b6851ca3025cf6502187d250e4e1755722
  | 1357647889 => indexedWitness 2 false 0x2085f8985da65b71e74b28920e3cc3400420c41471955924d0454 0x1f8628185d969c6de7451800c40424523d059551320724a2cc34e 0xa3081026c77092cf7865607c35e236140015239305a754591619 0x103944d715b74600144354420a08d6093e16626a07162df49e1cc
  | 1531828401 => indexedWitness 1 false 0x1989b15559044a2c920175885a0df19701c1e010279448f38d313 0x214ca40754c81289439d7860056dc10308165a6172cf7c944858d 0x425d19a79061500a3cc34381c1c84db7cb161491399502881597 0x329335d81239e19b0016853c921c5c755631885045f2e2504099
  | 1835435313 => indexedWitness 2 true 0xa3081024074492cf4c661f8036a236174015b39c05449765e595 0x103935023482910d51010065c56dd6093e16626a07162df49e1cc 0x2089f8514134945575830800461c414c34e3c824b29865b71e75a 0x217e280204310014661765a71b79d2cc34e20724a4523d05954d4
  | 2201937777 => indexedWitness 2 false 0x2085f8985da65b71e7430810061c414824a2cc34f3955904524d4 0x1f8628185d969c6de7451800420c420724a2cc34e4523d0595513 0xa3081026c77092cf7864607c34e236150015639705a750495658 0x103944d715b74604020a08d4435446093e16626a07162df49e1cc
  | 2224839185 => indexedWitness 1 true 0xf79625550e68a2dc4534a209885d15719b8002034191cd11f04c 0x1444b0a141831b1923a079d5955c789c10065a7c914d3c321304a 0x23de51b6861e154b4d764138328d48089d24c7d161c156808404 0xd68326030679d54758465f5cf20185340a6112c26dc1404a250e
  | 2353391985 => indexedWitness 1 false 0xa19179250d32074261c5891cb0c45c889004585955339b7c068f 0xd25a0df6561012173d51dd19e80c00571b4a250e4e12904582c2 0xb4d83d968a58c3516dd7a01158920540908463857170c901f1c8 0x112d40955875dd7a019b48e85060c7c965a89c10004a21314d3c3
  | 2415674353 => indexedWitness 2 true 0xe20c10140744d3cb4867a280072125f5c215929a0d44dd6d8556 0x144133951110c82823400461576dd6626a06093e17162df1cc792 0x227e08504534965d550f38d30a2c824004308414719865e75b71a 0x227e08440c108014665a61771b75e5955134523d020724a30b34e
  | 2450525681 => indexedWitness 0 true 0x2180804f18d5cb64969228e30041114778311b7c289855351d716 0x78a124d0812976466c014311641179471369562039d3cb3087d2 0x2085f8820c100414719455759045348f38d30920b29b71961e75a 0x1f86280204518010351355640f45238d30b20728961765a75e71b
  | 2671710193 => indexedWitness 1 false 0x208a17cd30f38a2c921c6de7576196810020c51061d3496550454 0x218227d44d654f4114840c018504271b79d65a6171c82892cc38d 0xa32001624b5d51421dd20f3416c418e7d18528834d951e71061a 0x92e03445834401816de6851ca30250e4e17227555cf65021849f
  | 3127802449 => indexedWitness 1 false 0xcc0817c62623852985d969045348f80420d8472db71551d796 0x1a24d74108519351654010340f4523992a01d76cb21c60c85f7a2 0x31e244800224a5d255b04419061650584d7ce8133dd2dc64c79a 0x203492c11845800d16505cf2187d21ca30215a6de85339489c55d
  | 3414197969 => indexedWitness 2 true 0x218087ca7066c534774948c3844400816620d72d83d679341a554 0xc8a17c55dd6c23482860401154431d365425e5a061c6922cf390 0x2085f88b28920f38d3145565d24d04451061c10020dd79961c6da 0x1f8628051820401034d45564523d069961779d71b2cc38d1c8289
  | 3492759121 => indexedWitness 2 true 0x218087ca6065c534764948c3844400c176209b2dc3d569341e594 0xc8a17c23482855dd6c11801154431d365425e5a061c6923cb390 0x2085f8830810071851145565d24d044d30e3c920a2db71961e75a 0x1f8628020451801034d45564523d02cc38d1c828969961779d71b
  | 3788383505 => indexedWitness 1 true 0x402235a1c565824e29118204c4c82c37dc85d80f7955d049b594 0x202c934728c09e6da1411804435842187d23d76507557223944e1 0x2089f8471851020c10124d14165d454920b28d30f39c6d865d79a 0x217e28010861400c44523d055651320728930b38d79d71b65a617
  | 3836980529 => indexedWitness 1 true 0xe22211e34f75c0460d330b24544008a7d88198476966d2417554 0x2024b35e6da14728c08604058444372275550e4e121849f5cf650 0x2189f80f38d30a2c92175955124d044100308510719e75961b71a 0x2189f8061410801035955134523d079d71b65a61720728930b38d
  | 3887826961 => indexedWitness 1 true 0x211f21704361a34b3d000714948c38681b85d88a7956514dc594 0x92cd80728231a15b7811800d11165cf65060849f50e4e1722755 0x208627c10030861c51114134945565cb28824d30f39b71865d79a 0x208627c10851800c43d045251359520728938d2cc65a61771b79d
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket18 : Nat → ModelWitness
  | 95380594 => indexedWitness 1 true 0x40202181c55d934b39118304948c3c289d85b7ca7156904de594 0xd2e024230728569e6c11800d15843d765060849f75572250e4e1 0x207e18830810041471924d14145565cf38c34920a2db71865e75a 0x1f8228420451800c43d045255651338d2cc1c828961765a79d71b
  | 190692114 => indexedWitness 1 true 0xa31f01b24b71e1421d220f34140418e817859883696753458554 0x92cd81a15b7872823060401160d150e4e17227555cf65021849f 0x208627c920b28e3cd3155175904524c30800451061dd79961b71a 0x208627c51810801035135953d045265a61771b79d1c828938d2cc
  | 226567250 => indexedWitness 1 false 0x208627c920b28e3cd31c6de7576196830800451061d24d6550454 0x208627d44d654f4114840c014604265a61771b79d1c828938d2cc 0xa31f01424b5571421dd20f3416c418e8108528834d959e71161a 0x92cd8045834401816856de1ca08c50e4e17227555cf65021849f
  | 552358706 => indexedWitness 2 true 0x228427c060e5cd14f64340418c4c92c87a029b05c1d569149d594 0x2284c7cd0882855dd6c118044311561c6923cb40e1d36545a025e 0x1f8218830810071851114124d65d454f38c34920a2db71865e75a 0x1f8218820451800c44523d04d459538d2cc1c828969961779d71b
  | 787664722 => indexedWitness 1 false 0x1e85705655140e3cd30565c81d1df09b1180e20066944cb289212 0xa85342249438754c81e74614071b65a61710308144858d2cf7c9 0xe05b31a71261720318510b85e34045d8023df4131d958a889515 0x34cd29239d81e19b68500121c3c92e245f5040991d759560c850
  | 971998130 => indexedWitness 1 false 0x1f8628010030861c511b71e75761968b28824d30e3d04565524d4 0x2085f8944d558f4114840c00421461c828938d2cc65a61771b79d 0x831f0502c94531421dd28f3406c418e8148968435d849e71565a 0xb24d8045834400461ca08c6856de50e4e17557225cf6502187d2
  | 1148959922 => indexedWitness 1 false 0x1f82284920b28e3cd31b71e7576196830800451061d24d6550454 0x207e18944d558f4114840c014604265a61771b79d1c828938d2cc 0x831f0542c95571421dd28f3406c418e8508928034d959e71161a 0xb3498045834401816856de1ca08c50e4e17557225cf6502187d2
  | 1150492018 => indexedWitness 2 true 0x1f84080278e74d14f70140418c4c82896622d80d71d66d149a554 0xc85f89d6d714234a20604044311561c6922cf3901d365425e5a0 0x2281f84f38d30920b2904524d65d45451061c308005e75865c6da 0x227e18061420400c44523d04d455679d71b6176992cc38d2891c8
  | 1240269138 => indexedWitness 2 true 0xa3081024064492ce4c76a084362235f6c015d3de0544995dc595 0x104d43882823551110c10065c56dd2583e16626a059c2df49e1cc 0x2285f8114134945575871841420c004824b28c34f39865c6dd79a 0x2285f8010840c014661765a71b79d20724a30b34e5954d44523d0
  | 1812823666 => indexedWitness 2 true 0xa3090074434082cf4c27a088672135f5c405939a15449d6d8556 0x134143951110c82823400465c575b6093e166281a7921cc7162df 0x228607d349141455758e3cc34a2c82400430841461d865e75b71a 0x228607c40c108014661765a79d71b5564d44523d01c824a30b34e
  | 1894671442 => indexedWitness 1 false 0x227e084f38d30824b29e75c6d76196830810051061d3496550454 0x227e08565544cf4114840c018504279d71b61765a1c828938d30b 0xe22101734f5941421de30b2416c418a8907d28034d955d71161a 0xd8092d610344018179b15a1ca08c72275550e4e15cf65021849f
  | 1933713490 => indexedWitness 1 true 0xe22211a34f6570460d330a24544008b85b7dd80779561241c594 0x203492c728231e6c56811805844437227553944e121849f5cf650 0x2281f8471851000430975955124d044b28920d30f39c6d961d79a 0x227e18010861401035955134523d020728938d30b79d71b61765a
  | 2046243506 => indexedWitness 2 false 0x620428984f08b80d01c6dd7924d140788c0c57ce05a6565185d5 0xd75925351654614204400345240f70860c69f7a13a22a02db1d7 0x217cb8891971d531614a74d3d46524130a044020139c11e6036da 0x1f88c8445460404437186923902cf4c75198167896dd5c508d20a
  | 2593744882 => indexedWitness 1 false 0x218227c824b28d30f3851071800420da6585db71d7924d1415594 0x208a17c720928e34c2c108014610361769971b75e5135953d0452 0x87c28543c555618339288b36040904711b01d28c7995d345c698 0x157d284728230118015a6de1160d17574c850942239970d6203cb
  | 2802111122 => indexedWitness 1 false 0x2085f8830810061c51196985dd79b70d30e3c920a2d0455593494 0x1f86281148f4155944c31000811462cc38d1c828965a61779d71b 0x40223511c541324f29c18304c7882c28178547ce55849b75665a 0x202cd2510d61000463021ca68579b6087d23d765075572250e4e1
  | 2826546770 => indexedWitness 1 false 0xa1115d250d32160379a54914b0867488900477dc5933998006cf 0xd6832573c80561197c755d19e80c00571b4a250e2904e16112c2 0x74980596865820d179c6e229585335439080800b7573c531f244 0x1444b0971d655d7a019b48e42160c14d3c321304a89c10065a7c9
  | 3116156690 => indexedWitness 1 true 0x602231e14775c24e2d110304d4c82827d881984f6966d0497554 0x2024b35e6da14728c08604044358421849f5cf65072275550e4e1 0x2189f80f38d30a2c92134914165d45410030851061de75865b71a 0x2189f8061410800c44523d059551379d71b65a6171c828930b38d
  | 3117932114 => indexedWitness 1 false 0x228607cd30f38824b29c6de7576196830810051061d3496550454 0x228607d44d654f4114840c018504271b79d61765a1c828938d30b 0xa32101624b5d41421dd20f3416c418e8107d28834d955e71161a 0x980d2c45834401816de15a1ca08c50e4e17227555cf65021849f
  | 3307247890 => indexedWitness 1 true 0x40223581c55da24f29118304c4c82c281e85b7ce71565049d594 0x202cd24c08729a15e6c11804435846087d23d765075572250e4e1 0x2085f8830810061c51124d14165d454d30f38920a2db71865e75a 0x1f8628020451800c44523d055651330b38d1c828965a61779d71b
  | 3374112338 => indexedWitness 1 false 0x2189f8071851020c101e75c6d969760920b28d30f3914165524d4 0x2189f8165544d148f4040c004218520728930b38d79d71b65a617 0xe22211334f4910460de30a24570008b7d58168475d841d6d465a 0x2024b3561110c00461ca30279b6857227553944e121849f5cf650
  | 3881204722 => indexedWitness 1 true 0x50df78e1843cc61b6911c009d59764184b80889c25335054a494 0x934b81f4886173d94110c01815846de15a3021ca55d89c853394 0xc3803cd88b1610c91924d045e75b7028081017ca1d7598695519 0x1d68d25244f4030041850815564d47e17a270860c1d76cb64e2a0
  | 3889761234 => indexedWitness 2 true 0xa3081024074492cf4c66207c36a23616c015d39e05449765c595 0x103944c82823510d51010065c56dd6093e16626a07162df49e1cc 0x2085f8914134945575830810061c414824a2cc34f39865b71d79a 0x1f86280108310014661765a71b79d20724a2cc34e4523d0595513
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket19 : Nat → ModelWitness
  | 136550803 => indexedWitness 2 true 0x210030a48f4c10c744e7a084b72215f5c835919a25441d6d8556 0x104d43951110c82823400466dd5c57162df49e1cc6093e16626a0 0x2285f81551759045348e3cc34a2c82400420c41461d961e75b71a 0x2285f8040c108018571b79d61765a5564d44523d01c824a2cc34e
  | 435766035 => indexedWitness 1 false 0x614810788232028139761a6514124cb7c03498433de75551b716 0x1d25a3461410944d55801033d04911d72db3992a07a285f21c60c 0x115f48e0803cc5505db0c611361458788984a8112de35c64875a 0xd2c98060445800d15cf65049f2186de15a1ca30239485355d89c
  | 620259827 => indexedWitness 1 false 0x218227c824b28d30e3c51071800420de75c6d76196924d1416554 0x208a17ce34c2c72092820401461035d869971b75e5135953d0452 0x7ca8541cd55638b19288316040124f31d21b0847195d345e698 0x157d284230728118015a6de1160d139970d6203cb7574c8509422
  | 643201715 => indexedWitness 2 true 0x208487ca7066c534778948c3844400816620d72d83d675341a554 0xc8627d715d6c23482860401154431d365425e5a061c6922cf390 0x2181f88b28920d30f3945565d24d04451061c10020dd79961c6da 0x1f8a18051820401034d45564523d061769979d71b2cc38d1c8289
  | 743622355 => indexedWitness 2 false 0x2085f89c6de75761a64a2c920e3cc3400430841461d65524d0454 0x1f86281c6de7585d96861400c40424523d05565131c824a30b34e 0x210030a74f7810c670e5607cb5e21614083521d325a6d4591619 0x103944db75714600144354420a08d7162df49e1cc2583e16626a0
  | 1188919251 => indexedWitness 1 false 0x1989b3555924c20c100979881a2df39721c3e130a754407185111 0x212934151cc81289439d7866dc0052cf7c944858d10308165a617 0x425d19a79465100a30f38385c1c85db7cb160595358402881493 0x34ca35d81239e6c63c921c0016855951d731885045f2e2504099
  | 1251378291 => indexedWitness 2 false 0x30238d84918f88b11c6de75349044180a1c37c81596965185d5 0x1974d2544d65451820440034913d069f7a160c7082db1d72a03a2 0x1f84b8891141573951ca74f3566514900a04c020131c19e6036da 0x1f84c88454604044369261c2cf40e5194c78167895c56dd08d20a
  | 1952251315 => indexedWitness 2 false 0x218a07da6585db71e74b28824f38c3441461c00420d55924d1414 0x218a07d85d969e75c6c51800c40814913d05954d42cc34e1c824a 0xa3090067036c82cf78255f8875e136048405039115a754593619 0x1340e51715d6c600144354408d20a6093e166281a49e1cc7162df
  | 2114507123 => indexedWitness 2 false 0x2285f80f38d30920b29761a65d79b7051061c3080053495591414 0x2285f81148f4144d558310018508179d71b6176992cc38d2891c8 0x1f8008425ce58c1cf5416c610d7882894a22d10d015951c75361a 0xc7e18910c454018175b5c508d28861c49a2cf3906541d325e5a0
  | 2149826963 => indexedWitness 0 true 0x218862433016c578775110200849338d64b3d77ca81c59051a615 0x218872595c66c23412850034115842cf39d3087d2620695794713 0x207e188a2c920e3cd3134914145565c510718100309d79865c6da 0x1f8228451820400c43d045259551365a61775e71b30b38d207289
  | 2312059763 => indexedWitness 2 false 0x2189f8185da65b71e74b28824e3cc3441461c00430955924d1414 0x2189f8185d969c6de7451800c40814523d05954d42cc34e20724a 0xa3081026c67092cf78755f8435e236048015039105a754593619 0x104ce51715b74600144354408d20a6093e16626a059c2df49e1cc
  | 2454578355 => indexedWitness 2 false 0x30238d80918f88b11c6de75349044184a1c37c81596965185d5 0x1935d2544d65451820440034913d069f7a160c7082db1d72a03a2 0x1f80b8891141573951ca74f3566514900a14c020131c19e6036da 0x1f32188454604044369261c2cf40e5194c78167895c56dd08d20a
  | 2467499411 => indexedWitness 2 true 0x228027c070e6cd14f74340418c4c92886612d70581d679149a554 0x223217c55dd6c234828604044311561c6922cf40e1d36545a025e 0x1f86088b28920f38d3114124d65d45451061c10020dd79865c6da 0x1f8608851820400c44523d04d459569961779d71b2cc38d1c8289
  | 2788620147 => indexedWitness 1 false 0xa11179250f3a17405db58814b0466097d008789955331c80368d 0x968335f64458120f5d51dd19e80c71b0054a23942904e108b458 0x94983d96885cc3506dd79f1158530d401180638571604b0a21ca 0x244b5155875dd7a06c648e4213187c965a10089c04a2133c314d
  | 2872464723 => indexedWitness 2 false 0x2189f80510718308101b71e75969760920a2cf38c3514165524d4 0x2189f8144d559148f4040c00421852891c82cc38d71b79d699617 0x207c884a4874c43c640974e3057000c15220972d635845e6d565a 0xc7e28445510c004628808d6dd1576541d325e5a071849a3cb390
  | 3056382163 => indexedWitness 1 true 0x211f21b04371d34a3d000714948c38685781988b6967914d8554 0x934b80569b7872823060400d11165cf65021849f50e4e1722755 0x218227c920b28c34f3914134945565c308004510719d79865b71a 0x208a17c51810800c43d045251359561765a71b79d20728938d2cc
  | 3975582227 => indexedWitness 2 true 0x600430948f4c51c340e7a280872105f5ca35909a2d445d6d8556 0x144133951110c82823400466dd1577162df1cc7926626a06093e1 0x227e08545575924d140f38d30a2c82400420c414719961e75b71a 0x227e08440c108018571b75e65a6175955134523d020724a2cc34e
  | 4181701715 => indexedWitness 2 false 0x227e085b71e7596985ce3cd30b2882400420c4147196553490454 0x227e085c6dd7996985c61401030425565134913d020724a2cc34e 0x600430974f7851c36ce5e280856105f40a3520932da716511619 0x1441339b7455c600154444320a08d7162df1cc7926626a06093e1
  | 4227291891 => indexedWitness 2 false 0x228607de75c6d761a64e3cc34a2c82400430841461d6553490454 0x228607de75c6d85d96861401030425564d44523d01c824a30b34e 0x210120f78b7400c770a5e088e56115f40c25219335a6d6511619 0x1341439d6d714600154444320a08d7921cc7162df6093e166281a
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket20 : Nat → ModelWitness
  | 186406164 => indexedWitness 0 false 0xf34c3a168976260b6c10020d34955977ca799808707190504151 0x1a78934b6c75dd29938f40349100489f86060c7081850424d4595 0x83815e072235f0a12501c315665a75b0157843142864d160f2d2 0x1c61e68b3dd3904437d23081401160a16c90475e25464ca51980d
  | 769733076 => indexedWitness 1 true 0x42521944d755c00a3cc3438511c86907cb1606583966c288175e 0x34ca34005a14f2487066de76048e5c755631885045f2e2504099 0x1289415865b70a2c92015918130df1900151e11025da74f38d31e 0x2129340015b70675e1d53204a250e10308165a6172cf7c944858d
  | 875155476 => indexedWitness 2 true 0x210030b48f4c10c744e6217ca6a21606c835d19e25441765c595 0x1050e4c82823510d51010066dd5c57162df7921cc6093e16626a0 0x2181f8955175904534820c10061c414824a2cc34e3d961b71d79a 0x1f8a180108310018571b79d61765a1c824a2cc34e4523d0556513
  | 1057071540 => indexedWitness 0 false 0xe30d3e16086e064b78308101349559a88a7177c97461d0505111 0xd79a2571cb6ce65d28f4034910047e282160c21c146081595513 0xe2875e06df2611223d10c505665a79c1957402143024d060b352 0x1869e70f2ce7504437d23081405845e20470a16c980d5195464ca
  | 1492438132 => indexedWitness 1 true 0xa32101924b6971421d220f34140418e81b7dd88379561345c594 0x980d2c728231b7856811801160d150e4e17227555cf65021849f 0x228607c51071800430955175904524cb28920d30e3dc6d961d79a 0x228607c10861401035135953d04521c828938d30b71b79d61765a
  | 1697443444 => indexedWitness 1 false 0x208a17c51071820c101c6de75761968920a2cd30f3914165524d4 0x218227d44d654f4114840c00421852072892cc38d71b79d65a617 0xa32001224b4d114219d20f3416c41ce7d58568835d841e71465a 0x92e03445834400461ca3026de68550e4e17227553d765021849f
  | 1716162292 => indexedWitness 1 false 0x2285f80d30f38824b29e75c6d9697603081005107193496550454 0x2285f8165544d148f4040c018504271b79d61765a20728938d30b 0xe22211634f5d40460de30b24570008a8107d28474d955d6d161a 0x2024d2d61110c01816de15a1ca08c72275550e4e121849f5cf650
  | 2247038708 => indexedWitness 2 true 0xa3081034074492cf4c67217c27a23605c015939a05449b758556 0x1050e4d10d51082823400465c56dd6093e16626a07162df7921cc 0x2181f89141349455758b28920e3cc3400420c414719865d79b71a 0x1f8a180310108014661765a71b79d4523d059551320724a2cc34e
  | 2567849044 => indexedWitness 1 true 0x12025c0c16de34a39008614848c3c78598977cb6167514da554 0xb36025a15e6c23072860400d11163d76502187d23944e1755722 0x1f82188b28920e3cd3104534945565c718414100309d79865c6da 0x1f8218851820400c43d045251355665a61779d71b38d2cc207289
  | 2614026388 => indexedWitness 2 false 0x2181f89c6de75761a6420c10061c414824a2cc34e3d65504524d4 0x1f8a181c6de7585d96861400420c41c824a2cc34e4523d0556513 0x210030b74f7810c770e4617ca4e216050835619725a6d0495658 0x1050e4db75714604020a08d4435447162df7921cc6093e16626a0
  | 2747607412 => indexedWitness 1 false 0x227e180f38d30824b29e75c6d76196830810051061d3496550454 0x2281f8565544cf4114840c018504279d71b61765a1c828938d30b 0xe22001734f5941421de30b2416c418a8907d28434d955d71161a 0xd2602d610344018179b15a1ca08c72275550e4e15cf65021849f
  | 2975742676 => indexedWitness 1 true 0x83210582c95da14319228f3404041ce81e89b7c271565345d594 0xb80d24c08729a15e6c11801160d150e4e17557223d76506087d2 0x1f8608830810061c51145575904524cd30e3c920a2db71961e75a 0x1f8608820451801035135563d04522cc38d1c828965a61779d71b
  | 3014574644 => indexedWitness 1 true 0x12125a0c165834a39008614848c3c77dc89d80b7955d14db594 0xb80934728c09e6da1411800d11163d76502187d23944e1755722 0x1f8a08471851020c10104534945565c920a2cd30f39c6d865d79a 0x217e08810861400c43d04525135562072892cc38d79d71b65a617
  | 3140168756 => indexedWitness 1 true 0xd79625550c68a2dc4534a209781d1d811b7c020341914f1a104e 0x140912e141831b18e4a079d5955c710089c65a7c93c314d21304a 0x3de51b6861e254b49664338128d4c281d20c7d161c157849404 0x1a0cd26030679d54711665f3d720185340a61108b6dc14050e4a2
  | 3396776820 => indexedWitness 2 false 0x1738c2a26da2e060979f20f72164d7471841534955820c0051510 0x1e49a5973d375c4598872012890805214206df61538d2cc1460c4 0x1b3e154021c1e00c538689729f1167814c935951a75108b312610 0x1581a48f1dc8882815107c93421808572c311331d6d661164539e
  | 4140264852 => indexedWitness 1 true 0x2180a7d22ce4d00c71570860486a234911d01b30f71445865e595 0x108a17c23072910c45810066de15a21c3c97603926145cd6554cb 0x2085f8945575904534800430861c414e3cd30824b29961b71e75a 0x1f86280204310018571b75e61765a34e30b20724a4523d0513556
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket21 : Nat → ModelWitness
  | 200809077 => indexedWitness 1 false 0x82c428984e0621cd09b71d7924d14067cc00580f0d9696517615 0x1a74935351558518108400345240f21c60c85f7a264e2a01d76cb 0x93e05442881464d645d2cc39465240d8817c28570dc1de6006da 0xd2602c45860404432187d26505cf85339455d89c15a6de1ca302
  | 337112277 => indexedWitness 0 true 0x218862433016056876511020084933cd74b39c80a7d755051e6d6 0x218891c234a0595db1801434115843cb39d3087d2620695794713 0x207e28400430861c51134914145565cd30f38b28921b71865e75a 0x207e28420451800c43d045259551330b38d28920765a61771b75e
  | 422314805 => indexedWitness 1 true 0x805029445755c3821c414d8522c06537c32626981966cc80f79d 0xa4c334101a1493c87066de39276009950445f2e25c7556318850 0x148901d961b70a2c92014968150e111701115f1824da74d30f39e 0x2141328015b70679d3944a21d532008110365a6177c92cf44858d
  | 917842453 => indexedWitness 1 false 0x1789b1d559044a2c920175a8580e011901c15f18279448d30f393 0x214d028754c81439289d7860056dc08110365a6177c92cf44858d 0x25d09a79061510a3cc34781b0c849c7cb0624d13995068455d6 0xa0d335d80e49e19b04068524f21c5c755631885050409945f2e2
  | 967905397 => indexedWitness 1 false 0x2285f80d30f38824b29a6585dd79b7030810051061d3495590454 0x2285f81148f4165544c310018504271b79d61765a1c828938d30b 0x60223161475d424e2dc10304d7882828107d284f4d955b75161a 0x2024d2d10d61001816de15a1ca08c21849f5cf65072275550e4e1
  | 1130173749 => indexedWitness 1 false 0x1f8218830810061c511761a65b71d78f38c34920b290455593494 0x1f82188f4114944d558310008114638d2cc20728965a61779d71b 0x1202510c141334b3db08714874c3868568947ca55849c79765a 0xb36024344458004608c1ca68579b5cf6506087d250e4e1755722
  | 1378162901 => indexedWitness 2 false 0x2181f8985da65b71e74b28920e3cc3400420c41471955924d0454 0x1f8a18185d969c6de7451800c40424523d059551320724a2cc34e 0xa3081036c77092cf7865617c25e236040015239305a754591619 0x1050e4d715b74600144354420a08d6093e16626a07162df7921cc
  | 1608801525 => indexedWitness 1 true 0x831f05b2c971e1421d228f34040418e857899803696753458554 0xb34981a15b7872823060401160d150e4e17557225cf6502187d2 0x1f82284920b28e3cd3145575904524c30800451061dd79961b71a 0x207e18851810801035135563d045265a61771b79d1c828938d2cc
  | 1672048277 => indexedWitness 1 true 0x11f25b0c171e34a3d008714848c38681789984b6967514d8554 0xb24d81a15b7872823060400d11165cf6502187d250e4e1755722 0x1f86280920b28e3cd3104534945565c308004510719d79865b71a 0x2085f8851810800c43d045251355665a61771b79d20728938d2cc
  | 1746104309 => indexedWitness 1 false 0x1789b3d55924c20c10097998182e131a21c35f38a754405107191 0x214132951cc80e51289d7866dc0057c92cf44858d08110365a617 0x25d09a79465118a30f38585b0c859c7cb0625d53584048074d2 0xa4c335d80e49e6c624f21c0406855951d731885009950445f2e2
  | 1867900661 => indexedWitness 1 false 0x82842c980e0621cd09e75b7124d140684c0057cf0d96965185d5 0x1a35d25655350518204400345240f21c60c7e17a264e2a01d76cb 0xf2e154430e1464d645e3482946524098037c089705c1dd6026da 0x980d2d61060404432187d26505cf89c55d85339415a6de3021ca
  | 1952355477 => indexedWitness 1 true 0xe22211a34f6580460d330a24544008b7dc81d8477955d241b594 0x2024b34728c09e6da1411805844437227553944e121849f5cf650 0x2189f8071851020c10175955124d044920b28d30f39c6d961d79a 0x2189f8010861401035955134523d020728930b38d79d71b65a617
  | 1965456661 => indexedWitness 1 true 0xc21f01b3cd71d1421d338b24140418a897859803696792458554 0xd2c980569b7872823060405840d175572250e4e15cf65021849f 0x207e284920b28c34f3965d55104524c30800451061dd79961b71a 0x207e28451810801035565133d045261765a71b79d1c828938d2cc
  | 2258321845 => indexedWitness 0 false 0xe30d3e06086e164b78308101349559a88a7177c97461d0505111 0xd69e2571cb6ce65d28f4034910047e282160c21c146081595513 0xe2875e16df2601223d10c505665a79c1957402143024d060b352 0x1879a70f2ce7504437d23081405845e20470a16c980d5195464ca
  | 2580240309 => indexedWitness 1 false 0x1d8973565524c20c100969c85e2df39b2183e030a654407185111 0x214ca4128943951cc81e7466dc0052cf7c944858d10308165a617 0xc05b39a71465120210718b81e3c05dd7c336159515840a889493 0x329335239d81e6c63c921c00168545f2e25040995951d7318850
  | 2604122101 => indexedWitness 0 true 0xc2a27c714340b48f4d810886065a34974e05b00219151755e716 0x204d27c23412904561000c55d919b60c3e26a13947877557082c9 0x2281f8534914155175820c100414718c34e3c824b29865b71e75a 0x227e180204310014661769979d71b2cc34e20724a40f452556513
  | 2624075829 => indexedWitness 1 false 0x1f86280920b28e3cd31761a65b71d7830800451071924d5590454 0x2085f88f4114944d558310014604265a61771b79d20728938d2cc 0x11f2540c155734a3db08714874c38681089284b4d959c79161a 0xb24d8034445801816856de1ca08c5cf6502187d250e4e1755722
  | 2853814357 => indexedWitness 1 true 0x2520944dd59a18b3cc3458500c86d180a06271e3956447c7617 0xa4cd0c87093da14101b19e7603925c755660c85009950445f2e2 0x108542d865e7461c510d5928113e221331525f28e5da70100309b 0x1085329c6c500675e1d53203944a244858d7c92cf65a617081103
  | 3111797173 => indexedWitness 1 false 0x204c0037c622138529c6de75045348f80424d8872d7616519695 0x968d7544d654108518400340f4523992a01d72db21c60c7a285f 0xb36240020a0425d255d24e31161650f8458067d31db0de64471a 0x2034b2445811800d16505cf21849f39485389c55d1ca30215a6de
  | 3194179605 => indexedWitness 1 false 0x207e284920b28e3cd3196985db71d7830800451061d24d5590454 0x207e284f4114955944c310014604265a61771b79d1c828938d2cc 0x401f2141c555734a3dc18304974c38289085280b4d959b79161a 0xd2c98034561001816856de1ca08c5cf65021849f75572250e4e1
  | 3255687605 => indexedWitness 1 false 0xcc0818472623c529b71d79045348e7c420d8062d9696517615 0x1a74935351558518108400340f45264e2a01d76cb70860c85f7a2 0x93e04442881465d255d2cc39061650d8817c28530dc1de6406da 0xd2602c45860400d16505cf2187d285339455d89c15a6de1ca302
  | 3741764949 => indexedWitness 2 true 0xa3081024074492cf4c67207c37a23615c015939a05449b758556 0x103944d10d51082823400465c56dd6093e16626a07162df49e1cc 0x2085f89141349455758b28920e3cc3400420c414719865d79b71a 0x1f86280310108014661765a71b79d4523d059551320724a2cc34e
  | 3791473461 => indexedWitness 1 false 0x82842c984e0621cd09d79b7124d140680c0057cf0d96965185d5 0x1a74d25559350518204400345240f21c60c7e17a264e2a01d76cb 0xd2e054438c1464d645e3c82946524098437c089705c1dd6026da 0x93602d61060404432187d26505cf55d89c85339415a6de3021ca
  | 3897665941 => indexedWitness 1 false 0x1b8973d65524c20c100969e85c2e031d21835f38a654405107191 0x214d02943928951cc81e7466dc0057c92cf44858d08110365a617 0x805b29a71465130210718f81d2c059e7c32625d515840e84d4d2 0xa0d334e49d81e6c624f21c04068550409945f2e25951d7318850
  | 3953669109 => indexedWitness 0 false 0x227e18041471820c10196985db71e74920b28f38d3114155924d4 0x2281f8503d14955944c310004218528920730b38d71b75e65a617 0x1f8842433c14c744541c18200875e30e50a35784b81261b695599 0x2124789045610300528108d6c665774e2cf20c7d2695620794713
  | 3997166005 => indexedWitness 2 false 0x2285f8185da65b71e7471841420c004824a2cc34e3d55914124d4 0x2285f8185d969c6de7451800421031c824a2cc34e5954d44523d0 0xa3081036c67092ce7874e084246235f5001563d705a752415658 0x104d439715b74604020a08d5444432583e16626a059c2df7921cc
  | 4027026933 => indexedWitness 1 true 0xf2e160430e14679971334829755d6c98037c089a0511d2582414 0x980d2d94173c861f48344058418189c55d85339415a6de3021ca 0x8c0c18072623c529759455b71e74e84420d7c62d24d9691418 0x1a35d2503d14831005954d414608164e2a01d76cb70860c7e17a2
  | 4180004373 => indexedWitness 2 true 0xe20c10140744d3cb4867227c07a12605c215929a0d44db758556 0x1440e4d10d51082823400461576dd6626a06093e17162df1cc792 0x217e08904534965d550b28920e3cc3400420c414719865d79b71a 0x1f8a084310108014665a61771b75e4523d059551320724a2cc34e
  | 4216259253 => indexedWitness 1 true 0x832005d2c979c1421d228f34040418e7d88998436966d3457554 0xb26035b79a14728c0860401160d150e4e17557225cf6502187d2 0x1f8a180d30f38a2c92145575904524c10020c51061de75961b71a 0x2181f8861410801035135563d045271b79d65a6171c82892cc38d
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket22 : Nat → ModelWitness
  | 4798422 => indexedWitness 0 false 0x2189f8061c510004309b71d79761968b28920d30f3914165524d4 0x2189f81351558f4114840c004218520728938d30b75e71b61765a 0x207c804d14f48b40945d28c3806dc1845421d684389361e6945d9 0x726284459044300504a34219b5d97137946956202cf74e20c7d2
  | 491497686 => indexedWitness 2 true 0x210120e4ca4800c644b6a088f62115f6cc25d1de3544195dc595 0x134143882823551110c100675b5c549e1cc59c2df2583e166281a 0x228607d75955104534861c41420c004824b28c34f39961c6dd79a 0x228607c10840c018579d71b61765a20724a30b34e5564d44523d0
  | 522768886 => indexedWitness 1 true 0x93e06062881c47997122cc39755d6cd8817c285a0d1153580414 0xd2602d94173c861f48344011618185339455d89c6de15a1ca302 0xcc0818472623c52945565db71e74e7c420d8062d3499690458 0x1a7493503d14831004d455618504264e2a01d76cb70860c85f7a2
  | 671982646 => indexedWitness 1 true 0x602231a14765724e29110304d4c82c281b7dd84f79561049c594 0x2024d2c728231e6c568118044358421849f3d765072275550e4e1 0x2285f8071851000430934914165d454b28920d30f39c6d865d79a 0x2285f8010861400c44523d059551320728938d30b79d71b61765a
  | 1009115766 => indexedWitness 1 false 0xcc08180626238529761969045348f7c420d8472dd79551b716 0x1a25d34518109351558010340f4523992a01d76cb21c60c85f7a2 0x11e144c08034e5d255b0c41906165058897ca8132de3dc64875a 0xd8092c60445800d16505cf2187d215a6de1ca30285339455d89c
  | 1039261078 => indexedWitness 1 true 0x2181989569b59228e3412cf2170df79830624475c1544c0087450 0x1f8a140f24871d80e49b78615a0405185cd5592d308c1ca443584 0x7c431b71d7945575881828412a23832453e034b1da650453498 0x104ca85b71d78614061765a0810c42cf25f2113561d53203944a2
  | 1045563158 => indexedWitness 1 true 0xe22211e34f75b0460d330b24544008a8577d9807696712418554 0x203492de6c568728230604058444372275550e4e121849f5cf650 0x2281f84f38d30824b2975955124d044308100510719e75961b71a 0x227e18061410801035955134523d079d71b61765a20728938d30b
  | 1743936086 => indexedWitness 1 false 0x218227c100308414719c6de75761968b28824d30e3d04565524d4 0x208a17d44d654f4114840c00421461c828938d2cc61765a71b79d 0xa31f01024b4521421dd20f3416c418e8548168835d84de71565a 0x934b8045834400461ca08c15a6de50e4e17227555cf65021849f
  | 2157659318 => indexedWitness 1 true 0xc22215e3cd75c0460d338b24444008a7d88598076966d2417554 0x202c935e6da14728c08604058444375572250e4e12187d25cf650 0x2089f84f38d30a2c92165d55124d044100308510719e75961b71a 0x217e28061410801035565134523d079d71b65a61720728930b38d
  | 2298887958 => indexedWitness 1 true 0x31e270800224a69d61004419b5995c584d7ce81e3d22d154c4d4 0x203492c861f4994173d10c00461161ca30215a6de85339489c55d 0x82c42897ce06218d0914124dd79c6c780c00584f0d45586965d9 0x1a24d7514903c30040421464d459521c60c85f7a23992a01d76cb
  | 2354541174 => indexedWitness 1 true 0x83200592c969814219228f3404041ce7dc89d8437955d345b594 0xb26034728c09b79a1411801160d150e4e17557223d76502187d2 0x1f8a18051071820c10145575904524c920a2cd30e3dc6d961d79a 0x2181f8810861401035135563d04521c82892cc38d71b79d65a617
  | 2404886326 => indexedWitness 1 false 0x204c0038072213c529b71e75045348e7c424d8862d9696517615 0x969d3544d558518108400340f45264e2a01d72db70860c7a285f 0x93614042881465d255d2ce31161650f8818027d30dc1de6406da 0xd80b2445860400d16505cf21849f39485355d89c15a6de1ca302
  | 2539195030 => indexedWitness 1 true 0x31e26c800224a69d61004419c5995c584d80e7de3d22d154c4d4 0x2034b2486127d94173d10c00461161ca30215a6de85339489c55d 0xa24420b7ce02118d0914124dd79c6c780c04588f0d45586965d9 0x968d7514903c30040421464d459521c60c7a285f3992a01d72db
  | 2619109430 => indexedWitness 1 true 0xc2221183cd5d90470d338b24544008a85d81b7c671569241e594 0x2034b24230728569e6c118058444375572250e4e160849f5cf650 0x2181f8830810041471965d55124d044f38d30920b29b71961e75a 0x1f8a18020451801035565134523d038d30b20728961765a79d71b
  | 2782514710 => indexedWitness 1 true 0x2180a7d22ce4d00c715b0860487a234911901730f61445c75a556 0x108a17d10c45823072800466de15a21c3c97603926145cd6554cb 0x2085f89455759045348824b28e3cc3461c510004309961d79c6da 0x1f86280310204018571b75e61765a4523d051355634e30b20724a
  | 3466155798 => indexedWitness 1 true 0x42521944d755c00a3cc3438111c86907cb1616583966c288175e 0x329334005a14f2487066de76048e5c755631885045f2e2504099 0x1289415865b70a2c92015918530df1900151e01025da74f38d31e 0x214ca40015b70675e1d53204a250e10308165a6172cf7c944858d
  | 3592414294 => indexedWitness 2 false 0x2085f89c6de75761a6420c10061c414824a2cc34e3d65504524d4 0x1f86281c6de7585d96861400420c41c824a2cc34e4523d0556513 0x210030a74f7810c770e4607cb4e216150835619725a6d0495658 0x103944db75714604020a08d4435447162df49e1cc6093e16626a0
  | 4086085686 => indexedWitness 2 false 0x1b1840a25de0e070169f00762174564e3cc35141654b288253512 0x1e49a59c4598973d37481c108028934e2cc1850c45214206df615 0x1d1a144801e3e02cd1ce8930df3127095c115841a6d5282116654 0x1581a49c88f1c804a3421805107c96d661164539e5e12c34c431d
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket23 : Nat → ModelWitness
  | 207545911 => indexedWitness 1 true 0x805029445755c3021c414f8122c06537c32626981966ce84d79d 0xa0d334101a1493c87066de39276050409945f2e25c7556318850 0x148901d961b70a2c92014978550e011601115f1824da74d30f39e 0x214d028015b70679d50e4a21d532008110365a6177c92cf44858d
  | 325361271 => indexedWitness 1 true 0x2520944d755c10a3cc3478100c86517cb0626983966c684579d 0xa0d334101a1493c87066de7603925c755631885050409945f2e2 0x108941d865b70a2c92015938510e011201515f1825da74d30f39e 0x214d028015b70675e1d532050e4a208110365a6177c92cf44858d
  | 458592279 => indexedWitness 2 false 0x230038d88b18f84911c6dd7934904438081c17ca15a6565185d5 0x1d64d2535165461420440034913d069f7a170860c2db1d73a22a0 0x2084b8891951d731414a74d3d665049109f4c020139c11e6036da 0x1f8623045460404436927182cf3904c75198167896dd5c508d20a
  | 812812727 => indexedWitness 1 true 0x1212580c15da34b3d008714848c38681e89b7ca7156514dd594 0xb80d24c08729a15e6c11800d11165cf6506087d250e4e1755722 0x1f8608830810061c51104534945565cd30e3c920b29b71865e75a 0x1f8608820451800c43d04525135562cc38d20728965a61779d71b
  | 911718967 => indexedWitness 1 true 0xb3e270020a04269d61224c39b5995cd8457c681e1d00d3544454 0x203492c861f4994173d10c011604685339489c55d1ca30215a6de 0x82c42897ce06218d0955165dd79c6c780c00584f0d04596924d8 0x1a24d7514903c31004d459504214621c60c85f7a23992a01d76cb
  | 1136680087 => indexedWitness 2 false 0x2189f81c6de75761a6420c00461c414c34f38824a2d6550453494 0x2189f81c6de7585d96861400810c430b34e1c824a4523d05564d4 0x210030a74f7810c770e45f84b4e216058835419525a6d0497658 0x104ce51b75714604008d20a4435447162df49e1cc6093e16626a0
  | 1456329655 => indexedWitness 0 true 0xa38776242035f1212d70450de59449119c4c231b20065854f25a 0x1e61c6927cc2001445910d02cf39d0a16c95e204780d5194ca546 0xc38f35f4095a248a54100309e75865384b5d180850415b68719c 0x1a3497924401033d02db5c739929d8217e2318708081146513595
  | 1647381463 => indexedWitness 1 false 0x217e08830810041471996985db71d78f38d30920a2d0455593494 0x1f8a084f4114955944c310008114638d30b1c828961765a79d71b 0x40212111c541234b39c18304974c3c28968147ca5584db79765a 0xd80b24345610004608c1ca15a79b3d765060849f75572250e4e1
  | 1661792343 => indexedWitness 2 false 0x230038d88b18f80911c6dd7934904438481c17ca15a6565185d5 0x1d3592535165461420440034913d069f7a170860c2db1d73a22a0 0x2180b8891951d731414a74d3d665049109f4c020139c11e6036da 0x1f8a13045460404436927182cf3904c75198167896dd5c508d20a
  | 1757367735 => indexedWitness 1 false 0x8c0c17c626238529c6dd79045348f84420d8072d761651a655 0x1a34975351654204518400340f4523992a01d76cb21c60c7e17a2 0xb3e244020a0425d255d24c39061650d8077c485315b0de64671a 0x2024d2c45811800d16505cf2187d285339489c55d3021ca15a6de
  | 1871547479 => indexedWitness 1 false 0x227e084718510004309e75c6d761968b28920d30e3d14165524d4 0x227e08565544cf4114840c00421851c828938d30b79d71b61765a 0xe22101334f4901421de30a2416c418b8947d68035d845d71565a 0xd8092d61034400461ca08c79b15a7227553944e15cf65021849f
  | 1994858903 => indexedWitness 1 false 0xa24420b84e02018d09761a6524d14077cc04588f0de75551b716 0x975a3461410944d558010345240f21c60c7a285f3992a01d72db 0x116050e0803cc4d645b0c611565240788984a7d72de35c60875a 0xd2e024604458044321849f6505cf6de15a1ca30239485355d89c
  | 2479898935 => indexedWitness 1 true 0x602121e14775b34a3d110304948c3828977d980b6967104d8554 0xd8092de6c56872823060400d15845cf65021849f72275550e4e1 0x227e084f38d30824b2934914145565c30810051061de75865b71a 0x227e08461410800c43d045259551379d71b61765a1c828938d30b
  | 2530773367 => indexedWitness 1 true 0x11f25b0c171e34a3d008714848c38685789980b6967514d8554 0xb34981a15b7872823060400d11165cf6502187d250e4e1755722 0x1f82284920b28e3cd3104534945565c308004510719d79865b71a 0x207e18851810800c43d045251355665a61771b79d20728938d2cc
  | 3047915639 => indexedWitness 0 false 0x2181f8985da65e75c6c20c10041461cc34e3c824b295590453494 0x1f8a181a6585dc6de7451800810c42cc34e20724a3d0452556513 0x83a27c304770f78b75100c86049324d58a15410609b690617559 0x204d27d95db18500308d04a4115846a139460c3e27082c9787755
  | 3132925655 => indexedWitness 0 true 0x208842433815c768565118200849334f74b31b7ca85855051e716 0x211e22423412995c66c014341158439d3cb3087d2695620794713 0x217e08820c10061c51124d141455758d30f38920b29b71865e75a 0x1f8a08420451800c440f45255651330b38d20728965a61775e71b
  | 3277125783 => indexedWitness 2 false 0x228217d96985db71e74e3cc34a2c82400430841461d5593490454 0x228217d85d969d79c6c51801030425564d44523d01c824a30b34e 0xa3090057036c82cf7825e188456035f4060523931da756511619 0x1351039715d6c600154444320a08d6093e166281a1cc7927162df
  | 3396254487 => indexedWitness 0 false 0xd3ce32168871f5cb7820c101349559888a6d98097451105061d1 0xd7896971db2dd28e64f40349100486089f60c21c042185556513 0xe2035a071f2e20213d11c115765a79b095744294306490609353 0x1a61e70f2dd39044349f3080055845e20476c90a15464ca80d519
  | 3586310135 => indexedWitness 2 false 0x228217dd79c6d761a64e3cc34a2c82400430841461d6553490454 0x228217dd79c6d85d96861401030425564d44523d01c824a30b34e 0x210120d78b7400c770a5e188c56015f40e2521933da6d6511619 0x1351039d6d714600154444320a08d1cc7927162df6093e166281a
  | 3711830295 => indexedWitness 2 true 0x600530948e4c41c240f6a284862005f6ca35d0de2d44595dc595 0x144d03882823551110c10066dd15759c2df1cc79266281a2583e1 0x227e18145575924d14071851020c004824a2cc34f39961c6dd79a 0x2281f8410840c018571b75e65a61720724a2cc34e5955134523d0
  | 3809963703 => indexedWitness 1 true 0x40223181c55d924f29118304d4c82c285d81b7ce71569049e594 0x2034b24230728569e6c118044358460849f3d765075572250e4e1 0x2181f8830810041471924d14165d454f38d30920a2db71865e75a 0x1f8a18020451800c44523d055651338d30b1c828961765a79d71b
  | 3817851703 => indexedWitness 2 false 0x228607de75c6d761a6461c41420c004824b28c34e3d65514124d4 0x228607de75c6d85d96861400421031c824a30b34e5564d44523d0 0x210120f78a7400c670b4e088e46115f50c2561d735a6d2415658 0x1341439d6d714604020a08d5444437921cc59c2df2583e166281a
  | 3897714135 => indexedWitness 1 true 0xd2df78638c1c461b6933c829d59764984380089c051152542414 0x934b81f4886173d94110c058418155d89c8533946de15a3021ca 0xc3803cd88a1610c91965d455e75b7028081017cb1d3499691418 0x1d68d25244f4031005564d41850817e17a221c60c1d76cb64e2a0
  | 4250820247 => indexedWitness 2 false 0x2089f84718510308101b71e75969760920a2cd30e3d14165524d4 0x217e28144d559148f4040c00421851c82892cc38d79d71b699617 0x217c880a4c74843c640974e3057000c15220962d735845e6d565a 0xc89f8445510c004620a08d75b1576541d325e5a071849a3cb390
  | 4263374071 => indexedWitness 1 true 0x83200582c95da14319228f3404041ce85d89b7c271565345e594 0xb36024230729a15e6c11801160d150e4e17557223d76506087d2 0x1f8218830810061c51145575904524cf38c34920a2db71961e75a 0x1f8218820451801035135563d045238d2cc1c828965a61779d71b
  | 4273087351 => indexedWitness 2 false 0x2089f85c6de75761a64a2c824e3cc3441471800420d65524d1414 0x217e281c6de7585d96861400c40814523d05564d430b34e1c824a 0x210030a74f7810c770e55f80b5e216148835019125a6d4593619 0x1039351b75714600144354408d20a7162df49e1cc6093e16626a0
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket24 : Nat → ModelWitness
  | 117489496 => indexedWitness 1 true 0xb3625c020a04279971224e31855d6cf8458067da1d00d3584454 0x2034b2594173c86127c344011604639485389c55d1ca30215a6de 0x204c0037c622138529551759b71e74f80424d8872d04596924d8 0x968d7503d14831005135950421463992a01d72db21c60c7a285f
  | 207612120 => indexedWitness 1 false 0x227e180f38d30824b29a6585db71d7830810051061d3495590454 0x2281f84f4114965544c310018504279d71b61765a1c828938d30b 0x602021714759434a3dc10304974c3828907d284b4d955b79161a 0xd2602c345610018179b15a1ca08c5cf65021849f72275550e4e1
  | 674620120 => indexedWitness 1 true 0x93616c428814669d6122ce31c5995cf8818027de0d11d3540414 0xd80b2486127d94173d10c011618139485355d89c15a6de1ca302 0xa24420b80e0211cd09455759d79c6c67cc04588f0d24d9690458 0x969d3514903c310051355614604221c60c7a285f64e2a01d72db
  | 766210328 => indexedWitness 2 true 0x228428006cf70d14e74340418c4c92c861f29905a1d6791497554 0x2285f3055db74828d0860404431157186923cb40e1d36545a025e 0x1f82284920b28f38d3114124d65d45430800451061dd79865b71a 0x207e18851810800c44523d04d459569961771b79d1c828938d2cc
  | 880430264 => indexedWitness 1 false 0x2281f84718510004309e75c6d969760b28920d30f3914165524d4 0x227e18165544d148f4040c004218520728938d30b79d71b61765a 0xe22211334f4900460de30a24570008b8547d68075d845d6d565a 0x203492d61110c00461ca08c79b15a7227553944e121849f5cf650
  | 1227737176 => indexedWitness 1 true 0x211f21b04371e34a3d000714948c38681785988b6967514d8554 0x92cd81a15b7872823060400d11165cf65021849f50e4e1722755 0x208627c920b28e3cd3114134945565c308004510719d79865b71a 0x208627c51810800c43d045251359565a61771b79d20728938d2cc
  | 1937567992 => indexedWitness 1 false 0xa15169250e3e164071854810b0476c981008689d5933577c378c 0x968d0c12173df65610755d19e80c6dc1404a239440a85308b458 0x34981d96825c415075b71f31589325429180e18d7962c12213c0 0x1108b5075d559d7a06c648e42131804a21314d3c37c965a89c100
  | 1940371128 => indexedWitness 1 false 0x8c0c17c62623852985d969045348f84420d8072db71551e756 0x1a34974204519351654010340f4523992a01d76cb21c60c7e17a2 0x31e244800224a5d255b04419061650580f7cc85335d2dc64e79a 0x2024d2c11845800d16505cf2187d23021ca15a6de85339489c55d
  | 1967157880 => indexedWitness 2 true 0xa3090064434082cf4c271f8877a136064405739815449b75a556 0x1340e5110d51023482800465c575b6093e166281a49e1cc7162df 0x218a07d349141455758b28824f38c3441461c004309865d79c6da 0x218a07c310204014661765a79d71b4913d05954d42cc34e20724a
  | 2020913592 => indexedWitness 1 false 0x1b8570d655140e3cd30569d81c1e201e11805f0866544c920b292 0x1085328e5128951cc81e74614071b65a61708110344858d7c92cf 0x805b29a71261738310718d85d2c041e80226245315958c7cf554 0xa4cd0ce49d81e19b68504021c24f09950445f2e25951d760c850
  | 2041301880 => indexedWitness 1 true 0x212121d04379b34a3d000714948c3868177d988b6967114d8554 0x980d2db7856872823060400d11165cf65021849f50e4e1722755 0x228607cd30f38824b2914134945565c308100510719e75865b71a 0x228607c61410800c43d045251359571b79d61765a20728938d30b
  | 2101308856 => indexedWitness 1 false 0x218a07c71851020c101c6de75761968920b28d30f3914165524d4 0x218a07d44d654f4114840c004218520728930b38d79d71b65a617 0xa32101324b49114219d20f3416c41ce7d58168835d841e71465a 0x980b3445834400461ca30279b68550e4e17227553d765021849f
  | 2184715096 => indexedWitness 0 false 0x2189f8061c510004309761969b71d78b28920d30f3914155924d4 0x2189f80f41149351558310004218520728938d30b75e71b61765a 0x207c024534748340145b08418875e38c54a3d684b89361c6945d9 0x726285044458300504a34219b5d92cf74e20c7d2713794695620
  | 2207157592 => indexedWitness 1 true 0x62521144dd59a00b34e3c385114871080a1df6de3156428815d8 0x34cd28870f25a14005b19e76048e5565c760c8502e245f504099 0x1385425865e7461c510d5d18123df2903152e220e59a70308101b 0xa85341c6c500675e54732089250e44858d2cf7c965a617103081
  | 2499558744 => indexedWitness 1 true 0x2520944db59810a30f3878100c87517cb06279c3555c6845699 0xa0d33493c870101a15b19e7603925951d731885050409945f2e2 0x108943d865d7820c10095d38512e031221535f38a59a6c510719c 0x214d029b70014675e54732050e4a27c92cf44858d08110365a617
  | 2582573624 => indexedWitness 1 true 0x402235c1c56de24f2d118204c4c828381a8577ce616750499554 0x202cd25a15e6cc0872860404435846087d25cf6507557223944e1 0x2085f88b28920e3cd3124d14165d45451071810020dd79865c6da 0x1f8628051820400c44523d055651365a61779d71b30b38d1c8289
  | 2602829944 => indexedWitness 1 true 0x87c28173056191c335d88b3e16c904611001228e4d569e711516 0x1549f84458344569b7801811ca08c4c85dd50942264e70d6203cb 0x208627c004308510718d30f38824a2d349141455759b71e75865a 0x208627c40c518004220724a38d30b5135953d045261769971b75e
  | 2993148280 => indexedWitness 1 false 0x1785b2d55934861c510d7598183e221a31c25f28e794441003090 0x1085328754c80e51289d78671b14044858d7c92cf65a617081103 0x25d09a79665318b3cc34585b0c851c80a0625573984847c7450 0xa4cd0dd80e49e6c621c24f6850405c755660c85009950445f2e2
  | 4090347448 => indexedWitness 1 true 0x601f21b14771d34a3d110304948c38289781984b6967904d8554 0xd24b80569b7872823060400d15845cf65021849f72275550e4e1 0x217e280920b28c34f3934914145565c30800451061dd79865b71a 0x2089f8451810800c43d045259551361765a71b79d1c828938d2cc
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket25 : Nat → ModelWitness
  | 604461561 => indexedWitness 1 true 0x12125c0c16de34a39008614848c3c781a8977cb6167514d9554 0xb80d25a15e6cc0872860400d11163d76502187d23944e1755722 0x1f86088b28920e3cd3104534945565c51061c100309d79865c6da 0x1f8608851820400c43d045251355665a61779d71b2cc38d207289
  | 1188603897 => indexedWitness 0 true 0x2084804f10d6cb78975228e3004111856431d77c289c59351a615 0x78622595c66c23412850031164117947136956202cf39d3087d2 0x2181f88a2c920e3cd3145575904524c510718100309d79961c6da 0x1f8a18051820401035135563d045265a61775e71b30b38d207289
  | 1225088185 => indexedWitness 1 true 0x77960d550668005c4d142121881d35739b88a0894993c531f2c4 0xb5110a141831b1923a079d5c759514d3c304a21389c1007c965a 0x339e45b68719f40b5d36013c228c58089d24d81465c112848545 0xd0c96a030679d1d55cf0485847d94e12906112c271b00589250e
  | 1332613017 => indexedWitness 1 false 0x1b8572d65534861c510d65d81c3e221e31825f28e694441003090 0x1085328e51288754c81e74671b14044858d7c92cf65a617081103 0x805b29a7166533831c414d85d2c051e80226255719848c7cf450 0xa4cd0ce49d81e6c621c24f68504009950445f2e25c755660c850
  | 1369205081 => indexedWitness 2 true 0x2284a8085c660534764b48c38444108071f0dd25e3d569341b594 0x2285f30828d0855db7411801154431d36545a025e61c6922cf40e 0x1f8228410030871851155165d24d044b28824d30e3db71961d79a 0x207e18810851801034d45954523d01c828938d2cc69961771b79d
  | 1494760409 => indexedWitness 2 false 0x227e181761a65d79c6cf38d30a2c82400420c4147195593490454 0x2281f8596985dc6dd7851801030425955134523d020724a2cc34e 0xe20d1016c770c3cb7465e284056025f4021522930da796511619 0x144d03855db74600154444320a08d66281a6093e17162df1cc792
  | 1527067129 => indexedWitness 1 true 0x212121d04379c34a3d000714948c3867d881988b6966d14d7554 0x980b35b79a14728c0860400d11165cf65021849f50e4e1722755 0x218a07cd30f38a2c92114134945565c100308510719e75865b71a 0x218a07c61410800c43d045251359571b79d65a61720728930b38d
  | 1642662521 => indexedWitness 1 false 0x180421045349c6de74c1828803a12833452df24f1d45985da655 0x134212985da6420440c500671b75e2113562cf25f1d5320394892 0x227d28584d665d20e34324f2900605513062c451715a78200771b 0x227d08456810066de21c3c97603925185cd2d355908c1ca584443
  | 1670582265 => indexedWitness 2 true 0x210030a48f4c10c744e61f84b6a216074835b19c25441765e595 0x104ce5023482910d51010066dd5c57162df49e1cc6093e16626a0 0x2189f8155175904534820c00461c414c34f38824a2d961b71e75a 0x2189f80204310018571b79d61765a30b34e1c824a4523d05564d4
  | 1892376249 => indexedWitness 0 true 0xc2a27c714340b48e4de1088606dc34964f05700219151d59a615 0x204d27d61104423412830055d919b3183e26a13947877557082c9 0x2281f85349141551758e3cd30824b2841461c004309865e75c6da 0x227e18040c204014661769979d71b55651340f4522cc34e20724a
  | 1919286809 => indexedWitness 1 true 0x115f64e0803cc7177900c611a55b74788984a8182d3351588494 0xd2c98173d94127c86034401811166de15a1ca30239485355d89c 0x614810788232028139045349c6dd78b7c03498433d7598694559 0x1d25a34f4124430041850425135561d72db3992a07a285f21c60c
  | 2186459577 => indexedWitness 2 false 0x2285f80f38d30920b29b71e7596976051061c3080053496551414 0x2285f8144d559148f4040c018508179d71b6176992cc38d2891c8 0x1f80884a5c65843c754974e3057000814a20d12d035951e6d361a 0xc7e18845510c018175b5c508d2886541d325e5a061c49a2cf390
  | 2196347449 => indexedWitness 0 true 0x210f7a249f1e13200d824d2dd59441339c44a19b008697545059 0x1e69871f48c2050161110d039d2cf80d5194ca5466c90a15e2047 0xe34c3df5084e058a4420c101e75961788b49584940719b68511c 0xd25a79244010340f39929d6cb5c77e286031821c185081556513
  | 2413999481 => indexedWitness 1 false 0x217e088b28920c34f3996985db71d7871851010020d24d5591414 0x1f8a084f4114955944c310014608161765a79d71b38d30b1c8289 0x40212151c551634b3dc18204974c3838928107ca4595db79361a 0xd80b24345610018115a79b08c1ca5cf65060849f7557223944e1
  | 2968534841 => indexedWitness 1 false 0x218227c920b28c34f39c6de7576196830800451061d24d6550454 0x208a17d44d654f4114840c014604261765a71b79d1c828938d2cc 0xa31f01424b5561421dd20f3416c418e8508128834d95de71161a 0x934b80458344018115a6de1ca08c50e4e17227555cf65021849f
  | 3583773497 => indexedWitness 1 true 0x975635550868e3dc4124e119781e0d801b7c430745904b0a214a 0x25112d085831b18e4a079d5561d765a7c910089c21304a3c314d 0x31e59b6871a25cb41464234128e4437dd20f81361c115849485 0x1a0c936030679d54765f1162013d72904e161108b71b0053944a2
  | 3745517081 => indexedWitness 2 true 0x218007c260e5cd14f64140418c4c82c976229b0dc1d569149e594 0xc8a17c23482855dd6c118044311561c6923cb3901d365425e5a0 0x2085f8830810071851104524d65d454d30e3c920a2db71865e75a 0x1f8628020451800c44523d04d45562cc38d1c828969961779d71b
  | 3908811705 => indexedWitness 1 true 0x212021d04379c34a3d000714948c3867d885988b6966d14d7554 0x92e035b79a14728c0860400d11165cf65021849f50e4e1722755 0x208a17cd30f38a2c92114134945565c10020c510719e75865b71a 0x218227c61410800c43d045251359571b79d65a6172072892cc38d
  | 4028887033 => indexedWitness 1 true 0x50e060c18434e7997111c009755d6c184b7c889a2533d058a494 0x93602d94173c861f48344018158415a6de3021ca55d89c853394 0x8c0c18472623c52924d045b71e74e80420d7c62d65d8695519 0x1a74d2503d14830041460815564d464e2a01d76cb70860c7e17a2
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket26 : Nat → ModelWitness
  | 31976506 => indexedWitness 1 true 0x11e160c08034e7997100c419755d6c58897ca81a2d33d1588494 0xd8092d94173c861f48344018111615a6de1ca30285339455d89c 0xcc0818062623852904524db71e74f7c420d8472d65d8694559 0x1a25d3503d14830041460424d45563992a01d76cb21c60c85f7a2
  | 99778330 => indexedWitness 0 true 0x217c804d1cf74b6c971228c38041114660211980389e593517695 0x78898466d764128d08500311641171379469562074e3cb20c7d2 0x2089f84e3cd30824b2945565d045348308100510719e75961b71a 0x217e28061410801034d455640f45275e71b61765a20728938d30b
  | 627168410 => indexedWitness 1 false 0x218a07cf38d30a2c921c6de7576196810030851061d3496550454 0x218a07d44d654f4114840c018504279d71b65a6171c828930b38d 0xa32101724b5951421dd20f3416c418e7d18128834d951e71061a 0x980b34458344018179b6851ca30250e4e17227555cf65021849f
  | 876068794 => indexedWitness 2 false 0x228607da6585db71e7461c41420c004824b28c34e3d55914124d4 0x228607d85d969e75c6c51800421031c824a30b34e5564d44523d0 0xa3090077026c82ce7834e088646135f5040563d715a752415658 0x1341439715d6c604020a08d5444432583e166281a7921cc59c2df
  | 936578298 => indexedWitness 0 true 0x1897614e215f2a005734b3de59441221c44e11b08c6585470da 0x1c7986927cc2001445910d074e2cf4ca54651980d0a16c90475e2 0xc3ce3605894a254a4010020de7596147cb4d784844511b68719c 0x1a25e35244010340f29d64e2db1d78607e23187080811854d4595
  | 1212763578 => indexedWitness 1 true 0x602231a14765824e29110204d4c82c37dc81d84f7955d049b594 0x2024b34728c09e6da14118044358421849f3d76507227553944e1 0x2189f8071851020c10134914165d454920b28d30f39c6d865d79a 0x2189f8010861400c44523d059551320728930b38d79d71b65a617
  | 1648075386 => indexedWitness 1 true 0x11df68e0803cc7177900c419955b74588980a8582d3351588494 0xd24b8173d941f4886034401811166de15a1ca30285339455d89c 0x41c81858823612813904524dc6dd78b7c03098033d7598694559 0x1d68934f4124430041850424d45561d76cb3992a085f7a221c60c
  | 1825581946 => indexedWitness 1 true 0xe21f01b34f71d1421d330b24140418a897819843696792458554 0xd24b80569b7872823060405840d172275550e4e15cf65021849f 0x217e280920b28c34f3975955104524c30800451061dd79961b71a 0x2089f8451810801035955133d045261765a71b79d1c828938d2cc
  | 1847940186 => indexedWitness 1 false 0x228607c51071800430985da65b71d78b28920d30f3914155924d4 0x228607cf4114944d654310004218520728938d30b71b79d61765a 0x21212120434d034a39b00614974c3c78147d688b5d845c79565a 0x980d2c34445800461ca08c6de15a3d765021849f3944e1722755
  | 1850331450 => indexedWitness 1 false 0x1f8a08471851020c101761a65b71d78920b28d30f3914155924d4 0x217e088f4114944d558310004218520728930b38d79d71b65a617 0x1212530c149134a39b08614874c3c77d589680b5d841c79465a 0xb8093434445800461ca30279b6853d76502187d23944e1755722
  | 2751138618 => indexedWitness 0 false 0xd38f3207085e174b68308101349655e88a61b7c96441505061d1 0xd69e24e65d2971cb6d03c349100482189f60c21c042146595513 0x608f5a175f0603221d12cd25765a71e3956c801410a490603153 0x1879a70e74f2d044349f30800558480d5195464ca5e20470a16c9
  | 2934700218 => indexedWitness 1 true 0x2520944d755c18a3cc3458500c86517cb0626983966c480779d 0xa4c334101a1493c87066de7603925c755631885009950445f2e2 0x108941d865b70a2c92015928110e111301515f1825da74d30f39e 0x2141328015b70675e1d53203944a208110365a6177c92cf44858d
  | 3117318586 => indexedWitness 1 false 0x82c428980e0621cd09b71d7924d14067cc00584f0d9696517615 0x1a25d35351558518108400345240f21c60c85f7a264e2a01d76cb 0x93e15442881464d645d2cc39465240d8817c28170dc1de6006da 0xd8092c45860404432187d26505cf85339455d89c15a6de1ca302
  | 3348114170 => indexedWitness 0 true 0x217c02453c77436c171008418849334e60a31980b89e591517695 0x78898466d764128d08500341111674e3cb20c7d2713794695620 0x2089f84e3cd30824b2904524d455758308100510719e75865b71a 0x217e28061410800c440f4524d455675e71b61765a20728938d30b
  | 3409335610 => indexedWitness 0 true 0x2188e04b18970d78f75330a2004111076431588027db59251a5d5 0x218891d95db18234a04500358441162069579471339d2cf3087d2 0x207e284824b28e3cd31759551045348510718308101d79961c6da 0x207e284518204010359551340f45265a61771b75e30b38d289207
  | 3494481242 => indexedWitness 2 true 0x228027c060e5cd14f64340418c4c92c876129b05c1d569149e594 0x223217c23482855dd6c118044311561c6923cb40e1d36545a025e 0x1f8608830810071851114124d65d454d30e3c920a2db71865e75a 0x1f8608820451800c44523d04d45952cc38d1c828969961779d71b
  | 4066311418 => indexedWitness 1 true 0xc2200183cd5d91431d338b24140418a89d85b7c271569245e594 0xd2e024230728569e6c11805840d175572250e4e15cf65060849f 0x207e18830810041471965d55104524cf38c34920a2db71961e75a 0x1f8228420451801035565133d045238d2cc1c828961765a79d71b
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket27 : Nat → ModelWitness
  | 80363547 => indexedWitness 1 true 0xc05039445755c2021c414b8533c06927c33606581966ca88975e 0x34ca34005a14f2487066de48e76045f2e25040995c7556318850 0x1689015961b70a2c92014958170df1940111e11024da74f38d31e 0x2129340015b70679d4a250e1d532010308165a6172cf7c944858d
  | 266847099 => indexedWitness 1 false 0x228607c510718004309c6de75761968b28920d30e3d14165524d4 0x228607d44d654f4114840c00421851c828938d30b71b79d61765a 0xa32101224b4d01421dd20f3416c418e8147d68835d845e71565a 0x980d2c45834400461ca08c6de15a50e4e17227555cf65021849f
  | 511073403 => indexedWitness 1 false 0x218227c00430851061cd30f38824a2de75c6d761a650453496554 0x208a17ce34c2c81c92820401031465135953d04525d869971b75e 0x7ca85010d45238b1568831e050124f31d21b0867184d755e699 0x157d28423072810061160d115a6de39970d6203cb4c85dd509422
  | 686510715 => indexedWitness 1 true 0x57560555046420dc4d142229781e3d831b7c800b49a3473a1246 0x140912d08583066ce4a079d5c75953c314d21304a10089c65a7c9 0x31e41b68512244b59260334128e5c281d20f7d565c193849507 0x1a0cd26030679d1d53d720111665f2904e161108b00571b50e4a2
  | 727433243 => indexedWitness 2 false 0x2285f81c6de75761a6461c41420c004824b28c34e3d65514124d4 0x2285f81c6de7585d96861400421031c824a30b34e5564d44523d0 0x210030b74e7810c670f4e084a46215f5083561d725a6d2415658 0x104d439b75714604020a08d54444359c2df7921cc2583e16626a0
  | 1177724443 => indexedWitness 1 true 0xe22001934f6971421d330a24140418b89b7dd84379561245c594 0xd2602c728231b7856811805840d17227553944e15cf65021849f 0x227e18051071800430975955104524cb28920d30e3dc6d961d79a 0x2281f8410861401035955133d04521c828938d30b71b79d61765a
  | 1181819771 => indexedWitness 1 true 0xc22211c3cd6dd0470d338a24544008b8598177c661679241a554 0x2034b24569e6c23072860405844437557223944e160849f5cf650 0x2181f88b28920c34f3965d55124d04471851010020dd79961c6da 0x1f8a18051820401035565134523d061765a79d71b38d30b1c8289
  | 1204136667 => indexedWitness 1 true 0xd2e070438c14669d6133c829b5995c98437c089e0511d2542414 0x93602c861f4994173d10c058418155d89c85339415a6de3021ca 0x82842c984e0621cd0965d455d79c6c680c0057cf0d24d9691418 0x1a74d2514903c31005564d414608121c60c7e17a264e2a01d76cb
  | 1204365339 => indexedWitness 0 true 0x2084804f18d5cb68965228e30041114774311b7c289855351e716 0x78622423412995c66c014311641179471369562039d3cb3087d2 0x2181f8820c10061c511455759045348d30f38920b29b71961e75a 0x1f8a180204518010351355640f45230b38d20728965a61775e71b
  | 1284232347 => indexedWitness 2 true 0x1f84880a68764534660948c3844400c176209c2db3d55d341e594 0xc85f88234a21d6d71411801154431d365425e5a07186923cb390 0x2281f8471851010030945565d24d044d30e3cb28825c6d961e75a 0x227e18020461401034d45564523d02cc38d2891c879d71b617699
  | 1394286651 => indexedWitness 0 false 0x227e18041471820c101d79c6d761a64920b28f38d3114165524d4 0x2281f8555944d03d14840c004218528920730b38d71b75e65a617 0x1f88c04b1c94cf44d41e38a2006dc10650215784381261d695599 0x2124789611044300528108d6c665769562079471374e2cf20c7d2
  | 1453033115 => indexedWitness 1 true 0xa31f01724b61a1421d220f34140418e81b85d88379565345c594 0x92cd80728231a15b7811801160d150e4e17227555cf65021849f 0x208627c10030861c51155175904524cb28824d30e3db71961d79a 0x208627c10851801035135953d04521c828938d2cc65a61771b79d
  | 2004265979 => indexedWitness 1 true 0x218027d00c64522cf35b28e2407a214131a2171076144dc759556 0x108a17d10c458c08728004615a6de6145cd6554cb21c3c9760392 0x2085f89045349455758824b28e3cc3441461c004309865d79c6da 0x1f86280310204014661765a71b75e4523d05135562cc34e20724a
  | 2075008379 => indexedWitness 0 false 0x2281f84e3cd30a2c921761a65b71d781003085107193495590454 0x227e180f4114944d558310018504275e71b65a61720728930b38d 0x1f84024734558354151b08610875e3cc40a39280b89765c6914d8 0x784989044458314019b65704a08d3cb74e20c7d2794713695620
  | 2124714619 => indexedWitness 1 true 0x17961555006461dc49046139781d2d821b7cc10f4da2432a2342 0x25112e14183066ce4a079d1d755621304a3c314d65a7c910089c 0x3de49b6841624cb51060238128d5437dd20c81765c1d1849586 0x1a0c936030679d1d52013d765f11685340a61108b1406dc3944a2
  | 2204710875 => indexedWitness 1 true 0x401f2171c561934b39118304948c3c289b85d80a7956904dc594 0xd2c980728230569b7811800d15843d765060849f75572250e4e1 0x207e28410030841471924d14145565cb28824d30e3db71865d79a 0x207e28410851800c43d04525565131c828938d2cc61765a71b79d
  | 2498040091 => indexedWitness 1 true 0xa31f01724b6191421d220f34140418e85b81d88379569345c594 0x934b80728230569b7811801160d150e4e17227555cf65021849f 0x218227c10030841471955175904524cb28824d30e3db71961d79a 0x208a17c10851801035135953d04521c828938d2cc61765a71b79d
  | 2775648539 => indexedWitness 1 true 0x602231e14775b24e2d110304d4c82828577d980f696710498554 0x203492de6c568728230604044358421849f5cf65072275550e4e1 0x2281f84f38d30824b2934914165d45430810051061de75865b71a 0x227e18061410800c44523d059551379d71b61765a1c828938d30b
  | 2777961659 => indexedWitness 1 false 0x82842c980f0621cd09a6576124d140684c0057ce0dd79551c6d6 0x1a35d24518205655350010345240f70860c7e17a264e2a01d76cb 0x70e154c10634e4d645c14009465240180b7c889725e3db60a75a 0x980d2c60561004432187d26505cf15a6de3021ca89c55d853394
  | 2791786715 => indexedWitness 1 false 0x2181f88308100414719d79c6d969760f38d30920b290456553494 0x1f8a18155944d148f4040c008114638d30b20728961765a79d71b 0xc2221113cd4120470de38b24570008a8568147c65584dd6d765a 0x2034b2561110c004608c1ca15a79b75572250e4e160849f5cf650
  | 2872481627 => indexedWitness 2 false 0x217e089761a65d79c6cb28920e3cc3400420c41471955924d0454 0x1f8a08596985dc6dd7851800c40424523d059551320724a2cc34e 0xe20c1016c770d3cb7465627c05e12604021522930da794591619 0x1440e4c55db74600144354420a08d6626a06093e17162df1cc792
  | 3499189019 => indexedWitness 1 true 0x40212181c55d934b39118304948c3c289d81b7ca7156904de594 0xd80b24230728569e6c11800d15843d765060849f75572250e4e1 0x217e08830810041471924d14145565cf38d30920a2db71865e75a 0x1f8a08420451800c43d045255651338d30b1c828961765a79d71b
  | 3662154971 => indexedWitness 0 true 0x208402473056c378175008610849338d64b3d77ca89c59151a615 0x78622595c66c23412850034111162cf39d3087d2794713695620 0x2181f88a2c920e3cd3104534945565c510718100309d79865c6da 0x1f8a18051820400c43d045251355665a61775e71b30b38d207289
  | 4094074523 => indexedWitness 1 true 0x93e170428814669d6122cc39b5995cd8817c281e0d11d3540414 0xd8092c861f4994173d10c011618185339455d89c15a6de1ca302 0x82c428980e0621cd0945565dd79c6c67cc00584f0d24d9690458 0x1a25d3514903c31004d455614604221c60c85f7a264e2a01d76cb
  | 4170893243 => indexedWitness 1 false 0x2189f80f38d30a2c921e75c6d9697601003085107193496550454 0x2189f8165544d148f4040c018504279d71b65a61720728930b38d 0xe22211734f5950460de30b24570008a7d18128474d951d6d061a 0x2024b3561110c018179b6851ca30272275550e4e121849f5cf650
  | 4270919003 => indexedWitness 1 true 0xe05031445d59a2031461cb8533407128023df6de11564a8895d8 0x34cd28870f25a14005b19e48e7602e245f5040995565c760c850 0x1785025961e7461c510d4d58163df2943112e220e49a70308101b 0xa85341c6c500679d89250e54732044858d2cf7c965a617103081
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket28 : Nat → ModelWitness
  | 332700156 => indexedWitness 2 false 0x218a07de75c6d761a6420c00461c414c34f38824a2d6550453494 0x218a07de75c6d85d96861400810c430b34e1c824a4523d05564d4 0x210120e78b7400c770a45f88f4e116058c25419535a6d0497658 0x1340e51d6d714604008d20a44354449e1cc7162df6093e166281a
  | 381684732 => indexedWitness 2 false 0x1f8a08471851030810185da65d79b70920a2cd30e3d14155924d4 0x217e089148f4144d65431000421851c82892cc38d79d71b699617 0x227c28004cf48c1ce4036c610d7892885212d605715845c75565a 0x2231f8510c454004620a08d75b15771849a2cf40e6541d35a025e
  | 504339324 => indexedWitness 1 false 0xc3803cd88a1610c919d79b7134904428081017cb1da6565185d5 0x1d68d2555935061420440034913d07e17a221c60c1d76cb64e2a0 0xd2df5c638c1c44544de3c829665048984380089505c15d6026da 0x934b8161060404437d22185cf65055d89c8533946de15a3021ca
  | 582146172 => indexedWitness 1 false 0xa24420b84e0201cd09b71e7524d14067cc04588f0da656517615 0x975a3544d558614108400345240f21c60c7a285f64e2a01d72db 0x93605062881c44d645d2ce31565240f8818427d70dc15e6006da 0xd2e024458604044321849f6505cf39485355d89c6de15a1ca302
  | 844222460 => indexedWitness 1 false 0xe34030f88a12008919761a6534904437c814184b1de75551b716 0x1d25a3461410944d55801034913d07a285f21c60c1d72db3992a0 0x115f58e0803cc4544db0c611765048788984a8152de35c60875a 0xd2c980604458044349f2185cf6506de15a1ca30239485355d89c
  | 1470850716 => indexedWitness 1 false 0x227e084f38d30824b29a6585db71d7830810051061d3495590454 0x227e084f4114965544c310018504279d71b61765a1c828938d30b 0x602121714759434a3dc10304974c3828907d280b4d955b79161a 0xd8092c345610018179b15a1ca08c5cf65021849f72275550e4e1
  | 1881664828 => indexedWitness 1 false 0x980c0124d141c6de74438a8881e108b14d0df0463d45985da655 0x134212985da6420440c500675e71b1d53203948924483562cf25f 0x227d68595d261d20e34324f2940604553062c441315a78200771b 0x227d084568100679b76039221c3c95185cd2d355908c1ca584443
  | 1894518236 => indexedWitness 0 true 0x218002473056c374179008610849338d68b3d77ca89c591519615 0x78a12576466cd0812850034111162cf39d3087d2794713695620 0x2085f88a2c920c34f3904534945565c718510100309d79865c6da 0x1f8628051820400c43d045251355661765a75e71b38d30b207289
  | 2912545628 => indexedWitness 1 true 0xa32001d24b79c1421d220f34140418e7d88598836966d3457554 0x92e035b79a14728c0860401160d150e4e17227555cf65021849f 0x208a17cd30f38a2c92155175904524c10020c51061de75961b71a 0x218227c61410801035135953d045271b79d65a6171c82892cc38d
  | 3747271740 => indexedWitness 1 false 0x227e180718510004309e75c6d761968b28920d30e3d14165524d4 0x2281f8565544cf4114840c00421851c828938d30b79d71b61765a 0xe22001334f4901421de30a2416c418b8947d68435d845d71565a 0xd2602d61034400461ca08c79b15a7227553944e15cf65021849f
  | 3932967324 => indexedWitness 1 true 0x602231a14765724e29110304d4c82c285b7dd80f79561049c594 0x203492c728231e6c568118044358421849f3d765072275550e4e1 0x2281f8471851000430934914165d454b28920d30f39c6d865d79a 0x227e18010861400c44523d059551320728938d30b79d71b61765a
  | 4268729372 => indexedWitness 2 false 0x2089f84f38d30b28921b71e7596976010020c51061d3496550454 0x217e28144d559148f4040c018504279d71b6996171c82892cc38d 0x217c880a5c75843c650974e3057000c14220922d335955e6d161a 0xc89f8445510c018175b15720a08d6541d325e5a071849a3cb390
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket29 : Nat → ModelWitness
  | 59748509 => indexedWitness 1 true 0xe22001d34f79b1421d330b24140418a8977d9843696712458554 0xd2602db7856872823060405840d172275550e4e15cf65021849f 0x227e180d30f38824b2975955104524c30810051061de75961b71a 0x2281f8461410801035955133d045271b79d61765a1c828938d30b
  | 587223613 => indexedWitness 1 true 0x11f2570c161a34b3d008714848c38685b89d80a7956514dc594 0xb34980728231a15b7811800d11165cf6506087d250e4e1755722 0x1f8228410030861c51104534945565cb28824d30f39b71865d79a 0x207e18810851800c43d045251355620728938d2cc65a61771b79d
  | 722239613 => indexedWitness 2 true 0xe20d10140644c3ca4876a284062025f6c215d2de0d44d95dc595 0x144d03882823551110c10061576dd66281a2583e159c2df1cc792 0x227e18104534965d55071851020c004824b28c34f39865c6dd79a 0x2281f8410840c014665a61771b75e20724a30b34e5955134523d0
  | 863923357 => indexedWitness 1 true 0xe22101a34f6571421d330a24140418b89b7dd80379561245c594 0xd8092c728231e6c56811805840d17227553944e15cf65021849f 0x227e08471851000430975955104524cb28920d30e3dc6d961d79a 0x227e08410861401035955133d04521c828938d30b79d71b61765a
  | 887606141 => indexedWitness 1 true 0x11e070e0803cc69d6100c419b5995c58897ca85e2d3351548494 0xd2602c861f4994173d10c01811166de15a1ca30285339455d89c 0x82c428984e06218d0904524dd79c6c77cc00580f0d7598694559 0x1a7493514903c30041850424d455621c60c85f7a23992a01d76cb
  | 970261565 => indexedWitness 1 true 0xe05031445955e20318510b8533406128023df5da1d674a8896dc 0x34cd29a14004870f2466de48e7602e245f5040991d759560c850 0x1785005961c6ce3cd3054958161df0941110e20064da78b28921d 0xa85340501c6c679d89250e1d532065a61710308144858d2cf7c9
  | 1013752765 => indexedWitness 1 false 0x218227c920b28c34f3985da65b71d7830800451071924d5590454 0x208a17cf4114944d654310014604261765a71b79d20728938d2cc 0x211f21404355634a3db00714974c38685081288b4d95dc79161a 0x934b80344458018115a6de1ca08c5cf65021849f50e4e1722755
  | 1049081437 => indexedWitness 1 true 0x93615c42881467997122ce31855d6cf8818027da0d11d3580414 0xd80b2594173c86127c344011618139485355d89c15a6de1ca302 0x204c0038072213c529455759b71e74e7c424d8862d24d9690458 0x969d3503d148310051355614604264e2a01d72db70860c7a285f
  | 1482061501 => indexedWitness 2 true 0x228428005ce60d14f64340418c4c92c871f29d05e1d569149b594 0x2285f30828d0855db74118044311561c6923cb40e1d36545a025e 0x1f8228410030871851114124d65d454b28824d30e3db71865d79a 0x207e18810851800c44523d04d45951c828938d2cc69961771b79d
  | 1489119485 => indexedWitness 1 false 0x2181f89b71e75761a64824b28e3cc3461c51000430965524d1414 0x1f8a181c6dd7985d96861400c40814523d051355634e30b20724a 0x2084a7dd2ce79b0c71540860485e234911201030f45a715593619 0x108627db78568600144311608c1ca21c3c97603926145cd6554cb
  | 1581647421 => indexedWitness 1 false 0xa1d169250c3616406d754818b0457097d008489d5933d880378e 0x968334120f5df64458755d19e80c1406dc4a239485340a08b458 0x14d81d968058415075b71f3158522d421180e18d7972432a23c2 0x244b5075d559d7a019b48e85031804a2133c314d7c965a10089c
  | 1664947805 => indexedWitness 1 false 0x2189f8071851020c101a6585dd79b70920b28d30f3914155924d4 0x2189f81148f4165544c310004218520728930b38d79d71b65a617 0x602231314749124e29c10204d7882c37d581684f5d841b75465a 0x2024b3510d61000461ca30279b68521849f3d76507227553944e1
  | 1997715773 => indexedWitness 1 false 0x228217c718510004309c6de75761968b28920d30e3d14165524d4 0x228217d44d654f4114840c00421851c828938d30b79d71b61765a 0xa32001324b4901421dd20f3416c418e8547d68835d845e71565a 0x93602c45834400461ca08c79b15a50e4e17227555cf65021849f
  | 2186291901 => indexedWitness 1 false 0x8c0c18072623c529a65761045348e84420d7c62dd79551c6d6 0x1a35d24518205655350010340f45264e2a01d76cb70860c7e17a2 0x70e144c10634e5d255c14009061650180b7c889325e3db64a75a 0x980d2c60561000d16505cf2187d215a6de3021ca89c55d853394
  | 2279995485 => indexedWitness 1 false 0x2085f88b28920e3cd3196985dd79b7051061c10020d24d5591414 0x1f86281148f4155944c310014608165a61779d71b2cc38d1c8289 0x40223551c551724f2dc18204c7882838138507ce45959b75261a 0x202cd2510d610018168579b3021ca6087d25cf6507557223944e1
  | 2322148317 => indexedWitness 1 false 0x8c0c18072623c529e75b71045348e84420d7c62d96965185d5 0x1a35d25655350518204400340f45264e2a01d76cb70860c7e17a2 0xf2e144430e1465d255e3482906165098037c089305c1dd6426da 0x980d2d61060400d16505cf2187d289c55d85339415a6de3021ca
  | 2521175869 => indexedWitness 1 false 0xa19179250d32174061c5881cb0445c981008589955339b7c368f 0x968d0df6561012173d51dd19e80c00571b4a23944e129008b458 0xb4d83d968a58c3506dd79f1158920540918063857170c90211c8 0x1108b5155875dd7a019b48e8503187c965a89c10004a21314d3c3
  | 2698438525 => indexedWitness 0 false 0x2281f8461c51020c101b71e75761a64920b28d30f3914165524d4 0x227e18144d55903d14840c004218520728930b38d75e71b65a617 0x1f84804f1cd48b44941d28e3006dc10650215680389361e6955d9 0x784988459044300504a08d19b65779471369562074e2cf20c7d2
  | 2802714557 => indexedWitness 2 false 0x2189f81c6de75761a64a2c824e3cc3441471800420d65524d1414 0x2189f81c6de7585d96861400c40814523d05564d430b34e1c824a 0x210030a74f7810c770e55f84b5e216048835019125a6d4593619 0x104ce51b75714600144354408d20a7162df49e1cc6093e16626a0
  | 3158542333 => indexedWitness 1 true 0x93605c62881c47997122ce31855d6cf8818427da0d1153580414 0xd2e02594173c86127c344011618139485355d89c6de15a1ca302 0x204c0038472203c529455759b71e74e7c424d8862d3499690458 0x975a3503d148310051355618504264e2a01d72db70860c7a285f
  | 3427725725 => indexedWitness 0 false 0x2189f80e3cd30824b29b71d79761a643081005107193496550454 0x2189f8135155903d14840c018504275e71b61765a20728938d30b 0x207c804d1cf58b50955d28c3806dc14644211284389765e6904d8 0x726284459044314019b5d904a34271379469562074e3cb20c7d2
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket30 : Nat → ModelWitness
  | 48340510 => indexedWitness 1 false 0x208a17cd30f38a2c92185da65b71d7810020c5107193495590454 0x218227cf4114944d654310018504271b79d65a6172072892cc38d 0x21202160435d534a3db00714974c3867d185288b4d951c79061a 0x92e03434445801816de6851ca3025cf65021849f50e4e1722755
  | 162993950 => indexedWitness 1 true 0xe22101e34f75b1421d330b24140418a8977d9803696712458554 0xd8092de6c56872823060405840d172275550e4e15cf65021849f 0x227e084f38d30824b2975955104524c30810051061de75961b71a 0x227e08461410801035955133d045279d71b61765a1c828938d30b
  | 271494750 => indexedWitness 1 true 0x11615cc08034e7997100c611855d6c788980a7da2d33d1588494 0xd80b2594173c86127c344018111615a6de1ca30239485355d89c 0x204c00380622138529045349b71e74f7c424d8872d65d8694559 0x969d3503d14830041460425135563992a01d72db21c60c7a285f
  | 1483704798 => indexedWitness 1 true 0x212021904369734a39000614948c3c785b7dd88b7956114dc594 0x93602c728231b7856811800d11163d765021849f3944e1722755 0x228217c51071800430914134945565cb28920d30f39c6d865d79a 0x228217c10861400c43d045251359520728938d30b71b79d61765a
  | 1710595870 => indexedWitness 2 false 0x1f8a084f38d30b28921c6de7596976010020c51061d3496550454 0x217e08944d655148f4040c018504279d71b6996171c82892cc38d 0x227ca8085c75843c650b74e3057010c042109225335955e6d161a 0x2231f8445510c018175b15720a08d6541d35a025e71849a3cb40e
  | 1764924574 => indexedWitness 1 false 0x82c428984e06218d0976196924d14077cc00580f0dd79551b716 0x1a74934518109351558010345240f21c60c85f7a23992a01d76cb 0x11e054c08034e4d645b0c41946524058897ca8572de3dc60875a 0xd2602c60445804432187d26505cf15a6de1ca30285339455d89c
  | 1842468926 => indexedWitness 1 false 0xc3c038d88a1610891976196934904437c810180b1de75551b716 0x1d6893461410935155801034913d085f7a221c60c1d76cb3992a0 0x11df5ce0803cc4544db0c419665048588980a8552de35c60875a 0xd24b8060445804437d22185cf6506de15a1ca30285339455d89c
  | 2471945886 => indexedWitness 1 false 0x1789b3d55924c20c100979a8582e031921c35f38a754405107191 0x214d02951cc81439289d7866dc0057c92cf44858d08110365a617 0x25d09a79465110a30f38781b0c859c7cb0625d53584068454d2 0xa0d335d80e49e6c624f21c0406855951d731885050409945f2e2
  | 2507352254 => indexedWitness 1 true 0xb3626c020a04269d61224e31c5995cf8458067de1d00d3544454 0x2034b2486127d94173d10c011604639485389c55d1ca30215a6de 0xa24420b7ce02118d09551759d79c6c780c04588f0d04596924d8 0x968d7514903c310051359504214621c60c7a285f3992a01d72db
  | 2622578622 => indexedWitness 1 true 0xa32101d24b79c1421d220f34140418e7d88198836966d3457554 0x980b35b79a14728c0860401160d150e4e17227555cf65021849f 0x218a07cd30f38a2c92155175904524c10030851061de75961b71a 0x218a07c61410801035135953d045271b79d65a6171c828930b38d
  | 2698911198 => indexedWitness 1 true 0xa31f01b24b71d1421d220f34140418e857819883696793458554 0x934b80569b7872823060401160d150e4e17227555cf65021849f 0x218227c920b28c34f3955175904524c30800451061dd79961b71a 0x208a17c51810801035135953d045261765a71b79d1c828938d2cc
  | 2769477054 => indexedWitness 1 true 0x831f05b2c971e1421d228f34040418e817899843696753458554 0xb24d81a15b7872823060401160d150e4e17557225cf6502187d2 0x1f86280920b28e3cd3145575904524c30800451061dd79961b71a 0x2085f8851810801035135563d045265a61771b79d1c828938d2cc
  | 2771802878 => indexedWitness 1 true 0x805029445b59830210718f8122c07537c326279c1555ce84d699 0xa0d33493c870101a15b19e39276050409945f2e25951d7318850 0x148903d961d7820c10094d78552e031621135f38a49a6c510719c 0x214d029b70014679d50e4a25473207c92cf44858d08110365a617
  | 2809852158 => indexedWitness 2 false 0x2089f85c6de75761a6420c00461c414c34f38824a2d6550453494 0x217e281c6de7585d96861400810c430b34e1c824a4523d05564d4 0x210030a74f7810c770e45f80b4e216158835419525a6d0497658 0x1039351b75714604008d20a4435447162df49e1cc6093e16626a0
  | 2833972286 => indexedWitness 1 true 0xa32101d24b79b1421d220f34140418e8177d9883696713458554 0x980d2db7856872823060401160d150e4e17227555cf65021849f 0x228607cd30f38824b2955175904524c30810051061de75961b71a 0x228607c61410801035135953d045271b79d61765a1c828938d30b
  | 2869079998 => indexedWitness 1 false 0x2181f89761a65b71e74824b28e3cc3441461c00430955924d1414 0x1f8a18185d969c6dd7851800c40814523d05135562cc34e20724a 0x208427db0c671d2cf35428e2405e214131321010745a795592619 0x108627c569b7860014431163021ca6145cd6554cb21c3c9760392
  | 3214585406 => indexedWitness 1 false 0x207e188b28920e3cd31d79c6d76196871841410020d24d6551414 0x1f8228555944cf4114840c014608165a61779d71b38d2cc1c8289 0xc2200153cd5171431de38a2416c418b8928507c245959d71361a 0xd2e025610344018168579b08c1ca7557223944e15cf65060849f
  | 3389921022 => indexedWitness 1 true 0xc05039445755c2021c414b8133c06927c33616581966ca88975e 0x329334005a14f2487066de48e76045f2e25040995c7556318850 0x1689015961b70a2c92014958570df1940111e01024da74f38d31e 0x214ca40015b70679d4a250e1d532010308165a6172cf7c944858d
  | 3584114206 => indexedWitness 1 false 0x1989b3555924c20c100979885a2df39721c3e030a754407185111 0x214ca4151cc81289439d7866dc0052cf7c944858d10308165a617 0x425d19a79465100a30f38381c1c85db7cb161595358402881493 0x329335d81239e6c63c921c0016855951d731885045f2e2504099
  | 3721339678 => indexedWitness 1 false 0x227e180718510004309a6585db71d78b28920d30f3914155924d4 0x2281f84f4114965544c310004218520728938d30b79d71b61765a 0x602021314749034a39c10204974c3c38947d684b5d845b79565a 0xd2602c34561000461ca08c79b15a3d765021849f7227553944e1
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def witnessBucket31 : Nat → ModelWitness
  | 1199839 => indexedWitness 1 true 0x7ca81b1cd71d38b1998831615c124f31221008445679a613515 0x1549f84569b78458344600108c1ca39970d6203cb7574c8509422 0x208627c824b28d30e3c51071800420d75955104524dd79c6d961a 0x208627c51840c008138d30b1c824a5d869971b75e5135953d0452
  | 182502271 => indexedWitness 1 false 0x1f82188b28920e3cd31b71e7576196871841410020d24d6551414 0x1f8218944d558f4114840c014608165a61779d71b38d2cc1c8289 0x83200552c951714219d28e3406c41cf8528907c345959e71361a 0xb36024458344018168579b08c1ca3944e17557223d76502187d2
  | 350482879 => indexedWitness 1 false 0x208a17c51071820c10185da65b71d78920a2cd30f3914155924d4 0x218227cf4114944d65431000421852072892cc38d71b79d65a617 0x21202120434d134a39b00614974c3c77d585688b5d841c79465a 0x92e03434445800461ca3026de6853d765021849f3944e1722755
  | 454243551 => indexedWitness 1 true 0x832005c2c96de14219228e3404041cf8598977c361675345a554 0xb36025a15e6c23072860401160d13944e17557223d76502187d2 0x1f82188b28920e3cd3145575904524c71841410020dd79961c6da 0x1f8218851820401035135563d045265a61779d71b38d2cc1c8289
  | 471132383 => indexedWitness 1 false 0x228217cf38d30824b29c6de7576196830810051061d3496550454 0x228217d44d654f4114840c018504279d71b61765a1c828938d30b 0xa32001724b5941421dd20f3416c418e8507d28834d955e71161a 0x93602c458344018179b15a1ca08c50e4e17227555cf65021849f
  | 520401567 => indexedWitness 2 true 0x600530948f4c41c340e7a284872005f5ca35909a2d445d6d8556 0x144d03951110c82823400466dd1577162df1cc79266281a6093e1 0x227e18145575924d140f38d30a2c82400420c414719961e75b71a 0x2281f8440c108018571b75e65a6175955134523d020724a2cc34e
  | 1148217887 => indexedWitness 0 false 0x2189f80e3cd30824b29761969b71e743081005107193495590454 0x2189f8103d149351558310018504275e71b61765a20728938d30b 0x207c02453c758350155b08418875e34e44a31284b89765c6904d8 0x726285044458314019b5d904a34274e3cb20c7d2713794695620
  | 1338985663 => indexedWitness 2 false 0x30238d7c918f88b11e75c6d349044184a1c380815761651a655 0x193497565544c20451840034913d069f7a160c7082db1d72a03a2 0x1f80f84d0140572950ce78b2566514901a24c430521b09d60771a 0xc7e189510118044369261c2cf40e8167895194c708d20a5c56dd
  | 1471532703 => indexedWitness 1 true 0x11f2570c161a34b3d008714848c38681b89d84a7956514dc594 0xb24d80728231a15b7811800d11165cf6506087d250e4e1755722 0x1f8628010030861c51104534945565cb28824d30f39b71865d79a 0x2085f8810851800c43d045251355620728938d2cc65a61771b79d
  | 1563802655 => indexedWitness 0 false 0x227e08461c51020c10196985db71e74920b28d30f3914155924d4 0x227e08503d14955944c310004218520728930b38d75e71b65a617 0x1f8842433c148744541c18200875e30e50a35680b85361b6955d9 0x211c989045610300504a08d19b65774e2cf20c7d2695620794713
  | 1651736191 => indexedWitness 0 false 0xd38f3217095e278b6410020d349655d80a61b7c86841505061d1 0x1a78d25939d2875cb6d03c349100482189f60c7080421464d4595 0x408d5a076105f3a21502cf25765a71e3156c801418a4916031d3 0x1871e68e74f2d044349f30800511651980d5464ca0475e20a16c9
  | 1659854879 => indexedWitness 1 false 0x1f8608830810061c511b71e75761968d30e3c920a2d0456553494 0x1f8608944d558f4114840c00811462cc38d1c828965a61779d71b 0x83210512c941314319d28f3406c41ce8178947c255849e71665a 0xb80d2445834400463021ca68579b50e4e17557223d76506087d2
  | 1830933119 => indexedWitness 2 true 0x2280a7c87066c534774b48c3844410806610d72583d679341a554 0x223217c55dd6c23482860401154431d36545a025e61c6922cf40e 0x1f86088b28920f38d3155165d24d04451061c10020dd79961c6da 0x1f8608851820401034d45954523d069961779d71b2cc38d1c8289
  | 2337981023 => indexedWitness 2 false 0x227e085b71e7596985c71851020c004824a2cc34f3965514124d4 0x227e085c6dd7996985c614004210320724a2cc34e5955134523d0 0x600430974e7851c26cf4e280846105f50a3560d72da712415658 0x1441339b7455c604020a08d54444359c2df1cc7926626a02583e1
  | 2466468159 => indexedWitness 2 false 0x218a07da6585db71e74308004718414c34e3c824b295590453494 0x218a07d85d969e75c6c51800810c42cc34e20724a4913d05954d4 0xa3090067036c82cf78245f8874e136058405439515a750497658 0x1340e51715d6c604008d20a4435446093e166281a49e1cc7162df
  | 2523706527 => indexedWitness 0 true 0x1a27cb24f4c744341e2048606dc04564235730e29251d59a615 0x204d27d61104423412830056c66577082c97877556a139460c3e2 0x2181f89551759349140e3cd30824b2841471800420d961e75c6da 0x1f8a18040c204018571b79d69961755651340f45230b34e1c824a
  | 2812684991 => indexedWitness 1 false 0x1789b1d559044a2c92017598180e111a01c15f18279448d30f393 0x2141328754c80e51289d7860056dc08110365a6177c92cf44858d 0x25d09a79061518a3cc34585b0c849c7cb0624d13995048075d6 0xa4c335d80e49e19b04068524f21c5c755631885009950445f2e2
  | 2856025343 => indexedWitness 1 false 0x1f86088b28920e3cd31761a65b71d7851061c10030924d5591414 0x1f86088f4114944d558310014608165a61779d71b2cc38d207289 0x1212550c151734a39b08614874c3c78138907cb45959c79261a 0xb80d24344458018168579b3021ca3d76502187d23944e1755722
  | 2879642399 => indexedWitness 1 false 0x2181f89b71e75761a6400430861c414e3cd30824b296550453494 0x1f8a181c6dd7985d96861400810c434e30b20724a4523d0513556 0x2084a7dd2ce79b0c71500860484e234911601430f55a711497658 0x108627db78568604008c1ca44311621c3c97603926145cd6554cb
  | 2938399903 => indexedWitness 1 false 0x82c428980e06218d0976196924d14077cc00584f0dd79551b716 0x1a25d34518109351558010345240f21c60c85f7a23992a01d76cb 0x11e154c08034e4d645b0c41946524058897ca8172de3dc60875a 0xd8092c60445804432187d26505cf15a6de1ca30285339455d89c
  | 3009826271 => indexedWitness 0 false 0x2285f80c34f38a2c921b71d797619681003087185113496550454 0x2285f81351558f4114840c018504271b75e65a61728920730b38d 0x1f80804d14f5cb54951d28c3806dc1c440219384389665e691498 0x72618845904431406c665728108d7137946956203cb74e20c7d2
  | 3171276959 => indexedWitness 1 false 0x41881c58833612c139d79b7114124ca8003097c23da6565185d5 0x1d68d2555935061420440033d04911d76cb64e2a07e17a270860c 0xd2df4c638c1c45505de3c829261458984380089105c15d6426da 0x934b8161060400d15cf6507d221855d89c8533946de15a3021ca
  | 3196226271 => indexedWitness 1 true 0x212021904369834a39000614948c3c77dc85d88b7955d14db594 0x92e034728c09b79a1411800d11163d765021849f3944e1722755 0x208a17c51071820c10114134945565c920a2cd30f39c6d865d79a 0x218227c10861400c43d04525135952072892cc38d71b79d65a617
  | 3213930943 => indexedWitness 0 false 0x217e28000430861c511e75c6d761968d30f38b289210456553494 0x2089f8565544cf4114840c008114630b38d28920765a61771b75e 0x2088e04b10944d4cf49e30a2006dc1c55831958427d061d697519 0x212621d611044300508d2816576c66206957947133cb39d3087d2
  | 3237891071 => indexedWitness 1 false 0x1f82188b28920e3cd31761a65b71d7871841410030924d5591414 0x1f82188f4114944d558310014608165a61779d71b38d2cc207289 0x1202550c151734a39b08614874c3c78528907cb45959c79361a 0xb36024344458018168579b08c1ca3d76502187d23944e1755722
  | 3353127423 => indexedWitness 0 false 0xf30d3a178861f6cb6820c101349655c88a5dd8096461d0504151 0xd78969d28e6571db2d03c349100489f82160c21c146042556513 0x600b5e079f0e22211d13c935665a71d2956cc09410e4d0601152 0x1a61e71d38f2d04437d23081405845464ca80d5195e20476c90a1
  | 3774106431 => indexedWitness 0 true 0x83a27c304744f4ca49e00c8606dc24d64b15710609051d59a615 0x204d27d61104423412830056576c66a13943183e27082c9787755 0x2181f89141349759550e3cd30824a2c41461c004309865e75c6da 0x1f8a18040c204014669961771b79d5565133d04522cc34e20724a
  | 3868488383 => indexedWitness 0 true 0x1a27cb24f4c744341820486065a04574235b30e29251755e716 0x204d27c23412904561000c56c66577082c97877556a139460c3e2 0x2181f8955175934914020c100414718c34f38824a2d961b71e75a 0x1f8a180204310018571b79d69961730b34e1c824a40f452556513
  | 3961789983 => indexedWitness 1 false 0x227e084718510004309a6585db71d78b28920d30f3914155924d4 0x227e084f4114965544c310004218520728938d30b79d71b61765a 0x602121314749034a39c10204974c3c38947d680b5d845b79565a 0xd8092c34561000461ca08c79b15a3d765021849f7227553944e1
  | 4048914751 => indexedWitness 0 false 0x2181f8985da65e75c6ce3cd30824a2c41461c0043095593491414 0x1f8a181a6585dc6de7451801030815565133d04522cc34e20724a 0x83a27c304770f78a75700c86051524d48b15010609b696653458 0x204d27d95db1850c058441108d04a6a13943183e27082c9787755
  | _ => defaultWitness
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def allModelAt (state : Nat) : ModelWitness :=
  let key := state % 4294967291
  match key % 32 with
  | 0 => witnessBucket0 key
  | 1 => witnessBucket1 key
  | 2 => witnessBucket2 key
  | 3 => witnessBucket3 key
  | 4 => witnessBucket4 key
  | 5 => witnessBucket5 key
  | 6 => witnessBucket6 key
  | 7 => witnessBucket7 key
  | 8 => witnessBucket8 key
  | 9 => witnessBucket9 key
  | 10 => witnessBucket10 key
  | 11 => witnessBucket11 key
  | 12 => witnessBucket12 key
  | 13 => witnessBucket13 key
  | 14 => witnessBucket14 key
  | 15 => witnessBucket15 key
  | 16 => witnessBucket16 key
  | 17 => witnessBucket17 key
  | 18 => witnessBucket18 key
  | 19 => witnessBucket19 key
  | 20 => witnessBucket20 key
  | 21 => witnessBucket21 key
  | 22 => witnessBucket22 key
  | 23 => witnessBucket23 key
  | 24 => witnessBucket24 key
  | 25 => witnessBucket25 key
  | 26 => witnessBucket26 key
  | 27 => witnessBucket27 key
  | 28 => witnessBucket28 key
  | 29 => witnessBucket29 key
  | 30 => witnessBucket30 key
  | 31 => witnessBucket31 key
  | _ => defaultWitness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
def exactProgram (k : Fin 22) : Cert :=
  Program.fromSeed allModelAt 96 (seed (rep k) true) (seed (rep k) false)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4382 :
    checkFrom b c (exactProgram 0) (seed (rep 0) true) (seed (rep 0) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4396 :
    checkFrom b c (exactProgram 1) (seed (rep 1) true) (seed (rep 1) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4397 :
    checkFrom b c (exactProgram 2) (seed (rep 2) true) (seed (rep 2) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4398 :
    checkFrom b c (exactProgram 3) (seed (rep 3) true) (seed (rep 3) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4412 :
    checkFrom b c (exactProgram 4) (seed (rep 4) true) (seed (rep 4) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4414 :
    checkFrom b c (exactProgram 5) (seed (rep 5) true) (seed (rep 5) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4458 :
    checkFrom b c (exactProgram 6) (seed (rep 6) true) (seed (rep 6) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4459 :
    checkFrom b c (exactProgram 7) (seed (rep 7) true) (seed (rep 7) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4668 :
    checkFrom b c (exactProgram 8) (seed (rep 8) true) (seed (rep 8) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4669 :
    checkFrom b c (exactProgram 9) (seed (rep 9) true) (seed (rep 9) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4680 :
    checkFrom b c (exactProgram 10) (seed (rep 10) true) (seed (rep 10) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4681 :
    checkFrom b c (exactProgram 11) (seed (rep 11) true) (seed (rep 11) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4683 :
    checkFrom b c (exactProgram 12) (seed (rep 12) true) (seed (rep 12) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4697 :
    checkFrom b c (exactProgram 13) (seed (rep 13) true) (seed (rep 13) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4698 :
    checkFrom b c (exactProgram 14) (seed (rep 14) true) (seed (rep 14) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4699 :
    checkFrom b c (exactProgram 15) (seed (rep 15) true) (seed (rep 15) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4700 :
    checkFrom b c (exactProgram 16) (seed (rep 16) true) (seed (rep 16) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4702 :
    checkFrom b c (exactProgram 17) (seed (rep 17) true) (seed (rep 17) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4732 :
    checkFrom b c (exactProgram 18) (seed (rep 18) true) (seed (rep 18) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4954 :
    checkFrom b c (exactProgram 19) (seed (rep 19) true) (seed (rep 19) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4970 :
    checkFrom b c (exactProgram 20) (seed (rep 20) true) (seed (rep 20) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programMask4972 :
    checkFrom b c (exactProgram 21) (seed (rep 21) true) (seed (rep 21) false) = true := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem programClassifies : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 := by
  apply target_of_certificates exactProgram
  intro i
  fin_cases i
  · exact programMask4382
  · exact programMask4396
  · exact programMask4397
  · exact programMask4398
  · exact programMask4412
  · exact programMask4414
  · exact programMask4458
  · exact programMask4459
  · exact programMask4668
  · exact programMask4669
  · exact programMask4680
  · exact programMask4681
  · exact programMask4683
  · exact programMask4697
  · exact programMask4698
  · exact programMask4699
  · exact programMask4700
  · exact programMask4702
  · exact programMask4732
  · exact programMask4954
  · exact programMask4970
  · exact programMask4972

end Cage70.Checker

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R1_H1_R1_H1_R1_H2_R3_H1_R2_H1_R1.H2 :=
  Cage70.Checker.programClassifies
