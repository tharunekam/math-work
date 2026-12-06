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
  unfold tailBlock excessIndex
  rw [liftTail4_ge, liftTail4_ge]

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
