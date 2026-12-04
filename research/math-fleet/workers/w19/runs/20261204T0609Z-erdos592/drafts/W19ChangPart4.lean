/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19ChangPart3

namespace Erdos590Finite
open Cardinal Ordinal Filter Set
open scoped Classical

/- ### Section 4: Block Cursor Utilities and Larson's Lemma 3.7 -/

def ListLt (u v : List ℕ) : Prop := ∀ a ∈ u, ∀ b ∈ v, a < b

lemma listLt_trans {u v w : List ℕ} (hv : v ≠ [])
    (h1 : ListLt u v) (h2 : ListLt v w) : ListLt u w := by
  intro a ha c hc
  cases v with
  | nil => exact absurd rfl hv
  | cons b _ => exact lt_trans (h1 a ha b (by simp)) (h2 b (by simp) c hc)

lemma listLt_append_right {u v w : List ℕ} :
    ListLt u (v ++ w) ↔ ListLt u v ∧ ListLt u w := by
  simp only [ListLt, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha b hb => h a ha b (Or.inl hb), fun a ha c hc => h a ha c (Or.inr hc)⟩
  · rintro ⟨h1, h2⟩ a ha x (hx | hx)
    · exact h1 a ha x hx
    · exact h2 a ha x hx

lemma listLt_append_left {u v w : List ℕ} :
    ListLt (u ++ v) w ↔ ListLt u w ∧ ListLt v w := by
  simp only [ListLt, List.mem_append]
  constructor
  · intro h; exact ⟨fun a ha c hc => h a (Or.inl ha) c hc, fun b hb c hc => h b (Or.inr hb) c hc⟩
  · rintro ⟨h1, h2⟩ x (hx | hx) c hc
    · exact h1 x hx c hc
    · exact h2 x hx c hc

lemma strictSorted_append {u v : List ℕ}
    (hu : StrictSorted u) (hv : StrictSorted v) (huv : ListLt u v) :
    StrictSorted (u ++ v) :=
  List.pairwise_append.mpr ⟨hu, hv, huv⟩

lemma listAllIn_append {u v : List ℕ} {S : Set ℕ} :
    ListAllIn (u ++ v) S ↔ ListAllIn u S ∧ ListAllIn v S := by
  simp only [ListAllIn, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

lemma mem_interact_iff :
    ∀ (as bs : List (List ℕ)) (x : ℕ),
      x ∈ interact as bs ↔ (∃ u ∈ as, x ∈ u) ∨ (∃ v ∈ bs, x ∈ v)
  | [], bs, x => by simp [interact]
  | a :: as, [], x => by simp [interact]
  | a :: as, b :: bs, x => by
    simp only [interact, List.mem_append, mem_interact_iff as bs, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((h | h) | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

lemma listAllIn_interact {as bs : List (List ℕ)} {S : Set ℕ}
    (ha : ∀ u ∈ as, ListAllIn u S) (hb : ∀ v ∈ bs, ListAllIn v S) :
    ListAllIn (interact as bs) S := by
  intro x hx
  rcases (mem_interact_iff as bs x).mp hx with ⟨u, hu, hxu⟩ | ⟨v, hv, hxv⟩
  · exact ha u hu x hxu
  · exact hb v hv x hxv

lemma strictSorted_interact :
    ∀ (as bs : List (List ℕ)),
      bs.length ≤ as.length → as.length ≤ bs.length + 1 →
      (∀ u ∈ as, u ≠ [] ∧ StrictSorted u) →
      (∀ v ∈ bs, v ≠ [] ∧ StrictSorted v) →
      (∀ (t : ℕ) (h1 : t < as.length) (h2 : t < bs.length), ListLt (as[t]) (bs[t])) →
      (∀ (t : ℕ) (h1 : t < bs.length) (h2 : t + 1 < as.length), ListLt (bs[t]) (as[t + 1])) →
      StrictSorted (interact as bs)
  | [], [], _, _, _, _, _, _ => List.Pairwise.nil
  | [], _ :: _, hle, _, _, _, _, _ => by simp at hle
  | [a], [], _, _, has, _, _, _ => by
    simp only [interact, List.flatten_cons, List.flatten_nil, List.append_nil]
    exact (has a (by simp)).2
  | _ :: _ :: _, [], _, hge, _, _, _, _ => by simp at hge
  | a :: as, b :: bs, hle, hge, has, hbs, hab, hba => by
    have hle' : bs.length ≤ as.length := by simp at hle; omega
    have hge' : as.length ≤ bs.length + 1 := by simp at hge; omega
    have ha := has a (by simp)
    have hb := hbs b (by simp)
    have has' : ∀ u ∈ as, u ≠ [] ∧ StrictSorted u := fun u hu => has u (by simp [hu])
    have hbs' : ∀ v ∈ bs, v ≠ [] ∧ StrictSorted v := fun v hv => hbs v (by simp [hv])
    have hab0 : ListLt a b := hab 0 (by simp) (by simp)
    have hab' : ∀ (t : ℕ) (h1 : t < as.length) (h2 : t < bs.length), ListLt (as[t]) (bs[t]) :=
      fun t h1 h2 => hab (t + 1) (by simp; omega) (by simp; omega)
    have hba' : ∀ (t : ℕ) (h1 : t < bs.length) (h2 : t + 1 < as.length),
        ListLt (bs[t]) (as[t + 1]) :=
      fun t h1 h2 => hba (t + 1) (by simp; omega) (by simp; omega)
    have hrest : StrictSorted (interact as bs) :=
      strictSorted_interact as bs hle' hge' has' hbs' hab' hba'
    -- Show `ListLt b (interact as bs)` by bounding every element of `as` and `bs` from below by `b`
    have hchain : ∀ k (hk : k < as.length), ListLt b (as[k]) := by
      intro k
      induction k with
      | zero => intro hk; exact hba 0 (by simp) (by simp; omega)
      | succ k ihk =>
        intro hk
        have hk' : k < as.length := by omega
        have hkb : k < bs.length := by omega
        have h1 : ListLt b (as[k]) := ihk hk'
        have h2 : ListLt (as[k]) (bs[k]) := hab' k hk' hkb
        have h3 : ListLt (bs[k]) (as[k + 1]) := hba' k hkb hk
        have hne_ak : as[k] ≠ [] := (has' _ (List.getElem_mem hk')).1
        have hne_bk : bs[k] ≠ [] := (hbs' _ (List.getElem_mem hkb)).1
        exact listLt_trans hne_bk (listLt_trans hne_ak h1 h2) h3
    have hb_lt_rest : ListLt b (interact as bs) := by
      intro x hx y hy
      rcases (mem_interact_iff as bs y).mp hy with ⟨u, hu, hyu⟩ | ⟨v, hv, hyv⟩
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        exact hchain k hk x hx y hyu
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
        have hka : k < as.length := by omega
        have h1 : ListLt b (as[k]) := hchain k hka
        have h2 : ListLt (as[k]) (bs[k]) := hab' k hka hk
        exact listLt_trans (has' _ (List.getElem_mem hka)).1 h1 h2 x hx y hyv
    have ha_lt_rest : ListLt a (interact as bs) := listLt_trans hb.1 hab0 hb_lt_rest
    simp only [interact, List.append_assoc]
    exact strictSorted_append ha.2 (strictSorted_append hb.2 hrest hb_lt_rest)
      (listLt_append_right.mpr ⟨hab0, ha_lt_rest⟩)

def block (e : ℕ → ℕ) (start len : ℕ) : List ℕ :=
  (List.range len).map (fun t => e (start + t))

lemma block_length (e : ℕ → ℕ) (s l : ℕ) : (block e s l).length = l := by
  simp [block]

lemma block_ne_nil {e : ℕ → ℕ} {s l : ℕ} (hl : 0 < l) : block e s l ≠ [] := by
  intro h
  have := congrArg List.length h
  simp [block] at this
  omega

lemma block_mem_iff {e : ℕ → ℕ} {s l u : ℕ} :
    u ∈ block e s l ↔ ∃ t < l, e (s + t) = u := by
  simp [block]

lemma block_mem_range {e : ℕ → ℕ} {s l : ℕ} :
    ListAllIn (block e s l) (Set.range e) := by
  intro u hu
  rcases block_mem_iff.mp hu with ⟨t, _, rfl⟩
  exact ⟨s + t, rfl⟩

lemma block_strictSorted {e : ℕ → ℕ} (he : StrictMono e) (s l : ℕ) :
    StrictSorted (block e s l) := by
  unfold StrictSorted block
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp fun h => he (by omega)

lemma block_lt_block {e : ℕ → ℕ} (he : StrictMono e) {s₁ l₁ s₂ l₂ : ℕ}
    (h : s₁ + l₁ ≤ s₂) : ListLt (block e s₁ l₁) (block e s₂ l₂) := by
  intro a ha b hb
  rcases block_mem_iff.mp ha with ⟨t₁, ht₁, rfl⟩
  rcases block_mem_iff.mp hb with ⟨t₂, ht₂, rfl⟩
  exact he (by omega)

lemma accLengths_append (acc : ℕ) (ls₁ ls₂ : List (List ℕ)) :
    accLengths acc (ls₁ ++ ls₂) =
      accLengths acc ls₁ ++ accLengths (acc + ls₁.flatten.length) ls₂ := by
  induction ls₁ generalizing acc with
  | nil => simp [accLengths]
  | cons l ls₁ ih =>
    simp only [List.cons_append, accLengths, List.flatten_cons, List.length_append, ih,
      Nat.add_assoc]

lemma larson_lemma_3_7 {e : ℕ → ℕ} (he : StrictMono e) (he0 : 1 ≤ e 0)
    (m l : ℕ) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    ∃ x : Fin m → List ℕ,
      (∀ i, StrictSorted (x i)) ∧
      (∀ i₁ i₂ : Fin m, i₁ < i₂ →
        ∃ zs, FormBody (kaOf l) (kbOf l) (x i₁) (x i₂) zs ∧ ListAllIn zs (Set.range e)) := by
  let k : ℕ := kbOf l
  have hk1 : 1 ≤ k := by dsimp only [k, kbOf]; omega
  -- Phase 1 cursor: for each `i`, reserve `k + 1` slots for `d_i` and `e (pos1 i)` slots for `a(i, 0)`
  let pos1 : ℕ → ℕ := Nat.rec 0 (fun _ p => p + (k + 1) + e p)
  let dVal (i r : ℕ) : ℕ := e (pos1 i + r)
  let blkLen (i j : ℕ) : ℕ := if j = 0 then dVal i 0 else dVal i j - dVal i (j - 1)
  have he_ge1 : ∀ t, 1 ≤ e t := fun t => le_trans he0 (he.monotone (Nat.zero_le t))
  have hblkLen_pos : ∀ i j, 1 ≤ blkLen i j := by
    intro i j
    dsimp only [blkLen]
    split_ifs with hj
    · exact he_ge1 _
    · have hlt : dVal i (j - 1) < dVal i j := he (by omega)
      omega
  have hpos1_step : ∀ i, pos1 i + (k + 1) + blkLen i 0 = pos1 (i + 1) := by
    intro i
    simp [pos1, blkLen, dVal]
  have hpos1_mono : ∀ {i₁ i₂}, i₁ ≤ i₂ → pos1 i₁ ≤ pos1 i₂ := by
    intro i₁ i₂ h
    induction i₂, h using Nat.le_induction with
    | base => exact le_refl _
    | succ i₂ _ ih =>
      have : pos1 i₂ ≤ pos1 (i₂ + 1) := by rw [← hpos1_step]; omega
      exact le_trans ih this
  have hpos1_lt : ∀ {i₁ i₂}, i₁ < i₂ → pos1 i₁ + (k + 1) + blkLen i₁ 0 ≤ pos1 i₂ := by
    intro i₁ i₂ h
    rw [hpos1_step]
    exact hpos1_mono h
  -- Phase 2 & 3 linearized cursor
  let jOf (t : ℕ) : ℕ := t / m + 1
  let iOf (t : ℕ) : ℕ := if t / m + 1 < k then t % m else m - 1 - t % m
  let stepLen (t : ℕ) : ℕ := blkLen (iOf t) (jOf t)
  let cur : ℕ → ℕ := Nat.rec (pos1 m) (fun t p => p + stepLen t)
  let stepIdx (i j : ℕ) : ℕ :=
    if j < k then (j - 1) * m + i else (k - 1) * m + (m - 1 - i)
  have hstepIdx_inv : ∀ i j, i < m → 1 ≤ j → j ≤ k →
      jOf (stepIdx i j) = j ∧ iOf (stepIdx i j) = i := by
    intro i j him hj1 hjk
    dsimp only [stepIdx, jOf, iOf]
    by_cases hlt : j < k
    · rw [if_pos hlt]
      have hdiv : ((j - 1) * m + i) / m = j - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt him, add_zero]
      have hmod : ((j - 1) * m + i) % m = i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt him]
      rw [hdiv, hmod, if_pos (by omega)]
      exact ⟨by omega, rfl⟩
    · rw [if_neg hlt]
      have hjeq : j = k := by omega
      have hltm : m - 1 - i < m := by omega
      have hdiv : ((k - 1) * m + (m - 1 - i)) / m = k - 1 := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hltm, add_zero]
      have hmod : ((k - 1) * m + (m - 1 - i)) % m = m - 1 - i := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hltm]
      rw [hdiv, hmod, if_neg (by omega)]
      exact ⟨by omega, by omega⟩
  have hcur_mono : ∀ {t₁ t₂}, t₁ ≤ t₂ → cur t₁ ≤ cur t₂ := by
    intro t₁ t₂ h
    induction t₂, h using Nat.le_induction with
    | base => exact le_refl _
    | succ t₂ _ ih => exact le_trans ih (Nat.le_add_right _ _)
  have hcur_lt : ∀ {t₁ t₂}, t₁ < t₂ → cur t₁ + stepLen t₁ ≤ cur t₂ := by
    intro t₁ t₂ h
    exact hcur_mono h
  have hcur_ge : ∀ t, pos1 m ≤ cur t := fun t => hcur_mono (Nat.zero_le t)
  let aPos (i j : ℕ) : ℕ := if j = 0 then pos1 i + (k + 1) else cur (stepIdx i j)
  let aBlk (i j : ℕ) : List ℕ := block e (aPos i j) (blkLen i j)
  have haBlk_len : ∀ i j, (aBlk i j).length = blkLen i j := fun i j => block_length e _ _
  have haBlk_ne : ∀ i j, aBlk i j ≠ [] := fun i j => block_ne_nil (by have := hblkLen_pos i j; omega)
  have haBlk_sort : ∀ i j, StrictSorted (aBlk i j) := fun i j => block_strictSorted he _ _
  have haBlk_range : ∀ i j, ListAllIn (aBlk i j) (Set.range e) := fun i j => block_mem_range
  have hstepLen_eq : ∀ i j, i < m → 1 ≤ j → j ≤ k → stepLen (stepIdx i j) = blkLen i j := by
    intro i j him hj1 hjk
    have hinv := hstepIdx_inv i j him hj1 hjk
    simp [stepLen, hinv.1, hinv.2]
  have haPos_end_le : ∀ {i₁ j₁ i₂ j₂},
      i₁ < m → i₂ < m → j₁ ≤ k → j₂ ≤ k →
      (j₁ = 0 ∧ j₂ = 0 ∧ i₁ < i₂) ∨
      (j₁ = 0 ∧ 1 ≤ j₂) ∨
      (1 ≤ j₁ ∧ 1 ≤ j₂ ∧ stepIdx i₁ j₁ < stepIdx i₂ j₂) →
      aPos i₁ j₁ + blkLen i₁ j₁ ≤ aPos i₂ j₂ := by
    intro i₁ j₁ i₂ j₂ hi₁ hi₂ hj₁ hj₂ hcase
    rcases hcase with ⟨rfl, rfl, hlt⟩ | ⟨rfl, hj₂1⟩ | ⟨hj₁1, hj₂1, hst⟩
    · dsimp only [aPos]
      simp only [↓reduceIte]
      have := hpos1_lt hlt
      omega
    · dsimp only [aPos]
      rw [if_pos rfl, if_neg (by omega)]
      have h1 : pos1 i₁ + (k + 1) + blkLen i₁ 0 ≤ pos1 m := hpos1_lt hi₁
      exact le_trans h1 (hcur_ge _)
    · dsimp only [aPos]
      rw [if_neg (by omega), if_neg (by omega), ← hstepLen_eq i₁ j₁ hi₁ hj₁1 hj₁]
      exact hcur_lt hst
  -- Key `accLengths` and `flatten.length` identities for `aBlk`
  have hflat_len : ∀ i r, 1 ≤ r → r ≤ k + 1 →
      ((List.range r).map (aBlk i)).flatten.length = dVal i (r - 1) := by
    intro i r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton, List.length_append, haBlk_len]
      cases r with
      | zero => simp [blkLen]
      | succ r' =>
        rw [ih (by omega) (by omega)]
        simp only [Nat.add_sub_cancel, blkLen, Nat.succ_ne_zero, ↓reduceIte]
        have hlt : dVal i r' < dVal i (r' + 1) := he (by omega)
        omega
  have hacc_eq : ∀ i r, 1 ≤ r → r ≤ k + 1 →
      accLengths 0 ((List.range r).map (aBlk i)) = block e (pos1 i) r := by
    intro i r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr
      rw [List.range_succ, List.map_append, List.map_singleton, accLengths_append]
      cases r with
      | zero =>
        simp [accLengths, haBlk_len, blkLen, block, dVal]
      | succ r' =>
        rw [ih (by omega) (by omega), hflat_len i (r' + 1) (by omega) (by omega)]
        simp only [Nat.add_sub_cancel, zero_add, accLengths, haBlk_len, blkLen,
          Nat.succ_ne_zero, ↓reduceIte]
        have hlt : dVal i r' < dVal i (r' + 1) := he (by omega)
        have hsum : dVal i r' + (dVal i (r' + 1) - dVal i r') = dVal i (r' + 1) := by omega
        rw [hsum]
        simp only [block, List.range_succ, List.map_append, List.map_singleton, dVal]
  have hblocks_sort : ∀ i r, i < m → r ≤ k + 1 →
      StrictSorted ((List.range r).map (aBlk i)).flatten := by
    intro i r hi
    induction r with
    | zero => intro _; simp [StrictSorted]
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
        List.flatten_singleton]
      refine strictSorted_append (ih (by omega)) (haBlk_sort i r) ?_
      intro u hu v hv
      rw [List.mem_flatten] at hu
      rcases hu with ⟨w, hw, huw⟩
      rcases List.mem_map.mp hw with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      have hpos_le : aPos i j + blkLen i j ≤ aPos i r := by
        apply haPos_end_le hi hi (by omega) (by omega)
        by_cases hj0 : j = 0
        · exact Or.inr (Or.inl ⟨hj0, by omega⟩)
        · refine Or.inr (Or.inr ⟨by omega, by omega, ?_⟩)
          dsimp only [stepIdx]
          split_ifs with h1 h2 h2
          · have : (j - 1) * m + m ≤ (r - 1) * m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right m (by omega)
            omega
          · have : (j - 1) * m + m ≤ (k - 1) * m := by
              rw [← Nat.succ_mul]
              exact Nat.mul_le_mul_right m (by omega)
            omega
          · omega
          · omega
      exact block_lt_block he hpos_le u huw v hv
  -- Split on parity of `l` (`l = 2k - 1` vs `l = 2k`)
  by_cases hodd : l % 2 = 1
  · have hka : kaOf l = k := by dsimp only [kaOf, k, kbOf]; omega
    have hkb : kbOf l = k := rfl
    refine ⟨fun i => ((List.range k).map (aBlk i.1)).flatten,
      fun i => hblocks_sort i.1 k i.2 (by omega), fun i₁ i₂ hi => ?_⟩
    have hi_lt : i₁.1 < i₂.1 := hi
    let A := (List.range k).map (aBlk i₁.1)
    let B := (List.range k).map (aBlk i₂.1)
    let as := (List.range (k - 1)).map (fun t => aBlk i₁.1 (t + 1))
    let bs := (List.range (k - 1)).map (fun t => aBlk i₂.1 (t + 1))
    have hA_eq : A = aBlk i₁.1 0 :: as := by
      dsimp only [A, as]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    have hB_eq : B = aBlk i₂.1 0 :: bs := by
      dsimp only [B, bs]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      rfl
    let c := accLengths 0 (aBlk i₁.1 0 :: as)
    let d := accLengths 0 (aBlk i₂.1 0 :: bs)
    let zs := c ++ aBlk i₁.1 0 ++ d ++ aBlk i₂.1 0 ++ interact as bs
    have hc_eq : c = block e (pos1 i₁.1) k := by
      change accLengths 0 (aBlk i₁.1 0 :: as) = _
      rw [← hA_eq]; exact hacc_eq i₁.1 k hk1 (by omega)
    have hd_eq : d = block e (pos1 i₂.1) k := by
      change accLengths 0 (aBlk i₂.1 0 :: bs) = _
      rw [← hB_eq]; exact hacc_eq i₂.1 k hk1 (by omega)
    have h_inter_sort : StrictSorted (interact as bs) := by
      refine strictSorted_interact as bs (by simp [as, bs]) (by simp [as, bs])
        (fun u hu => by rcases List.mem_map.mp hu with ⟨t, _, rfl⟩; exact ⟨haBlk_ne _ _, haBlk_sort _ _⟩)
        (fun v hv => by rcases List.mem_map.mp hv with ⟨t, _, rfl⟩; exact ⟨haBlk_ne _ _, haBlk_sort _ _⟩)
        (fun t h1 h2 => ?_) (fun t h1 h2 => ?_)
      · simp only [as, bs, List.getElem_map, List.getElem_range]
        simp only [as, List.length_map, List.length_range] at h1
        apply block_lt_block he
        refine haPos_end_le i₁.2 i₂.2 (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
        dsimp only [stepIdx]
        rw [if_pos (by omega), if_pos (by omega)]
        omega
      · simp only [as, bs, List.getElem_map, List.getElem_range]
        simp only [as, List.length_map, List.length_range] at h2
        apply block_lt_block he
        refine haPos_end_le i₂.2 i₁.2 (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
        dsimp only [stepIdx]
        rw [if_pos (by omega), if_pos (by omega)]
        simp only [Nat.add_sub_cancel]
        have : t * m + m = (t + 1) * m := (Nat.succ_mul t m).symm
        omega
    have ha2_lt_inter : ListLt (aBlk i₂.1 0) (interact as bs) := by
      intro u hu v hv
      rcases (mem_interact_iff as bs v).mp hv with ⟨w, hw, hvw⟩ | ⟨w, hw, hvw⟩
      · rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
        rw [List.mem_range] at ht
        exact block_lt_block he (haPos_end_le i₂.2 i₁.2 (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by omega⟩))) u hu v hvw
      · rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
        rw [List.mem_range] at ht
        exact block_lt_block he (haPos_end_le i₂.2 i₂.2 (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by omega⟩))) u hu v hvw
    have hd_lt_a2 : ListLt d (aBlk i₂.1 0) := by
      rw [hd_eq]; exact block_lt_block he (by simp [aPos])
    have ha1_lt_d : ListLt (aBlk i₁.1 0) d := by
      rw [hd_eq]; exact block_lt_block he (by simp [aPos]; exact hpos1_lt hi_lt)
    have hc_lt_a1 : ListLt c (aBlk i₁.1 0) := by
      rw [hc_eq]; exact block_lt_block he (by simp [aPos])
    have hzs_sort : StrictSorted zs := by
      have h4 : StrictSorted (aBlk i₂.1 0 ++ interact as bs) :=
        strictSorted_append (haBlk_sort _ _) h_inter_sort ha2_lt_inter
      have h3 : StrictSorted (d ++ (aBlk i₂.1 0 ++ interact as bs)) :=
        strictSorted_append (hd_eq ▸ block_strictSorted he _ _) h4
          (listLt_append_right.mpr ⟨hd_lt_a2, listLt_trans (haBlk_ne _ _) hd_lt_a2 ha2_lt_inter⟩)
      have h2 : StrictSorted (aBlk i₁.1 0 ++ (d ++ (aBlk i₂.1 0 ++ interact as bs))) :=
        strictSorted_append (haBlk_sort _ _) h3
          (listLt_append_right.mpr ⟨ha1_lt_d,
            listLt_trans (hd_eq ▸ block_ne_nil (by omega)) ha1_lt_d
              (listLt_append_right.mpr ⟨hd_lt_a2, listLt_trans (haBlk_ne _ _) hd_lt_a2 ha2_lt_inter⟩)⟩)
      have h1 : StrictSorted (c ++ (aBlk i₁.1 0 ++ (d ++ (aBlk i₂.1 0 ++ interact as bs)))) :=
        strictSorted_append (hc_eq ▸ block_strictSorted he _ _) h2
          (listLt_append_right.mpr ⟨hc_lt_a1,
            listLt_trans (haBlk_ne _ _) hc_lt_a1
              (listLt_append_right.mpr ⟨ha1_lt_d,
                listLt_trans (hd_eq ▸ block_ne_nil (by omega)) ha1_lt_d
                  (listLt_append_right.mpr ⟨hd_lt_a2, listLt_trans (haBlk_ne _ _) hd_lt_a2 ha2_lt_inter⟩)⟩)⟩)
      simpa [zs, List.append_assoc] using h1
    refine ⟨zs, ?_, ?_⟩
    · refine ⟨aBlk i₁.1 0, as, aBlk i₂.1 0, bs, ?_, by rw [← hA_eq], by rw [← hB_eq],
        ?_, ?_, by rw [← hA_eq]; simp [A, hka], by rw [← hB_eq]; simp [B, hkb], rfl, hzs_sort⟩
      · rw [hflat_len i₁.1 k hk1 (by omega), hflat_len i₂.1 k hk1 (by omega)]
        exact he (by have := hpos1_lt hi_lt; omega)
      · intro u hu; rw [← hA_eq] at hu; rcases List.mem_map.mp hu with ⟨j, _, rfl⟩; exact haBlk_ne _ _
      · intro v hv; rw [← hB_eq] at hv; rcases List.mem_map.mp hv with ⟨j, _, rfl⟩; exact haBlk_ne _ _
    · simp only [zs, listAllIn_append]
      exact ⟨⟨⟨⟨hc_eq ▸ block_mem_range, haBlk_range _ _⟩, hd_eq ▸ block_mem_range⟩, haBlk_range _ _⟩,
        listAllIn_interact (fun u hu => by rcases List.mem_map.mp hu with ⟨t, _, rfl⟩; exact haBlk_range _ _)
          (fun v hv => by rcases List.mem_map.mp hv with ⟨t, _, rfl⟩; exact haBlk_range _ _)⟩
  · -- Even case `l = 2 * k`: `kaOf l = k + 1`, `kbOf l = k`
    have hka : kaOf l = k + 1 := by dsimp only [kaOf, k, kbOf]; omega
    have hkb : kbOf l = k := rfl
    refine ⟨fun i => ((List.range (k + 1)).map (aBlk i.1)).flatten,
      fun i => hblocks_sort i.1 (k + 1) i.2 (le_refl _), fun i₁ i₂ hi => ?_⟩
    have hi_lt : i₁.1 < i₂.1 := hi
    let A := (List.range (k + 1)).map (aBlk i₁.1)
    let as := (List.range k).map (fun t => aBlk i₁.1 (t + 1))
    have hA_eq : A = aBlk i₁.1 0 :: as := by
      simp [A, as, List.range_succ_eq_map]
    -- `x i₂` is split into `k` blocks: merge the last two blocks `aBlk i₂ (k - 1)` and `aBlk i₂ k`
    let B := (List.range (k - 1)).map (aBlk i₂.1) ++ [aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k]
    have hB_len : B.length = k := by simp [B]; omega
    have hB_flat : B.flatten = ((List.range (k + 1)).map (aBlk i₂.1)).flatten := by
      have hr : List.range (k + 1) = List.range (k - 1) ++ [k - 1, k] := by
        conv_lhs => rw [show k + 1 = (k - 1) + 1 + 1 by omega]
        rw [List.range_succ, List.range_succ, List.append_assoc]
        simp [show k - 1 + 1 = k by omega]
      rw [hr, List.map_append, List.flatten_append]
      simp
    have hB_acc : accLengths 0 B = block e (pos1 i₂.1) (k - 1) ++ [dVal i₂.1 k] := by
      dsimp only [B]
      rw [accLengths_append]
      by_cases hk_eq1 : k = 1
      · rw [hk_eq1]
        simp only [Nat.sub_self, List.range_zero, List.map_nil, accLengths, List.flatten_nil,
          List.length_nil, add_zero, zero_add, List.nil_append, List.length_append, haBlk_len,
          blkLen, ↓reduceIte, Nat.one_ne_zero, block]
        have hlt : dVal i₂.1 0 < dVal i₂.1 1 := he (by omega)
        have : dVal i₂.1 0 + (dVal i₂.1 1 - dVal i₂.1 0) = dVal i₂.1 1 := by omega
        rw [this]
      · rw [hacc_eq i₂.1 (k - 1) (by omega) (by omega),
          hflat_len i₂.1 (k - 1) (by omega) (by omega)]
        simp only [zero_add, accLengths, List.length_append, haBlk_len, blkLen,
          show k - 1 ≠ 0 by omega, show k ≠ 0 by omega, ↓reduceIte]
        have h1 : dVal i₂.1 (k - 2) < dVal i₂.1 (k - 1) := he (by omega)
        have h2 : dVal i₂.1 (k - 1) < dVal i₂.1 k := he (by omega)
        have hsum : dVal i₂.1 (k - 1 - 1) + (dVal i₂.1 (k - 1) - dVal i₂.1 (k - 1 - 1) +
            (dVal i₂.1 k - dVal i₂.1 (k - 1))) = dVal i₂.1 k := by
          have : k - 1 - 1 = k - 2 := by omega
          rw [this]; omega
        rw [hsum]
    have hB_sort_last : StrictSorted (aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k) := by
      refine strictSorted_append (haBlk_sort _ _) (haBlk_sort _ _) (block_lt_block he ?_)
      apply haPos_end_le i₂.2 i₂.2 (by omega) (le_refl k)
      by_cases hk_eq1 : k = 1
      · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
      · refine Or.inr (Or.inr ⟨by omega, hk1, ?_⟩)
        dsimp only [stepIdx]
        rw [if_pos (by omega), if_neg (lt_irrefl k)]
        have hmul : (k - 1 - 1) * m + m = (k - 1) * m := by
          rw [← Nat.succ_mul]
          congr 1; omega
        omega
    have hd_sort : StrictSorted (accLengths 0 B) := by
      rw [hB_acc]
      refine strictSorted_append (block_strictSorted he _ _) (List.pairwise_singleton _ _) ?_
      intro u hu v hv
      rcases block_mem_iff.mp hu with ⟨t, ht, rfl⟩
      simp only [List.mem_singleton] at hv; subst hv
      exact he (by omega)
    have hd_range : ListAllIn (accLengths 0 B) (Set.range e) := by
      rw [hB_acc, listAllIn_append]
      exact ⟨block_mem_range, fun v hv => by
        simp only [List.mem_singleton] at hv; subst hv; exact ⟨pos1 i₂.1 + k, rfl⟩⟩
    have hB_ne : B ≠ [] := by intro h; rw [h] at hB_len; simp at hB_len; omega
    let b0 := B.head hB_ne
    let bs := B.tail
    have hB_cons : B = b0 :: bs := (List.cons_head_tail hB_ne).symm
    let c := accLengths 0 (aBlk i₁.1 0 :: as)
    let d := accLengths 0 (b0 :: bs)
    let zs := c ++ aBlk i₁.1 0 ++ d ++ b0 ++ interact as bs
    have hc_eq : c = block e (pos1 i₁.1) (k + 1) := by
      change accLengths 0 (aBlk i₁.1 0 :: as) = _
      rw [← hA_eq]; exact hacc_eq i₁.1 (k + 1) (by omega) (le_refl _)
    have hd_eq : d = accLengths 0 B := by
      change accLengths 0 (b0 :: bs) = _
      rw [← hB_cons]
    have hb0_eq : b0 = if k = 1 then aBlk i₂.1 0 ++ aBlk i₂.1 1 else aBlk i₂.1 0 := by
      dsimp only [b0, B]
      by_cases hk_eq1 : k = 1
      · rw [if_pos hk_eq1]
        simp [hk_eq1]
      · rw [if_neg hk_eq1]
        have hr : List.range (k - 1) = 0 :: (List.range (k - 2)).map (· + 1) := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
          rw [List.range_succ_eq_map]
        simp [hr]
    have hbs_eq : bs = if k = 1 then [] else
        (List.range (k - 2)).map (fun t => aBlk i₂.1 (t + 1)) ++ [aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k] := by
      dsimp only [bs, B]
      by_cases hk_eq1 : k = 1
      · rw [if_pos hk_eq1]
        simp [hk_eq1]
      · rw [if_neg hk_eq1]
        have hr : List.range (k - 1) = 0 :: (List.range (k - 2)).map (· + 1) := by
          conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
          rw [List.range_succ_eq_map]
        simp [hr]
    have h_a2_lt_a1k : ListLt (aBlk i₂.1 k) (aBlk i₁.1 k) := by
      apply block_lt_block he
      refine haPos_end_le i₂.2 i₁.2 (le_refl k) (le_refl k) (Or.inr (Or.inr ⟨hk1, hk1, ?_⟩))
      dsimp only [stepIdx]
      rw [if_neg (lt_irrefl k), if_neg (lt_irrefl k)]
      omega
    have hbs_get : ∀ (t : ℕ) (ht : t < bs.length),
        bs[t] = if t < k - 2 then aBlk i₂.1 (t + 1) else aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k := by
      intro t ht
      have hbs_len : bs.length = k - 1 := by
        have := congrArg List.length hB_cons; simp only [List.length_cons] at this; omega
      have hk2 : k ≠ 1 := by omega
      have hbs_eq2 : bs = (List.range (k - 2)).map (fun t => aBlk i₂.1 (t + 1)) ++
          [aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k] := by rw [hbs_eq, if_neg hk2]
      have hget : bs[t]'ht = ((List.range (k - 2)).map (fun t => aBlk i₂.1 (t + 1)) ++
          [aBlk i₂.1 (k - 1) ++ aBlk i₂.1 k])[t]'(hbs_eq2 ▸ ht) := by
        congr 1
      rw [hget]
      split_ifs with ht2
      · rw [List.getElem_append_left (by simp; omega)]; simp
      · rw [List.getElem_append_right (by simp; omega)]
        simp
    have h_inter_sort : StrictSorted (interact as bs) := by
      have hbs_len : bs.length = k - 1 := by
        have := congrArg List.length hB_cons; simp only [List.length_cons] at this; omega
      refine strictSorted_interact as bs (by simp [as, hbs_len]) (by simp [as, hbs_len]; omega)
        (fun u hu => by rcases List.mem_map.mp hu with ⟨t, _, rfl⟩; exact ⟨haBlk_ne _ _, haBlk_sort _ _⟩)
        (fun v hv => ?_) (fun t h1 h2 => ?_) (fun t h1 h2 => ?_)
      · rw [hbs_eq] at hv
        split_ifs at hv with hk_eq1
        · simp at hv
        · rcases List.mem_append.mp hv with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩; exact ⟨haBlk_ne _ _, haBlk_sort _ _⟩
          · simp only [List.mem_singleton] at h2; subst h2
            exact ⟨List.append_ne_nil_of_left_ne_nil (haBlk_ne _ _) _, hB_sort_last⟩
      · have ht : t < k - 1 := by omega
        have has_t : as[t] = aBlk i₁.1 (t + 1) := by simp [as]
        rw [has_t, hbs_get t h2]
        split_ifs with ht2
        · apply block_lt_block he
          refine haPos_end_le i₁.2 i₂.2 (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
          dsimp only [stepIdx]; rw [if_pos (by omega), if_pos (by omega)]; omega
        · have ht_eq : t + 1 = k - 1 := by omega
          rw [ht_eq, listLt_append_right]
          refine ⟨block_lt_block he (haPos_end_le i₁.2 i₂.2 (by omega) (by omega)
            (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))),
            block_lt_block he (haPos_end_le i₁.2 i₂.2 (by omega) (le_refl k)
            (Or.inr (Or.inr ⟨by omega, hk1, ?_⟩)))⟩
          · dsimp only [stepIdx]; rw [if_pos (by omega), if_pos (by omega)]; omega
          · dsimp only [stepIdx]; rw [if_pos (by omega), if_neg (lt_irrefl k)]
            have hmul : (k - 1 - 1) * m + m = (k - 1) * m := by
              rw [← Nat.succ_mul]; congr 1; omega
            omega
      · have ht : t < k - 1 := by omega
        have has_t1 : as[t + 1] = aBlk i₁.1 (t + 2) := by simp [as]
        rw [has_t1, hbs_get t h1]
        split_ifs with ht2
        · apply block_lt_block he
          refine haPos_end_le i₂.2 i₁.2 (by omega) (by omega) (Or.inr (Or.inr ⟨by omega, by omega, ?_⟩))
          dsimp only [stepIdx]; rw [if_pos (by omega), if_pos (by omega)]
          simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega]
          have : t * m + m = (t + 1) * m := (Nat.succ_mul t m).symm
          omega
        · have ht_eq : t + 2 = k := by omega
          rw [ht_eq, listLt_append_left]
          refine ⟨block_lt_block he (haPos_end_le i₂.2 i₁.2 (by omega) (le_refl k)
            (Or.inr (Or.inr ⟨by omega, hk1, ?_⟩))), h_a2_lt_a1k⟩
          dsimp only [stepIdx]; rw [if_pos (by omega), if_neg (lt_irrefl k)]
          have hmul : (k - 1 - 1) * m + m = (k - 1) * m := by
            rw [← Nat.succ_mul]; congr 1; omega
          omega
    have hb0_ne : b0 ≠ [] := by
      rw [hb0_eq]; split_ifs
      · exact List.append_ne_nil_of_left_ne_nil (haBlk_ne _ _) _
      · exact haBlk_ne _ _
    have hb0_sort : StrictSorted b0 := by
      rw [hb0_eq]; split_ifs with hk1'
      · simpa [hk1'] using hB_sort_last
      · exact haBlk_sort _ _
    have hb0_lt_inter : ListLt b0 (interact as bs) := by
      rw [hb0_eq]
      split_ifs with hk1'
      · have has_eq : as = [aBlk i₁.1 1] := by simp [as, hk1']
        have hbs_eq' : bs = [] := by rw [hbs_eq, if_pos hk1']
        rw [has_eq, hbs_eq']
        simp only [interact, List.flatten_cons, List.flatten_nil, List.append_nil, listLt_append_left]
        refine ⟨block_lt_block he (haPos_end_le i₂.2 i₁.2 (by omega) (by omega)
          (Or.inr (Or.inl ⟨rfl, by omega⟩))), ?_⟩
        simpa [hk1'] using h_a2_lt_a1k
      · intro u hu v hv
        rcases (mem_interact_iff as bs v).mp hv with ⟨w, hw, hvw⟩ | ⟨w, hw, hvw⟩
        · rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          exact block_lt_block he (haPos_end_le i₂.2 i₁.2 (by omega) (by omega)
            (Or.inr (Or.inl ⟨rfl, by omega⟩))) u hu v hvw
        · rw [hbs_eq, if_neg hk1'] at hw
          rcases List.mem_append.mp hw with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, ht, rfl⟩
            rw [List.mem_range] at ht
            exact block_lt_block he (haPos_end_le i₂.2 i₂.2 (by omega) (by omega)
              (Or.inr (Or.inl ⟨rfl, by omega⟩))) u hu v hvw
          · simp only [List.mem_singleton] at h2; subst h2
            rcases List.mem_append.mp hvw with hvw1 | hvw2
            · exact block_lt_block he (haPos_end_le i₂.2 i₂.2 (by omega) (by omega)
                (Or.inr (Or.inl ⟨rfl, by omega⟩))) u hu v hvw1
            · exact block_lt_block he (haPos_end_le i₂.2 i₂.2 (by omega) (le_refl k)
                (Or.inr (Or.inl ⟨rfl, hk1⟩))) u hu v hvw2
    have hd_lt_b0 : ListLt d b0 := by
      rw [hd_eq, hB_acc, hb0_eq]
      have h_d_lt_a20 : ListLt (block e (pos1 i₂.1) (k - 1) ++ [dVal i₂.1 k]) (aBlk i₂.1 0) := by
        rw [listLt_append_left]
        refine ⟨block_lt_block he (by simp [aPos]; omega), fun u hu v hv => ?_⟩
        simp only [List.mem_singleton] at hu; subst hu
        rcases block_mem_iff.mp hv with ⟨t, _, rfl⟩
        exact he (by simp [aPos]; omega)
      split_ifs with hk1'
      · rw [listLt_append_right]
        exact ⟨h_d_lt_a20, listLt_trans (haBlk_ne _ _) h_d_lt_a20
          (block_lt_block he (haPos_end_le i₂.2 i₂.2 (by omega) (by omega) (Or.inr (Or.inl ⟨rfl, by omega⟩))))⟩
      · exact h_d_lt_a20
    have ha1_lt_d : ListLt (aBlk i₁.1 0) d := by
      rw [hd_eq, hB_acc, listLt_append_right]
      refine ⟨block_lt_block he (by simp [aPos]; exact hpos1_lt hi_lt), fun u hu v hv => ?_⟩
      simp only [List.mem_singleton] at hv; subst hv
      rcases block_mem_iff.mp hu with ⟨t, ht, rfl⟩
      have := hpos1_lt hi_lt
      exact he (by simp [aPos] at ht ⊢; omega)
    have hc_lt_a1 : ListLt c (aBlk i₁.1 0) := by
      rw [hc_eq]; exact block_lt_block he (by simp [aPos])
    have hd_ne : d ≠ [] := by
      rw [hd_eq, hB_acc]
      exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    have hzs_sort : StrictSorted zs := by
      have h4 : StrictSorted (b0 ++ interact as bs) :=
        strictSorted_append hb0_sort h_inter_sort hb0_lt_inter
      have h3 : StrictSorted (d ++ (b0 ++ interact as bs)) :=
        strictSorted_append (hd_eq ▸ hd_sort) h4
          (listLt_append_right.mpr ⟨hd_lt_b0, listLt_trans hb0_ne hd_lt_b0 hb0_lt_inter⟩)
      have h2 : StrictSorted (aBlk i₁.1 0 ++ (d ++ (b0 ++ interact as bs))) :=
        strictSorted_append (haBlk_sort _ _) h3
          (listLt_append_right.mpr ⟨ha1_lt_d,
            listLt_trans hd_ne ha1_lt_d
              (listLt_append_right.mpr ⟨hd_lt_b0, listLt_trans hb0_ne hd_lt_b0 hb0_lt_inter⟩)⟩)
      have h1 : StrictSorted (c ++ (aBlk i₁.1 0 ++ (d ++ (b0 ++ interact as bs)))) :=
        strictSorted_append (hc_eq ▸ block_strictSorted he _ _) h2
          (listLt_append_right.mpr ⟨hc_lt_a1,
            listLt_trans (haBlk_ne _ _) hc_lt_a1
              (listLt_append_right.mpr ⟨ha1_lt_d,
                listLt_trans hd_ne ha1_lt_d
                  (listLt_append_right.mpr ⟨hd_lt_b0, listLt_trans hb0_ne hd_lt_b0 hb0_lt_inter⟩)⟩)⟩)
      simpa [zs, List.append_assoc] using h1
    refine ⟨zs, ?_, ?_⟩
    · refine ⟨aBlk i₁.1 0, as, b0, bs, ?_, by rw [← hA_eq], by rw [← hB_cons, hB_flat],
        ?_, ?_, by rw [← hA_eq]; simp [A, hka], by rw [← hB_cons, hB_len], rfl, hzs_sort⟩
      · rw [hflat_len i₁.1 (k + 1) (by omega) (le_refl _),
          hflat_len i₂.1 (k + 1) (by omega) (le_refl _)]
        exact he (by have := hpos1_lt hi_lt; omega)
      · intro u hu; rw [← hA_eq] at hu; rcases List.mem_map.mp hu with ⟨j, _, rfl⟩; exact haBlk_ne _ _
      · intro v hv
        rw [← hB_cons] at hv
        rcases List.mem_append.mp hv with h1 | h2
        · rcases List.mem_map.mp h1 with ⟨j, _, rfl⟩; exact haBlk_ne _ _
        · simp only [List.mem_singleton] at h2; subst h2
          exact List.append_ne_nil_of_left_ne_nil (haBlk_ne _ _) _
    · simp only [zs, listAllIn_append]
      refine ⟨⟨⟨⟨hc_eq ▸ block_mem_range, haBlk_range _ _⟩, hd_eq ▸ hd_range⟩, ?_⟩,
        listAllIn_interact (fun u hu => by rcases List.mem_map.mp hu with ⟨t, _, rfl⟩; exact haBlk_range _ _)
          (fun v hv => ?_)⟩
      · rw [hb0_eq]; split_ifs
        · exact listAllIn_append.mpr ⟨haBlk_range _ _, haBlk_range _ _⟩
        · exact haBlk_range _ _
      · rw [hbs_eq] at hv; split_ifs at hv with hk1'
        · simp at hv
        · rcases List.mem_append.mp hv with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨t, _, rfl⟩; exact haBlk_range _ _
          · simp only [List.mem_singleton] at h2; subst h2
            exact listAllIn_append.mpr ⟨haBlk_range _ _, haBlk_range _ _⟩

end Erdos590Finite
