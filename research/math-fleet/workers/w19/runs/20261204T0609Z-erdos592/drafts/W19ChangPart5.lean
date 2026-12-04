/-
SPDX-License-Identifier: Apache-2.0
Adapted from the accepted finite-cardinal Erdős 590 proof in lefttosolve2/open-math-agents,
commit cee0a6c644be72d5a27c43f1c6a17e1dde067a92, Git blob f0e4f908e2321e6538488fcb6c9379f26f25f0ee.
Original proof: open-math-agents contributors; mathematical argument of Milner and Larson.
The proof bodies are unchanged. Imports and the exported theorem are adapted to the w19 helper collection.
-/
import W19ChangPart4

namespace Erdos590Finite
open Cardinal Ordinal Filter Set
open scoped Classical

/- ### Section 5: `mergeBlocks` and Larson's Lemma 3.8 -/

lemma interact_cons_shift :
    ∀ (as bs : List (List ℕ)) (a b : List ℕ),
      interact (a :: as) (b :: bs) = a ++ interact (b :: bs) as
  | [], bs, a, b => by simp [interact]
  | a' :: as, [], a, b => by simp [interact]
  | a' :: as, b' :: bs, a, b => by
    simp only [interact, List.append_assoc]
    congr 1
    congr 1
    simpa [interact, List.append_assoc] using interact_cons_shift as bs a' b'

lemma strictSorted_accLengths (acc : ℕ) (ls : List (List ℕ))
    (hne : ∀ u ∈ ls, u ≠ []) : StrictSorted (accLengths acc ls) := by
  induction ls generalizing acc with
  | nil => exact List.Pairwise.nil
  | cons u ls ih =>
    have hu_pos : 0 < u.length := List.length_pos_of_ne_nil (hne u (by simp))
    have hgt : ∀ x ∈ accLengths (acc + u.length) ls, acc + u.length < x := by
      have : ∀ (a : ℕ) (L : List (List ℕ)), (∀ v ∈ L, v ≠ []) → ∀ x ∈ accLengths a L, a < x := by
        intro a L
        induction L generalizing a with
        | nil => intro _ _ h; simp [accLengths] at h
        | cons v L ihL =>
          intro hL x hx
          have hv_pos : 0 < v.length := List.length_pos_of_ne_nil (hL v (by simp))
          simp only [accLengths, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · omega
          · exact lt_trans (by omega) (ihL (a + v.length) (fun w hw => hL w (by simp [hw])) x hx')
      exact this (acc + u.length) ls (fun v hv => hne v (by simp [hv]))
    exact List.pairwise_cons.mpr ⟨hgt, ih (acc + u.length) (fun v hv => hne v (by simp [hv]))⟩

lemma accLengths_mem_total (acc : ℕ) :
    ∀ (G : List (List ℕ)), G ≠ [] → acc + G.flatten.length ∈ accLengths acc G
  | [], h => absurd rfl h
  | [a], _ => by simp [accLengths]
  | a :: b :: t, _ => by
    have hih := accLengths_mem_total (acc + a.length) (b :: t) (List.cons_ne_nil b t)
    simp only [accLengths, List.flatten_cons, List.length_append, List.mem_cons] at hih ⊢
    right
    simpa only [Nat.add_assoc] using hih

lemma flatten_map_flatten {α : Type*} :
    ∀ (L : List (List (List α))), (L.map List.flatten).flatten = L.flatten.flatten
  | [] => rfl
  | G :: Gs => by simp [flatten_map_flatten Gs]

lemma mem_takeWhile_true {α : Type*} {p : α → Bool} :
    ∀ {L : List α} {x : α}, x ∈ L.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: t, x, h => by
    by_cases ha : p a = true
    · simp only [List.takeWhile_cons, ha, ↓reduceIte, List.mem_cons] at h
      rcases h with rfl | h'
      · exact ha
      · exact mem_takeWhile_true h'
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      simp [haf] at h

lemma head_dropWhile_false {α : Type*} {p : α → Bool} :
    ∀ {L : List α} (hne : L.dropWhile p ≠ []), p ((L.dropWhile p).head hne) = false
  | [], hne => absurd rfl hne
  | a :: t, hne => by
    by_cases ha : p a = true
    · simp only [List.dropWhile_cons, ha, ↓reduceIte] at hne ⊢
      exact head_dropWhile_false hne
    · have haf : p a = false := Bool.eq_false_iff.mpr ha
      simp [haf]

lemma accLengths_map_flatten_subset (acc : ℕ) :
    ∀ (Ps : List (List (List ℕ))), (∀ G ∈ Ps, G ≠ []) →
      ∀ x ∈ accLengths acc (Ps.map List.flatten), x ∈ accLengths acc Ps.flatten
  | [], _, _, hx => by simp [accLengths] at hx
  | G :: Ps, hPs, x, hx => by
    simp only [List.map_cons, accLengths, List.mem_cons, List.flatten_cons, accLengths_append,
      List.mem_append] at hx ⊢
    rcases hx with rfl | hx'
    · exact Or.inl (accLengths_mem_total acc G (hPs G (by simp)))
    · exact Or.inr (accLengths_map_flatten_subset (acc + G.flatten.length) Ps
        (fun H hH => hPs H (by simp [hH])) x hx')

lemma mergeBlocks :
    ∀ (n : ℕ) (P Q : List (List ℕ)),
      P.length + Q.length ≤ n →
      P ≠ [] → Q ≠ [] →
      (∀ u ∈ P, u ≠ [] ∧ StrictSorted u) →
      (∀ v ∈ Q, v ≠ [] ∧ StrictSorted v) →
      StrictSorted P.flatten → StrictSorted Q.flatten →
      (∀ u ∈ P, ∀ v ∈ Q, ListLt u v ∨ ListLt v u) →
      (∀ (hP : P ≠ []) (hQ : Q ≠ []), ListLt (P.head hP) (Q.head hQ)) →
      ∃ (Ps Qs : List (List (List ℕ))),
        Ps.flatten = P ∧ Qs.flatten = Q ∧
        (∀ G ∈ Ps, G ≠ []) ∧ (∀ G ∈ Qs, G ≠ []) ∧
        1 ≤ Qs.length ∧ Qs.length ≤ Ps.length ∧ Ps.length ≤ Qs.length + 1 ∧
        StrictSorted (interact (Ps.map List.flatten) (Qs.map List.flatten)) ∧
        ∀ (hPs : Ps ≠ []) (hQ : Q ≠ []), ∀ u ∈ Ps.head hPs, ListLt u (Q.head hQ) := by
  intro n
  induction n with
  | zero => intro P Q hlen hP; cases P with | nil => exact absurd rfl hP | cons _ _ => simp at hlen
  | succ n ih =>
    intro P Q hlen hP hQ hPprop hQprop hPsort hQsort hcomp hhead
    let q0 := Q.head hQ
    let pred : List ℕ → Bool := fun u => decide (ListLt u q0)
    let Ppre := P.takeWhile pred
    let Psuf := P.dropWhile pred
    have hP_eq : Ppre ++ Psuf = P := List.takeWhile_append_dropWhile
    have hPpre_ne : Ppre ≠ [] := by
      cases P with
      | nil => exact absurd rfl hP
      | cons p0 P' =>
        have hp0 : pred p0 = true := by
          simp only [pred, decide_eq_true_eq]
          exact hhead (List.cons_ne_nil _ _) hQ
        simp [Ppre, hp0]
    have hPpre_lt_q0 : ∀ u ∈ Ppre, ListLt u q0 := by
      intro u hu
      have := mem_takeWhile_true hu
      simpa [pred] using this
    have hPpre_lt_Q : ListLt Ppre.flatten Q.flatten := by
      intro a ha b hb
      rcases List.mem_flatten.mp ha with ⟨u, hu, hau⟩
      have hQ_cons : Q = q0 :: Q.tail := (List.cons_head_tail hQ).symm
      rw [hQ_cons, List.flatten_cons, List.mem_append] at hb
      rcases hb with hbq0 | hbtail
      · exact hPpre_lt_q0 u hu a hau b hbq0
      · have hq0_lt_tail : ListLt q0 Q.tail.flatten := by
          have := hQsort
          rw [hQ_cons, List.flatten_cons] at this
          exact (List.pairwise_append.mp this).2.2
        have hq0_ne : q0 ≠ [] := (hQprop q0 (List.head_mem hQ)).1
        exact listLt_trans hq0_ne (hPpre_lt_q0 u hu) hq0_lt_tail a hau b hbtail
    have hPpre_sort : StrictSorted Ppre.flatten := by
      have := hPsort
      rw [← hP_eq, List.flatten_append] at this
      exact (List.pairwise_append.mp this).1
    by_cases hPsuf_nil : Psuf = []
    · have hPpre_eq : Ppre = P := by rw [← hP_eq, hPsuf_nil, List.append_nil]
      refine ⟨[Ppre], [Q], by simp [hPpre_eq], by simp,
        fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hPpre_ne,
        fun G hG => by simp only [List.mem_singleton] at hG; subst hG; exact hQ,
        by simp, by simp, by simp, ?_, ?_⟩
      · simp only [List.map_cons, List.map_nil, interact, List.flatten_nil, List.append_nil]
        exact strictSorted_append hPpre_sort hQsort hPpre_lt_Q
      · intro _ _ u hu
        simp only [List.head_cons] at hu
        exact hPpre_lt_q0 u hu
    · have hPsuf_len : Q.length + Psuf.length ≤ n := by
        have h1 : Ppre.length + Psuf.length = P.length := by
          rw [← List.length_append, hP_eq]
        have h2 : 0 < Ppre.length := List.length_pos_of_ne_nil hPpre_ne
        omega
      have hPsuf_sub : ∀ u ∈ Psuf, u ∈ P := fun u hu => hP_eq ▸ List.mem_append_right _ hu
      have hPsuf_sort : StrictSorted Psuf.flatten := by
        have := hPsort
        rw [← hP_eq, List.flatten_append] at this
        exact (List.pairwise_append.mp this).2.1
      have hPpre_lt_Psuf : ListLt Ppre.flatten Psuf.flatten := by
        have := hPsort
        rw [← hP_eq, List.flatten_append] at this
        exact (List.pairwise_append.mp this).2.2
      have hq0_lt_p1 : ListLt q0 (Psuf.head hPsuf_nil) := by
        have hnot : pred (Psuf.head hPsuf_nil) = false := head_dropWhile_false hPsuf_nil
        have hnotlt : ¬ ListLt (Psuf.head hPsuf_nil) q0 := by
          simpa [pred] using hnot
        have hp1_mem : Psuf.head hPsuf_nil ∈ P := hPsuf_sub _ (List.head_mem hPsuf_nil)
        have hq0_mem : q0 ∈ Q := List.head_mem hQ
        exact (hcomp _ hp1_mem _ hq0_mem).resolve_left hnotlt
      obtain ⟨Qs, Ps', hQs_flat, hPs'_flat, hQs_ne, hPs'_ne, hPs'_len1, hPs'_le_Qs, hQs_le_Ps',
          hinter_sort, _⟩ :=
        ih Q Psuf hPsuf_len hQ hPsuf_nil hQprop (fun u hu => hPprop u (hPsuf_sub u hu))
          hQsort hPsuf_sort (fun v hv u hu => (hcomp u (hPsuf_sub u hu) v hv).symm)
          (fun _ _ => hq0_lt_p1)
      have hQs_nonempty : Qs ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨Ppre :: Ps', Qs, by simp [hPs'_flat, hP_eq], hQs_flat,
        fun G hG => by rcases List.mem_cons.mp hG with rfl | hG'; exact hPpre_ne; exact hPs'_ne G hG',
        hQs_ne, by omega, by simp; omega, by simp; omega, ?_, ?_⟩
      · cases hQs_eq : Qs with
        | nil => exact absurd hQs_eq hQs_nonempty
        | cons Q0 Qs' =>
          simp only [List.map_cons]
          rw [interact_cons_shift]
          refine strictSorted_append hPpre_sort (by simpa [hQs_eq] using hinter_sort) ?_
          intro a ha b hb
          rcases (mem_interact_iff (Q0.flatten :: Qs'.map List.flatten) (Ps'.map List.flatten) b).mp hb with
              ⟨v, hv, hbv⟩ | ⟨u, hu, hbu⟩
          · have hbQ : b ∈ Q.flatten := by
              rw [← hQs_flat, hQs_eq]
              simp only [List.mem_cons, List.mem_map] at hv
              rcases hv with rfl | ⟨G, hG, rfl⟩
              · rw [List.flatten_cons, List.flatten_append]; exact List.mem_append_left _ hbv
              · rw [List.flatten_cons, List.flatten_append]
                refine List.mem_append_right _ (List.mem_flatten.mpr ?_)
                rcases List.mem_flatten.mp hbv with ⟨w, hw, hbw⟩
                exact ⟨w, List.mem_flatten.mpr ⟨G, hG, hw⟩, hbw⟩
            exact hPpre_lt_Q a ha b hbQ
          · have hbPsuf : b ∈ Psuf.flatten := by
              rw [← hPs'_flat]
              rcases List.mem_map.mp hu with ⟨G, hG, rfl⟩
              rcases List.mem_flatten.mp hbu with ⟨w, hw, hbw⟩
              exact List.mem_flatten.mpr ⟨w, List.mem_flatten.mpr ⟨G, hG, hw⟩, hbw⟩
            exact hPpre_lt_Psuf a ha b hbPsuf
      · intro _ _ u hu
        simp only [List.head_cons] at hu
        exact hPpre_lt_q0 u hu

def pairsBefore (s : ℕ) : List (ℕ × ℕ) :=
  (List.range s).flatMap fun j =>
    if j = 0 then [] else (List.range j).map fun i => (j, i + 1)

lemma mem_pairsBefore_iff (s j i : ℕ) :
    (j, i) ∈ pairsBefore s ↔ 1 ≤ i ∧ i ≤ j ∧ j < s := by
  simp only [pairsBefore, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j', hj', hmem⟩
    split_ifs at hmem with hj0
    · simp at hmem
    · rcases List.mem_map.mp hmem with ⟨i', hi', heq⟩
      rw [List.mem_range] at hi'
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      omega
  · rintro ⟨hi1, hij, hjs⟩
    refine ⟨j, hjs, ?_⟩
    rw [if_neg (by omega)]
    exact List.mem_map.mpr ⟨i - 1, List.mem_range.mpr (by omega), by ext; simp; omega⟩

lemma pairsBefore_nodup (s : ℕ) : (pairsBefore s).Nodup := by
  dsimp only [pairsBefore]
  rw [List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · split_ifs
    · exact List.nodup_nil
    · exact List.nodup_range.map (fun _ _ h => by have := (Prod.mk.inj h).2; omega)
  · refine List.pairwise_lt_range.imp fun {j₁ j₂} hlt => ?_
    intro x hx₁ hx₂
    by_cases h1 : j₁ = 0
    · simp [h1] at hx₁
    · simp only [h1, ↓reduceIte, List.mem_map] at hx₁
      rcases hx₁ with ⟨i₁, _, rfl⟩
      by_cases h2 : j₂ = 0
      · simp [h2] at hx₂
      · simp only [h2, ↓reduceIte, List.mem_map] at hx₂
        rcases hx₂ with ⟨i₂, _, heq⟩
        have := (Prod.mk.inj heq).1
        omega

def stageState (e : ℕ → ℕ) : ℕ → ℕ × (ℕ → ℕ)
  | 0 => (4, fun _ => 4)
  | s + 1 =>
    let cur := (stageState e s).1
    let tbl := (stageState e s).2
    let bTot := ((pairsBefore (s + 1)).map
      (fun p => e (tbl p.1 + p.2) - e (tbl p.1 + p.2 - 1))).sum
    (cur + (s + 2) + e cur + bTot, fun j => if j = s + 1 then cur else tbl j)

lemma stageState_tbl_eq (e : ℕ → ℕ) :
    ∀ {j s : ℕ}, 1 ≤ j → j ≤ s → (stageState e s).2 j = (stageState e (j - 1)).1 := by
  intro j s hj hjs
  induction s, hjs using Nat.le_induction with
  | base =>
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp [stageState]
  | succ s hjs ih =>
    simp only [stageState, show j ≠ s + 1 by omega, ↓reduceIte]
    exact ih

lemma list_take_sum_lt {α : Type*} (L : List α) (w : α → ℕ) {i₁ i₂ : ℕ}
    (h12 : i₁ < i₂) (hi₂ : i₂ ≤ L.length) :
    ((L.take i₁).map w).sum + w (L[i₁]'(by omega)) ≤ ((L.take i₂).map w).sum := by
  have htake1 : L.take (i₁ + 1) = L.take i₁ ++ [L[i₁]'(by omega)] := by
    rw [List.take_succ_eq_append_getElem (by omega)]
  have htake2 : L.take (i₁ + 1) <+: L.take i₂ := by
    have hmin : min (i₁ + 1) i₂ = i₁ + 1 := min_eq_left (by omega)
    rw [← hmin, ← List.take_take]
    exact List.take_prefix _ _
  obtain ⟨rest, hrest⟩ := htake2
  have hsum : ((L.take i₂).map w).sum = ((L.take (i₁ + 1)).map w).sum + (rest.map w).sum := by
    rw [← hrest, List.map_append, List.sum_append]
  rw [htake1, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton] at hsum
  omega

def toListAux : ∀ (n : ℕ), ℕ → NatTuple n → List ℕ
  | 0, _, _ => []
  | n + 1, off, p => (off + (ofLex p).1) :: toListAux n (off + (ofLex p).1 + 1) (ofLex p).2

lemma toListAux_length (n off : ℕ) (x : NatTuple n) : (toListAux n off x).length = n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => simp [toListAux, ih]

lemma toListAux_ge (n off : ℕ) (x : NatTuple n) : ∀ u ∈ toListAux n off x, off ≤ u := by
  induction n generalizing off with
  | zero => intro _ h; simp [toListAux] at h
  | succ n ih =>
    intro u hu
    simp only [toListAux, List.mem_cons] at hu
    rcases hu with rfl | hu'
    · omega
    · have := ih (off + (ofLex x).1 + 1) (ofLex x).2 u hu'; omega

lemma toListAux_strictSorted (n off : ℕ) (x : NatTuple n) :
    StrictSorted (toListAux n off x) := by
  induction n generalizing off with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    exact List.pairwise_cons.mpr ⟨fun u hu => by
      have := toListAux_ge n (off + (ofLex x).1 + 1) (ofLex x).2 u hu; omega,
      ih _ _⟩

lemma toListAux_first_diff (n off : ℕ) (a b : NatTuple n) (hab : a < b) :
    ∃ r < n, (∀ t < r, (toListAux n off a).getD t 0 = (toListAux n off b).getD t 0) ∧
      (toListAux n off a).getD r 0 < (toListAux n off b).getD r 0 := by
  induction n generalizing off with
  | zero => exact (lt_irrefl _ hab).elim
  | succ n ih =>
    rw [Prod.Lex.lt_iff] at hab
    rcases hab with hlt | ⟨heq, hlt⟩
    · refine ⟨0, by omega, fun _ h => by omega, ?_⟩
      simp [toListAux]; omega
    · obtain ⟨r, hr, hprev, hlt'⟩ := ih (off + (ofLex a).1 + 1) (ofLex a).2 (ofLex b).2 hlt
      refine ⟨r + 1, by omega, fun t ht => ?_, ?_⟩
      · cases t with
        | zero => simp [toListAux, heq]
        | succ t' =>
          have := hprev t' (by omega)
          simpa [toListAux, heq] using this
      · simpa [toListAux, heq] using hlt'

lemma larson_lemma_3_8 {e : ℕ → ℕ} (he : StrictMono e) (he0 : 1 ≤ e 0) :
    ∃ (X : Set (List ℕ)),
      (∀ x ∈ X, StrictSorted x) ∧
      (∀ j ≥ 1, ∃ f : NatTuple j → List ℕ,
        (∀ a, f a ∈ X) ∧
        (∀ a b, (f a).length = (f b).length) ∧
        (∀ a b, a < b → List.Lex (· < ·) (f a) (f b))) ∧
      (∀ x ∈ X, ∀ y ∈ X, x.length < y.length →
        ∃ l ≥ 1, ∃ zs, FormBody (kaOf l) (kbOf l) x y zs ∧
          ∀ u ∈ zs, e l < u ∧ u ∈ Set.range e) := by
  have he_ge1 : ∀ t, 1 ≤ e t := fun t => le_trans he0 (he.monotone (Nat.zero_le t))
  let dPos (s : ℕ) : ℕ := (stageState e (s - 1)).1
  let dVal (s r : ℕ) : ℕ := e (dPos s + r)
  let aPos (s : ℕ) : ℕ := dPos s + (s + 1)
  let bStart (s : ℕ) : ℕ := aPos s + dVal s 0
  let bLen (p : ℕ × ℕ) : ℕ := dVal p.1 p.2 - dVal p.1 (p.2 - 1)
  let bPos (s j i : ℕ) : ℕ :=
    bStart s + (((pairsBefore s).take ((pairsBefore s).idxOf (j, i))).map bLen).sum
  let dBlk (s : ℕ) : List ℕ := block e (dPos s) (s + 1)
  let aBlk (s : ℕ) : List ℕ := block e (aPos s) (dVal s 0)
  let bBlk (i j s : ℕ) : List ℕ := block e (bPos s j i) (bLen (j, i))
  have hdPos_step : ∀ s ≥ 1,
      dPos (s + 1) = bStart s + ((pairsBefore s).map bLen).sum := by
    intro s hs
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    dsimp only [dPos, bStart, aPos, dVal, bLen]
    simp only [Nat.add_sub_cancel, add_zero, stageState]
    congr 2
    refine List.map_congr_left fun p hp => ?_
    have hmem := (mem_pairsBefore_iff (s' + 1) p.1 p.2).mp hp
    rw [stageState_tbl_eq e (by omega) (by omega)]
    congr 2
    omega
  have hdPos_ge : ∀ s ≥ 1, 2 * s + 2 ≤ dPos s := by
    intro s hs
    induction s, hs using Nat.le_induction with
    | base => simp [dPos, stageState]
    | succ s hs ih =>
      rw [hdPos_step s hs]
      have h1 : 1 ≤ dVal s 0 := he_ge1 _
      dsimp only [bStart, aPos]
      omega
  have hdPos_mono : ∀ {s₁ s₂}, 1 ≤ s₁ → s₁ ≤ s₂ → dPos s₁ ≤ dPos s₂ := by
    intro s₁ s₂ hs₁ hle
    induction s₂, hle using Nat.le_induction with
    | base => exact le_refl _
    | succ s₂ hle ih =>
      rw [hdPos_step s₂ (by omega)]
      dsimp only [bStart, aPos]
      omega
  have hbLen_pos : ∀ j i, 1 ≤ i → 1 ≤ bLen (j, i) := by
    intro j i hi
    have hlt : dVal j (i - 1) < dVal j i := he (by omega)
    dsimp only [bLen]; omega
  have hbPos_end_le : ∀ {s j i}, 1 ≤ i → i ≤ j → j < s →
      bPos s j i + bLen (j, i) ≤ dPos (s + 1) := by
    intro s j i hi hij hjs
    have hmem : (j, i) ∈ pairsBefore s := (mem_pairsBefore_iff s j i).mpr ⟨hi, hij, hjs⟩
    have hidx : (pairsBefore s).idxOf (j, i) < (pairsBefore s).length :=
      List.idxOf_lt_length_of_mem hmem
    have hget : (pairsBefore s)[(pairsBefore s).idxOf (j, i)]'hidx = (j, i) :=
      List.getElem_idxOf hidx
    have hsum := list_take_sum_lt (pairsBefore s) bLen hidx (le_refl _)
    rw [hget, List.take_length] at hsum
    rw [hdPos_step s (by omega)]
    dsimp only [bPos]
    omega
  have haPos_end_le_next : ∀ s ≥ 1, aPos s + dVal s 0 ≤ dPos (s + 1) := by
    intro s hs
    rw [hdPos_step s hs]
    dsimp only [bStart]
    omega
  have hbBlk_disj : ∀ {s j₁ i₁ j₂ i₂},
      1 ≤ i₁ → i₁ ≤ j₁ → j₁ < s →
      1 ≤ i₂ → i₂ ≤ j₂ → j₂ < s →
      (j₁, i₁) ≠ (j₂, i₂) →
      ListLt (bBlk i₁ j₁ s) (bBlk i₂ j₂ s) ∨ ListLt (bBlk i₂ j₂ s) (bBlk i₁ j₁ s) := by
    intro s j₁ i₁ j₂ i₂ hi₁ hj₁ hs₁ hi₂ hj₂ hs₂ hne
    have hm1 : (j₁, i₁) ∈ pairsBefore s := (mem_pairsBefore_iff s j₁ i₁).mpr ⟨hi₁, hj₁, hs₁⟩
    have hm2 : (j₂, i₂) ∈ pairsBefore s := (mem_pairsBefore_iff s j₂ i₂).mpr ⟨hi₂, hj₂, hs₂⟩
    have hidx1 : (pairsBefore s).idxOf (j₁, i₁) < (pairsBefore s).length :=
      List.idxOf_lt_length_of_mem hm1
    have hidx2 : (pairsBefore s).idxOf (j₂, i₂) < (pairsBefore s).length :=
      List.idxOf_lt_length_of_mem hm2
    have hidx_ne : (pairsBefore s).idxOf (j₁, i₁) ≠ (pairsBefore s).idxOf (j₂, i₂) := by
      intro heq
      apply hne
      rw [← List.getElem_idxOf hidx1, ← List.getElem_idxOf hidx2]
      congr 1
    rcases lt_or_gt_of_ne hidx_ne with hlt | hgt
    · left
      apply block_lt_block he
      have hsum := list_take_sum_lt (pairsBefore s) bLen hlt (le_of_lt hidx2)
      rw [List.getElem_idxOf hidx1] at hsum
      dsimp only [bPos]; omega
    · right
      apply block_lt_block he
      have hsum := list_take_sum_lt (pairsBefore s) bLen hgt (le_of_lt hidx1)
      rw [List.getElem_idxOf hidx2] at hsum
      dsimp only [bPos]; omega
  -- Define pieces `xPieces j k` for `j ≥ 1`, `StrictSorted k`, `k.length = j`, `∀ t ∈ k, j < t`
  let xPieces (j : ℕ) (k : List ℕ) : List (List ℕ) :=
    aBlk j :: (List.range j).map (fun r => bBlk (r + 1) j (k.getD r 0))
  have hxPieces_len : ∀ j k, (xPieces j k).length = j + 1 := by
    intro j k; simp [xPieces]
  have hxPieces_acc : ∀ j k, 1 ≤ j → StrictSorted k → k.length = j → (∀ t ∈ k, j < t) →
      accLengths 0 (xPieces j k) = dBlk j ∧ (xPieces j k).flatten.length = dVal j j := by
    intro j k hj hks hklen hkgt
    have haux : ∀ r, r ≤ j →
        accLengths 0 (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))) =
          block e (dPos j) (r + 1) ∧
        (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))).flatten.length =
          dVal j r := by
      intro r
      induction r with
      | zero =>
        intro _
        simp [accLengths, aBlk, block, dVal]
      | succ r ih =>
        intro hr
        obtain ⟨hacc, hflen⟩ := ih (by omega)
        have heq_list :
            aBlk j :: (List.range (r + 1)).map (fun t => bBlk (t + 1) j (k.getD t 0)) =
            (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))) ++
            [bBlk (r + 1) j (k.getD r 0)] := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
        have hbl : (bBlk (r + 1) j (k.getD r 0)).length = dVal j (r + 1) - dVal j r := by
          simp [bBlk, block_length, bLen]
        have hlt : dVal j r < dVal j (r + 1) := he (by omega)
        have hsum : dVal j r + (dVal j (r + 1) - dVal j r) = dVal j (r + 1) := by omega
        refine ⟨?_, ?_⟩
        · rw [heq_list, accLengths_append, hacc, hflen]
          simp only [zero_add, accLengths, hbl, hsum]
          simp only [block, List.range_succ, List.map_append, List.map_singleton, dVal]
        · rw [heq_list, List.flatten_append, List.flatten_singleton, List.length_append, hflen,
            hbl, hsum]
    exact haux j (le_refl j)
  have hxPieces_sort : ∀ j k, 1 ≤ j → StrictSorted k → k.length = j → (∀ t ∈ k, j < t) →
      StrictSorted (xPieces j k).flatten := by
    intro j k hj hks hklen hkgt
    have hk_get : ∀ r (hr : r < j), k.getD r 0 = k[r]'(by omega) := fun r hr => by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < k.length)]
    have hk_lt : ∀ r₁ r₂, r₁ < r₂ → r₂ < j → k.getD r₁ 0 < k.getD r₂ 0 := by
      intro r₁ r₂ h12 h2
      rw [hk_get r₁ (by omega), hk_get r₂ h2]
      exact List.pairwise_iff_getElem.mp hks r₁ r₂ (by omega) (by omega) h12
    have hk_gtj : ∀ r, r < j → j < k.getD r 0 := by
      intro r hr
      rw [hk_get r hr]
      exact hkgt _ (List.getElem_mem _)
    have haux : ∀ r, r ≤ j →
        StrictSorted (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))).flatten := by
      intro r
      induction r with
      | zero => intro _; simp [aBlk, block_strictSorted he]
      | succ r ih =>
        intro hr
        have heq_list :
            aBlk j :: (List.range (r + 1)).map (fun t => bBlk (t + 1) j (k.getD t 0)) =
            (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))) ++
            [bBlk (r + 1) j (k.getD r 0)] := by
          rw [List.range_succ, List.map_append, List.map_singleton, List.cons_append]
        rw [heq_list, List.flatten_append, List.flatten_singleton]
        refine strictSorted_append (ih (by omega)) (block_strictSorted he _ _) ?_
        intro u hu v hv
        rw [List.flatten_cons, List.mem_append] at hu
        rcases hu with hua | hub
        · have hkr : j < k.getD r 0 := hk_gtj r (by omega)
          have h1 : aPos j + dVal j 0 ≤ dPos (k.getD r 0) :=
            le_trans (haPos_end_le_next j hj) (hdPos_mono (by omega) hkr)
          have h2 : dPos (k.getD r 0) ≤ bPos (k.getD r 0) j (r + 1) := by
            dsimp only [bPos, bStart, aPos]; omega
          exact block_lt_block he (le_trans h1 h2) u hua v hv
        · rcases List.mem_flatten.mp hub with ⟨w, hw, huw⟩
          rcases List.mem_map.mp hw with ⟨t, ht, rfl⟩
          rw [List.mem_range] at ht
          have htk : k.getD t 0 < k.getD r 0 := hk_lt t r ht (by omega)
          have h1 : bPos (k.getD t 0) j (t + 1) + bLen (j, t + 1) ≤ dPos (k.getD t 0 + 1) :=
            hbPos_end_le (by omega) (by omega) (hk_gtj t (by omega))
          have h2 : dPos (k.getD t 0 + 1) ≤ dPos (k.getD r 0) :=
            hdPos_mono (by omega) htk
          have h3 : dPos (k.getD r 0) ≤ bPos (k.getD r 0) j (r + 1) := by
            dsimp only [bPos, bStart, aPos]; omega
          exact block_lt_block he (le_trans h1 (le_trans h2 h3)) u huw v hv
    exact haux j (le_refl j)
  let X : Set (List ℕ) := { x | ∃ j ≥ 1, ∃ k : List ℕ,
    StrictSorted k ∧ k.length = j ∧ (∀ t ∈ k, j < t) ∧ x = (xPieces j k).flatten }
  refine ⟨X, ?_, ?_, ?_⟩
  · rintro x ⟨j, hj, k, hks, hklen, hkgt, rfl⟩
    exact hxPieces_sort j k hj hks hklen hkgt
  · -- Order-type `ω ^ j` embedding for every `j ≥ 1`
    intro j hj
    refine ⟨fun a => (xPieces j (toListAux j (j + 1) a)).flatten,
      fun a => ⟨j, hj, toListAux j (j + 1) a, toListAux_strictSorted j (j + 1) a,
        toListAux_length j (j + 1) a,
        fun t ht => by have := toListAux_ge j (j + 1) a t ht; omega, rfl⟩,
      fun a b => ?_, fun a b hab => ?_⟩
    · have h1 := (hxPieces_acc j (toListAux j (j + 1) a) hj (toListAux_strictSorted j (j + 1) a)
        (toListAux_length j (j + 1) a)
        (fun t ht => by have := toListAux_ge j (j + 1) a t ht; omega)).2
      have h2 := (hxPieces_acc j (toListAux j (j + 1) b) hj (toListAux_strictSorted j (j + 1) b)
        (toListAux_length j (j + 1) b)
        (fun t ht => by have := toListAux_ge j (j + 1) b t ht; omega)).2
      rw [h1, h2]
    · obtain ⟨r, hr, hprev, hlt_r⟩ := toListAux_first_diff j (j + 1) a b hab
      let ka := toListAux j (j + 1) a
      let kb := toListAux j (j + 1) b
      have hsplit : ∀ k : List ℕ,
          (xPieces j k).flatten =
            (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (k.getD t 0))).flatten ++
            bBlk (r + 1) j (k.getD r 0) ++
            ((List.range (j - r - 1)).map (fun t => bBlk (r + 1 + t + 1) j (k.getD (r + 1 + t) 0))).flatten := by
        intro k
        have hrj : List.range j = List.range r ++ [r] ++ (List.range (j - r - 1)).map (fun t => r + 1 + t) := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            simp only [List.getElem_range]
            by_cases hi1 : i < r
            · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
              simp
            · by_cases hi2 : i = r
              · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
                simp [hi2]
              · rw [List.getElem_append_right (by simp; omega)]
                simp; omega
        dsimp only [xPieces]
        rw [hrj, List.map_append, List.map_append, List.map_singleton, List.map_map]
        simp only [List.flatten_cons, List.flatten_append, List.flatten_nil, List.nil_append,
          List.append_assoc, Function.comp_def]
      have hpre_eq :
          (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (ka.getD t 0))).flatten =
          (aBlk j :: (List.range r).map (fun t => bBlk (t + 1) j (kb.getD t 0))).flatten := by
        congr 2
        refine List.map_congr_left fun t ht => ?_
        rw [List.mem_range] at ht
        rw [hprev t ht]
      change List.Lex (· < ·) (xPieces j ka).flatten (xPieces j kb).flatten
      rw [hsplit ka, hsplit kb, hpre_eq]
      have hlex_pre : ∀ (p u v : List ℕ), List.Lex (· < ·) u v → List.Lex (· < ·) (p ++ u) (p ++ v) := by
        intro p u v huv
        induction p with
        | nil => exact huv
        | cons x p ihp => exact List.Lex.cons ihp
      rw [List.append_assoc, List.append_assoc]
      apply hlex_pre
      have hbl_ne1 : bBlk (r + 1) j (ka.getD r 0) ≠ [] :=
        block_ne_nil (by have := hbLen_pos j (r + 1) (by omega); omega)
      have hbl_ne2 : bBlk (r + 1) j (kb.getD r 0) ≠ [] :=
        block_ne_nil (by have := hbLen_pos j (r + 1) (by omega); omega)
      have hka_gt : j < ka.getD r 0 := by
        have hlen_ka : r < ka.length := by rw [toListAux_length]; omega
        have hget : ka.getD r 0 = ka[r]'hlen_ka := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_ka]
        rw [hget]
        have := toListAux_ge j (j + 1) a (ka[r]'hlen_ka) (List.getElem_mem hlen_ka)
        omega
      have hbl_lt : ListLt (bBlk (r + 1) j (ka.getD r 0)) (bBlk (r + 1) j (kb.getD r 0)) := by
        apply block_lt_block he
        have h1 : bPos (ka.getD r 0) j (r + 1) + bLen (j, r + 1) ≤ dPos (ka.getD r 0 + 1) :=
          hbPos_end_le (by omega) (by omega) hka_gt
        have h2 : dPos (ka.getD r 0 + 1) ≤ dPos (kb.getD r 0) :=
          hdPos_mono (by omega) hlt_r
        have h3 : dPos (kb.getD r 0) ≤ bPos (kb.getD r 0) j (r + 1) := by
          dsimp only [bPos, bStart, aPos]; omega
        exact le_trans h1 (le_trans h2 h3)
      cases h1 : bBlk (r + 1) j (ka.getD r 0) with
      | nil => exact absurd h1 hbl_ne1
      | cons u₁ t₁ =>
        cases h2 : bBlk (r + 1) j (kb.getD r 0) with
        | nil => exact absurd h2 hbl_ne2
        | cons u₂ t₂ =>
          simp only [List.cons_append]
          exact List.Lex.rel (hbl_lt u₁ (by rw [h1]; simp) u₂ (by rw [h2]; simp))
  · -- Unequal-length pairs in `X` admit valid `FormBody` with `e l < zs ⊆ range e`
    rintro x ⟨j, hj, k, hks, hklen, hkgt, rfl⟩ y ⟨r, hr, p, hps, hplen, hpgt, rfl⟩ hxy_len
    have haccX := hxPieces_acc j k hj hks hklen hkgt
    have haccY := hxPieces_acc r p hr hps hplen hpgt
    have hjr : j < r := by
      rw [haccX.2, haccY.2] at hxy_len
      by_contra hge
      have hle : r ≤ j := by omega
      have : dVal r r ≤ dVal j j := he.monotone (by have := hdPos_mono hr hle; omega)
      omega
    let P := xPieces j k
    let Q := xPieces r p
    have hP_ne : P ≠ [] := List.cons_ne_nil _ _
    have hQ_ne : Q ≠ [] := List.cons_ne_nil _ _
    have hP_prop : ∀ u ∈ P, u ≠ [] ∧ StrictSorted u := by
      intro u hu
      simp only [P, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hu
      rcases hu with rfl | ⟨t, ht, rfl⟩
      · exact ⟨block_ne_nil (by dsimp only [dVal]; rw [add_zero]; have := he_ge1 (dPos j); omega),
          block_strictSorted he _ _⟩
      · exact ⟨block_ne_nil (by have := hbLen_pos j (t + 1) (by omega); omega), block_strictSorted he _ _⟩
    have hQ_prop : ∀ v ∈ Q, v ≠ [] ∧ StrictSorted v := by
      intro v hv
      simp only [Q, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hv
      rcases hv with rfl | ⟨t, ht, rfl⟩
      · exact ⟨block_ne_nil (by dsimp only [dVal]; rw [add_zero]; have := he_ge1 (dPos r); omega),
          block_strictSorted he _ _⟩
      · exact ⟨block_ne_nil (by have := hbLen_pos r (t + 1) (by omega); omega), block_strictSorted he _ _⟩
    have hk_gtj : ∀ t < j, j < k.getD t 0 := fun t ht => by
      have hget : k.getD t 0 = k[t]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < k.length)]
      rw [hget]; exact hkgt _ (List.getElem_mem _)
    have hp_gtr : ∀ t < r, r < p.getD t 0 := fun t ht => by
      have hget : p.getD t 0 = p[t]'(by omega) := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : t < p.length)]
      rw [hget]; exact hpgt _ (List.getElem_mem _)
    have hcomp_PQ : ∀ u ∈ P, ∀ v ∈ Q, ListLt u v ∨ ListLt v u := by
      intro u hu v hv
      simp only [P, Q, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hu hv
      rcases hu with rfl | ⟨t₁, ht₁, rfl⟩ <;> rcases hv with rfl | ⟨t₂, ht₂, rfl⟩
      · left; apply block_lt_block he
        exact le_trans (haPos_end_le_next j hj) (le_trans (hdPos_mono (by omega) hjr) (by dsimp only [aPos]; omega))
      · left; apply block_lt_block he
        have hp2 := hp_gtr t₂ ht₂
        exact le_trans (haPos_end_le_next j hj)
          (le_trans (hdPos_mono (by omega) (by omega : j + 1 ≤ p.getD t₂ 0))
            (by dsimp only [bPos, bStart, aPos]; omega))
      · have hk1 := hk_gtj t₁ ht₁
        by_cases hkr : k.getD t₁ 0 < r
        · left; apply block_lt_block he
          exact le_trans (hbPos_end_le (by omega) (by omega) hk1)
            (le_trans (hdPos_mono (by omega) hkr) (by dsimp only [aPos]; omega))
        · right; apply block_lt_block he
          by_cases hkeq : k.getD t₁ 0 = r
          · rw [hkeq]; dsimp only [bPos, bStart]; omega
          · exact le_trans (haPos_end_le_next r hr)
              (le_trans (hdPos_mono (by omega) (by omega : r + 1 ≤ k.getD t₁ 0))
                (by dsimp only [bPos, bStart, aPos]; omega))
      · have hk1 := hk_gtj t₁ ht₁
        have hp2 := hp_gtr t₂ ht₂
        rcases lt_trichotomy (k.getD t₁ 0) (p.getD t₂ 0) with hlt | heq | hgt
        · left; apply block_lt_block he
          exact le_trans (hbPos_end_le (by omega) (by omega) hk1)
            (le_trans (hdPos_mono (by omega) hlt) (by dsimp only [bPos, bStart, aPos]; omega))
        · rw [heq]
          exact hbBlk_disj (by omega) (by omega) (heq ▸ hk1) (by omega) (by omega) hp2
            (fun h => by have := (Prod.mk.inj h).1; omega)
        · right; apply block_lt_block he
          exact le_trans (hbPos_end_le (by omega) (by omega) hp2)
            (le_trans (hdPos_mono (by omega) hgt) (by dsimp only [bPos, bStart, aPos]; omega))
    have hhead_PQ : ∀ (h1 : P ≠ []) (h2 : Q ≠ []), ListLt (P.head h1) (Q.head h2) := by
      intro _ _
      simp only [P, Q, xPieces, List.head_cons]
      apply block_lt_block he
      exact le_trans (haPos_end_le_next j hj) (le_trans (hdPos_mono (by omega) hjr) (by dsimp only [aPos]; omega))
    obtain ⟨Ps, Qs, hPs_flat, hQs_flat, hPs_ne, hQs_ne, hQs_len1, hQs_le_Ps, hPs_le_Qs1,
        hinter_sort, hPs_head_lt⟩ :=
      mergeBlocks (P.length + Q.length) P Q (le_refl _) hP_ne hQ_ne hP_prop hQ_prop
        (hxPieces_sort j k hj hks hklen hkgt) (hxPieces_sort r p hr hps hplen hpgt)
        hcomp_PQ hhead_PQ
    let ka := Ps.length
    let kb := Qs.length
    let l := ka + kb - 1
    have hl1 : 1 ≤ l := by dsimp only [l, ka, kb]; omega
    have hka_eq : kaOf l = ka := by dsimp only [kaOf, l, ka, kb]; omega
    have hkb_eq : kbOf l = kb := by dsimp only [kbOf, l, ka, kb]; omega
    have hka_le : ka ≤ j + 1 := by
      have hlen_le : ∀ (Gs : List (List (List ℕ))), (∀ G ∈ Gs, G ≠ []) → Gs.length ≤ Gs.flatten.length := by
        intro Gs
        induction Gs with
        | nil => intro _; simp
        | cons G Gs' ihG =>
          intro hGs
          have hG1 : 1 ≤ G.length := List.length_pos_of_ne_nil (hGs G (by simp))
          have hih := ihG (fun H hH => hGs H (by simp [hH]))
          simp only [List.length_cons, List.flatten_cons, List.length_append]
          omega
      have := hlen_le Ps hPs_ne
      rw [hPs_flat, hxPieces_len] at this
      exact this
    have hl_le : l ≤ 2 * j + 1 := by dsimp only [l, ka, kb]; omega
    have hPs_nonempty : Ps ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hQs_nonempty : Qs ≠ [] := List.ne_nil_of_length_pos (by omega)
    cases hPs_cons : Ps with
    | nil => exact absurd hPs_cons hPs_nonempty
    | cons P0 Ps' =>
      cases hQs_cons : Qs with
      | nil => exact absurd hQs_cons hQs_nonempty
      | cons Q0 Qs' =>
        let A0 := P0.flatten
        let As := Ps'.map List.flatten
        let B0 := Q0.flatten
        let Bs := Qs'.map List.flatten
        let c := accLengths 0 (A0 :: As)
        let d := accLengths 0 (B0 :: Bs)
        let zs := c ++ A0 ++ d ++ B0 ++ interact As Bs
        have hc_sub : ∀ u ∈ c, u ∈ dBlk j := by
          intro u hu
          have h := accLengths_map_flatten_subset 0 (P0 :: Ps') (hPs_cons ▸ hPs_ne) u
            (by simpa [c, A0, As] using hu)
          rw [← hPs_cons, hPs_flat, haccX.1] at h
          exact h
        have hd_sub : ∀ u ∈ d, u ∈ dBlk r := by
          intro u hu
          have h := accLengths_map_flatten_subset 0 (Q0 :: Qs') (hQs_cons ▸ hQs_ne) u
            (by simpa [d, B0, Bs] using hu)
          rw [← hQs_cons, hQs_flat, haccY.1] at h
          exact h
        have hA_ne : ∀ u ∈ A0 :: As, u ≠ [] := by
          intro u hu
          have hmem : ∃ G ∈ Ps, u = G.flatten := by
            rw [hPs_cons]
            rcases List.mem_cons.mp hu with rfl | hu'
            · exact ⟨P0, by simp, rfl⟩
            · rcases List.mem_map.mp hu' with ⟨G, hG, rfl⟩
              exact ⟨G, by simp [hG], rfl⟩
          rcases hmem with ⟨G, hG, rfl⟩
          have hGne : G ≠ [] := hPs_ne G hG
          cases hGeq : G with
          | nil => exact absurd hGeq hGne
          | cons g G' =>
            have hgP : g ∈ P := hPs_flat ▸ List.mem_flatten.mpr ⟨G, hG, by rw [hGeq]; simp⟩
            exact List.append_ne_nil_of_left_ne_nil (hP_prop g hgP).1 _
        have hB_ne : ∀ v ∈ B0 :: Bs, v ≠ [] := by
          intro v hv
          have hmem : ∃ G ∈ Qs, v = G.flatten := by
            rw [hQs_cons]
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact ⟨Q0, by simp, rfl⟩
            · rcases List.mem_map.mp hv' with ⟨G, hG, rfl⟩
              exact ⟨G, by simp [hG], rfl⟩
          rcases hmem with ⟨G, hG, rfl⟩
          have hGne : G ≠ [] := hQs_ne G hG
          cases hGeq : G with
          | nil => exact absurd hGeq hGne
          | cons g G' =>
            have hgQ : g ∈ Q := hQs_flat ▸ List.mem_flatten.mpr ⟨G, hG, by rw [hGeq]; simp⟩
            exact List.append_ne_nil_of_left_ne_nil (hQ_prop g hgQ).1 _
        have hc_sort : StrictSorted c := strictSorted_accLengths 0 (A0 :: As) hA_ne
        have hd_sort : StrictSorted d := strictSorted_accLengths 0 (B0 :: Bs) hB_ne
        -- Every element of `A0` is `< dBlk r` because every block `u ∈ P0` has `ListLt u (aBlk r)`
        have hA0_lt_d : ListLt A0 d := by
          intro a ha b hb
          have hb_dr : b ∈ dBlk r := hd_sub b hb
          rcases List.mem_flatten.mp ha with ⟨u, hu, hau⟩
          have hu_lt_ar : ListLt u (aBlk r) := by
            have := hPs_head_lt hPs_nonempty hQ_ne u (by simp [hPs_cons, hu])
            simpa [Q, xPieces] using this
          have huP : u ∈ P := hPs_flat ▸ List.mem_flatten.mpr ⟨P0, by rw [hPs_cons]; simp, hu⟩
          simp only [P, xPieces, List.mem_cons, List.mem_map, List.mem_range] at huP
          rcases huP with rfl | ⟨t, ht, rfl⟩
          · exact block_lt_block he
              (le_trans (haPos_end_le_next j hj) (hdPos_mono (by omega) hjr)) a hau b hb_dr
          · have hkt_lt_r : k.getD t 0 < r := by
              by_contra hge
              have hkr : r ≤ k.getD t 0 := by omega
              have hnot : ListLt (aBlk r) (bBlk (t + 1) j (k.getD t 0)) := by
                apply block_lt_block he
                by_cases hkeq : k.getD t 0 = r
                · rw [hkeq]; dsimp only [bPos, bStart]; omega
                · exact le_trans (haPos_end_le_next r hr)
                    (le_trans (hdPos_mono (by omega) (by omega : r + 1 ≤ k.getD t 0))
                      (by dsimp only [bPos, bStart, aPos]; omega))
              have hne_ar : aBlk r ≠ [] :=
                block_ne_nil (by dsimp only [dVal]; rw [add_zero]; have := he_ge1 (dPos r); omega)
              cases har : aBlk r with
              | nil => exact absurd har hne_ar
              | cons v _ =>
                exact lt_asymm (hu_lt_ar a hau v (by rw [har]; simp))
                  (hnot v (by rw [har]; simp) a hau)
            exact block_lt_block he
              (le_trans (hbPos_end_le (by omega) (by omega) (hk_gtj t ht))
                (hdPos_mono (by omega) hkt_lt_r)) a hau b hb_dr
        have hc_lt_A0 : ListLt c A0 := by
          intro a ha b hb
          have ha_dj : a ∈ dBlk j := hc_sub a ha
          rcases List.mem_flatten.mp hb with ⟨u, hu, hbu⟩
          have huP : u ∈ P := hPs_flat ▸ List.mem_flatten.mpr ⟨P0, by rw [hPs_cons]; simp, hu⟩
          simp only [P, xPieces, List.mem_cons, List.mem_map, List.mem_range] at huP
          rcases huP with rfl | ⟨t, ht, rfl⟩
          · exact block_lt_block he (by dsimp only [aPos]; omega) a ha_dj b hbu
          · exact block_lt_block he (by
              have h1 : dPos j + (j + 1) ≤ dPos (j + 1) :=
                le_trans (by dsimp only [aPos]; omega) (haPos_end_le_next j hj)
              have h2 : dPos (j + 1) ≤ dPos (k.getD t 0) :=
                hdPos_mono (by omega) (hk_gtj t ht)
              have h3 : dPos (k.getD t 0) ≤ bPos (k.getD t 0) j (t + 1) := by
                dsimp only [bPos, bStart, aPos]; omega
              exact le_trans h1 (le_trans h2 h3)) a ha_dj b hbu
        have hd_lt_B0 : ListLt d B0 := by
          intro a ha b hb
          have ha_dr : a ∈ dBlk r := hd_sub a ha
          rcases List.mem_flatten.mp hb with ⟨v, hv, hbv⟩
          have hvQ : v ∈ Q := hQs_flat ▸ List.mem_flatten.mpr ⟨Q0, by rw [hQs_cons]; simp, hv⟩
          simp only [Q, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hvQ
          rcases hvQ with rfl | ⟨t, ht, rfl⟩
          · exact block_lt_block he (by dsimp only [aPos]; omega) a ha_dr b hbv
          · exact block_lt_block he (by
              have h1 : dPos r + (r + 1) ≤ dPos (r + 1) :=
                le_trans (by dsimp only [aPos]; omega) (haPos_end_le_next r hr)
              have h2 : dPos (r + 1) ≤ dPos (p.getD t 0) :=
                hdPos_mono (by omega) (hp_gtr t ht)
              have h3 : dPos (p.getD t 0) ≤ bPos (p.getD t 0) r (t + 1) := by
                dsimp only [bPos, bStart, aPos]; omega
              exact le_trans h1 (le_trans h2 h3)) a ha_dr b hbv
        have hinter_eq : interact (Ps.map List.flatten) (Qs.map List.flatten) =
            A0 ++ B0 ++ interact As Bs := by
          simp [hPs_cons, hQs_cons, A0, As, B0, Bs, interact]
        rw [hinter_eq] at hinter_sort
        have hA0_sort : StrictSorted A0 :=
          (List.pairwise_append.mp (List.pairwise_append.mp hinter_sort).1).1
        have hB0_inter_sort : StrictSorted (B0 ++ interact As Bs) := by
          rw [List.append_assoc] at hinter_sort
          exact (List.pairwise_append.mp hinter_sort).2.1
        have hB0_lt_inter : ListLt B0 (interact As Bs) :=
          (List.pairwise_append.mp hB0_inter_sort).2.2
        have hB0_ne : B0 ≠ [] := hB_ne B0 (by simp)
        have hA0_ne : A0 ≠ [] := hA_ne A0 (by simp)
        have hd_ne : d ≠ [] := by simp [d, accLengths]
        have hzs_sort : StrictSorted zs := by
          have h3 : StrictSorted (d ++ (B0 ++ interact As Bs)) :=
            strictSorted_append hd_sort hB0_inter_sort
              (listLt_append_right.mpr ⟨hd_lt_B0, listLt_trans hB0_ne hd_lt_B0 hB0_lt_inter⟩)
          have h2 : StrictSorted (A0 ++ (d ++ (B0 ++ interact As Bs))) :=
            strictSorted_append hA0_sort h3
              (listLt_append_right.mpr ⟨hA0_lt_d,
                listLt_trans hd_ne hA0_lt_d
                  (listLt_append_right.mpr ⟨hd_lt_B0, listLt_trans hB0_ne hd_lt_B0 hB0_lt_inter⟩)⟩)
          have h1 : StrictSorted (c ++ (A0 ++ (d ++ (B0 ++ interact As Bs)))) :=
            strictSorted_append hc_sort h2
              (listLt_append_right.mpr ⟨hc_lt_A0,
                listLt_trans hA0_ne hc_lt_A0
                  (listLt_append_right.mpr ⟨hA0_lt_d,
                    listLt_trans hd_ne hA0_lt_d
                      (listLt_append_right.mpr ⟨hd_lt_B0, listLt_trans hB0_ne hd_lt_B0 hB0_lt_inter⟩)⟩)⟩)
          simpa [zs, List.append_assoc] using h1
        have hA_flat : (A0 :: As).flatten = P.flatten := by
          have h1 : (Ps.map List.flatten).flatten = Ps.flatten.flatten := flatten_map_flatten Ps
          rw [hPs_flat, hPs_cons] at h1
          simpa [A0, As] using h1
        have hB_flat : (B0 :: Bs).flatten = Q.flatten := by
          have h1 : (Qs.map List.flatten).flatten = Qs.flatten.flatten := flatten_map_flatten Qs
          rw [hQs_flat, hQs_cons] at h1
          simpa [B0, Bs] using h1
        have hzs_gt : ∀ u ∈ zs, e l < u ∧ u ∈ Set.range e := by
          have h_dj_gt : ∀ u ∈ dBlk j, e l < u ∧ u ∈ Set.range e := by
            intro u hu
            rcases block_mem_iff.mp hu with ⟨t, _, rfl⟩
            have hdge := hdPos_ge j hj
            exact ⟨he (by omega), ⟨dPos j + t, rfl⟩⟩
          have h_c_gt : ∀ u ∈ c, e l < u ∧ u ∈ Set.range e := fun u hu => h_dj_gt u (hc_sub u hu)
          have h_d_gt : ∀ u ∈ d, e l < u ∧ u ∈ Set.range e := by
            intro u hu
            rcases block_mem_iff.mp (hd_sub u hu) with ⟨t, _, rfl⟩
            have hdge := hdPos_ge r hr
            exact ⟨he (by omega), ⟨dPos r + t, rfl⟩⟩
          have h_P_gt : ∀ u ∈ P.flatten, e l < u ∧ u ∈ Set.range e := by
            intro u hu
            rcases List.mem_flatten.mp hu with ⟨w, hw, huw⟩
            simp only [P, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hw
            rcases hw with rfl | ⟨t, ht, rfl⟩
            · rcases block_mem_iff.mp huw with ⟨q, _, rfl⟩
              have hdge := hdPos_ge j hj
              exact ⟨he (by dsimp only [aPos]; omega), ⟨aPos j + q, rfl⟩⟩
            · rcases block_mem_iff.mp huw with ⟨q, _, rfl⟩
              have hkt := hk_gtj t ht
              have hdge := hdPos_ge (k.getD t 0) (by omega)
              exact ⟨he (by dsimp only [bPos, bStart, aPos]; omega), ⟨bPos (k.getD t 0) j (t + 1) + q, rfl⟩⟩
          have h_Q_gt : ∀ u ∈ Q.flatten, e l < u ∧ u ∈ Set.range e := by
            intro u hu
            rcases List.mem_flatten.mp hu with ⟨w, hw, huw⟩
            simp only [Q, xPieces, List.mem_cons, List.mem_map, List.mem_range] at hw
            rcases hw with rfl | ⟨t, ht, rfl⟩
            · rcases block_mem_iff.mp huw with ⟨q, _, rfl⟩
              have hdge := hdPos_ge r hr
              exact ⟨he (by dsimp only [aPos]; omega), ⟨aPos r + q, rfl⟩⟩
            · rcases block_mem_iff.mp huw with ⟨q, _, rfl⟩
              have hpt := hp_gtr t ht
              have hdge := hdPos_ge (p.getD t 0) (by omega)
              exact ⟨he (by dsimp only [bPos, bStart, aPos]; omega), ⟨bPos (p.getD t 0) r (t + 1) + q, rfl⟩⟩
          intro u hu
          simp only [zs, List.mem_append] at hu
          rcases hu with (((h1 | h2) | h3) | h4) | h5
          · exact h_c_gt u h1
          · exact h_P_gt u (by rw [← hA_flat, List.flatten_cons]; exact List.mem_append_left _ h2)
          · exact h_d_gt u h3
          · exact h_Q_gt u (by rw [← hB_flat, List.flatten_cons]; exact List.mem_append_left _ h4)
          · rcases (mem_interact_iff As Bs u).mp h5 with ⟨w, hw, huw⟩ | ⟨w, hw, huw⟩
            · exact h_P_gt u (by rw [← hA_flat, List.flatten_cons]; exact List.mem_append_right _ (List.mem_flatten.mpr ⟨w, hw, huw⟩))
            · exact h_Q_gt u (by rw [← hB_flat, List.flatten_cons]; exact List.mem_append_right _ (List.mem_flatten.mpr ⟨w, hw, huw⟩))
        refine ⟨l, hl1, zs, ?_, hzs_gt⟩
        refine ⟨A0, As, B0, Bs, hxy_len, hA_flat.symm, hB_flat.symm, hA_ne, hB_ne,
          by simp [As, hka_eq, ka, hPs_cons], by simp [Bs, hkb_eq, kb, hQs_cons], rfl, hzs_sort⟩

end Erdos590Finite
