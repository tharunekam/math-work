import StripCuts

namespace FourPointLines.StripCuts
open Finset
open scoped Classical

noncomputable def realRank (W : Finset ℝ) (x : W) : ℕ :=
  ((W.orderIsoOfFin rfl).symm x).val

def realizes (W : Finset ℝ) (j : ℕ) (t : ℝ) : Prop :=
  ∀ x : W, ((x : ℝ) < t ↔ realRank W x ≤ j) ∧
    (t < (x : ℝ) ↔ j < realRank W x)

theorem exists_real_cut (W : Finset ℝ) {j : ℕ} (hj : j + 1 < W.card) :
    ∃ t : ℝ, realizes W j t := by
  let e := W.orderIsoOfFin rfl
  let lo : Fin W.card := ⟨j, by omega⟩
  let hi : Fin W.card := ⟨j + 1, hj⟩
  have hiLo : lo < hi := by change j < j + 1; omega
  have hlt : (e lo : ℝ) < (e hi : ℝ) := e.strictMono hiLo
  obtain ⟨t, hlo, hhi⟩ := exists_between hlt
  refine ⟨t, fun x => ?_⟩
  let i := e.symm x
  have he : (e i : ℝ) = (x : ℝ) := congrArg Subtype.val (e.apply_symm_apply x)
  change ((x : ℝ) < t ↔ i.val ≤ j) ∧ (t < (x : ℝ) ↔ j < i.val)
  by_cases h : i.val ≤ j
  · have hle : (e i : ℝ) ≤ (e lo : ℝ) := e.monotone (show i ≤ lo from h)
    have hx : (x : ℝ) < t := he ▸ hle.trans_lt hlo
    exact ⟨iff_of_true hx h, iff_of_false (not_lt_of_gt hx) (not_lt_of_ge h)⟩
  · have hle : (e hi : ℝ) ≤ (e i : ℝ) :=
      e.monotone (show hi ≤ i from Nat.lt_of_not_ge h)
    have hx : t < (x : ℝ) := he ▸ hhi.trans_le hle
    exact ⟨iff_of_false (not_lt_of_gt hx) h, iff_of_true hx (Nat.lt_of_not_ge h)⟩

theorem realizes_order {W : Finset ℝ} {j k : ℕ} {s t : ℝ}
    (hjk : j < k) (hk : k < W.card) (hs : realizes W j s) (ht : realizes W k t) :
    s < t := by
  let x : W := W.orderIsoOfFin rfl ⟨k, hk⟩
  have hr : realRank W x = k := by simp [realRank, x]
  exact ((hs x).2.mpr (by omega)).trans ((ht x).1.mpr (by omega))

def fourStrips (s t v a b c d : ℝ) : Prop :=
  a < s ∧ s < b ∧ b < t ∧ t < c ∧ c < v ∧ v < d

theorem cutBox_iff_fourStrips {W : Finset ℝ} {q : Ranks} {u : CutTriple}
    {s t v : ℝ} (hs : realizes W u.1 s) (ht : realizes W u.2.1 t)
    (hv : realizes W u.2.2 v) (a b c d : W)
    (ha : realRank W a = q.first) (hb : realRank W b = q.second)
    (hc : realRank W c = q.third) (hd : realRank W d = q.fourth) :
    u ∈ cutBox q ↔ fourStrips s t v a b c d := by
  simp only [cutBox, Finset.mem_product, Finset.mem_Ico, fourStrips,
    (hs a).1, (hs b).2, (ht b).1, (ht c).2, (hv c).1, (hv d).2, ha, hb, hc, hd]
  tauto

theorem exists_real_strips_cubic (W : Finset ℝ) (F : Finset Ranks) {m : ℕ}
    (hW : W.card = m + 1) (hF : F.Nonempty) (hmpos : 0 < m)
    (hm : ∀ q ∈ F, q.fourth ≤ m) (huniq : pairUnique F) :
    ∃ u ∈ cutCube m, ∃ s t v : ℝ, s < t ∧ t < v ∧
      realizes W u.1 s ∧ realizes W u.2.1 t ∧ realizes W u.2.2 v ∧
      u.2.1 = u.1 + (2 * F.card / (3 * m) + 1) ∧
      4 * F.card ^ 3 ≤ 27 * m ^ 4 * (captured F u).card := by
  obtain ⟨u, hu, hord, hwidth, hcount⟩ := exists_ordered_cut_cubic F hF hmpos hm huniq
  have hmem := hu
  simp only [cutCube, Finset.mem_product, Finset.mem_range] at hmem
  obtain ⟨s, hs⟩ := exists_real_cut W (j := u.1) (by omega)
  obtain ⟨t, ht⟩ := exists_real_cut W (j := u.2.1) (by omega)
  obtain ⟨v, hv⟩ := exists_real_cut W (j := u.2.2) (by omega)
  exact ⟨u, hu, s, t, v, realizes_order hord.1 (by omega) hs ht,
    realizes_order hord.2 (by omega) ht hv, hs, ht, hv, hwidth, hcount⟩

theorem realRank_injective (W : Finset ℝ) : Function.Injective (realRank W) := by
  intro a b h
  apply (W.orderIsoOfFin rfl).symm.injective
  exact Fin.ext h

theorem exists_at_rank (W : Finset ℝ) {i : ℕ} (hi : i < W.card) :
    ∃ x : W, realRank W x = i := by
  exact ⟨W.orderIsoOfFin rfl ⟨i, hi⟩, by simp [realRank]⟩

theorem middle_strip_card {W : Finset ℝ} {j k : ℕ} {s t : ℝ}
    (hk : k < W.card) (hs : realizes W j s) (ht : realizes W k t) :
    (W.filter (fun x => s < x ∧ x < t)).card = k - j := by
  classical
  calc
    _ = (Ioc j k).card := by
      apply Finset.card_bij (fun x hx => realRank W ⟨x, (Finset.mem_filter.mp hx).1⟩)
      · intro x hx
        let y : W := ⟨x, (Finset.mem_filter.mp hx).1⟩
        obtain ⟨hl, hr⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_Ioc.mpr ⟨(hs y).2.mp hl, (ht y).1.mp hr⟩
      · intro a ha b hb he
        exact congrArg Subtype.val (realRank_injective W he)
      · intro i hi
        obtain ⟨hj, htop⟩ := Finset.mem_Ioc.mp hi
        obtain ⟨x, hx⟩ := exists_at_rank W (htop.trans_lt hk)
        have hm : (x : ℝ) ∈ W.filter (fun r => s < r ∧ r < t) :=
          Finset.mem_filter.mpr ⟨x.property, (hs x).2.mpr (by omega), (ht x).1.mpr (by omega)⟩
        exact ⟨x.val, hm, hx⟩
    _ = k - j := by simp

noncomputable def realFamily (W : Finset ℝ) (F : Finset Ranks) (s t v : ℝ) : Finset Ranks := by
  classical
  exact F.filter fun q => ∃ a b c d : W, realRank W a = q.first ∧ realRank W b = q.second ∧
    realRank W c = q.third ∧ realRank W d = q.fourth ∧ fourStrips s t v a b c d

theorem captured_eq_realFamily {W : Finset ℝ} {F : Finset Ranks} {u : CutTriple} {s t v : ℝ}
    (hm : ∀ q ∈ F, q.fourth < W.card)
    (hs : realizes W u.1 s) (ht : realizes W u.2.1 t) (hv : realizes W u.2.2 v) :
    captured F u = realFamily W F s t v := by
  classical
  ext q
  simp only [captured, realFamily, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hbox⟩
    have hq₄ := hm q hq
    have h₁ := q.first_lt_second
    have h₂ := q.second_lt_third
    have h₃ := q.third_lt_fourth
    obtain ⟨a, ha⟩ := exists_at_rank W (i := q.first) (by omega)
    obtain ⟨b, hb⟩ := exists_at_rank W (i := q.second) (by omega)
    obtain ⟨c, hc⟩ := exists_at_rank W (i := q.third) (by omega)
    obtain ⟨d, hd⟩ := exists_at_rank W hq₄
    exact ⟨hq, a, b, c, d, ha, hb, hc, hd,
      (cutBox_iff_fourStrips hs ht hv a b c d ha hb hc hd).mp hbox⟩
  · rintro ⟨hq, a, b, c, d, ha, hb, hc, hd, hstrip⟩
    exact ⟨hq, (cutBox_iff_fourStrips hs ht hv a b c d ha hb hc hd).mpr hstrip⟩

theorem real_family_cubic (W : Finset ℝ) (F : Finset Ranks) {m : ℕ}
    (hW : W.card = m + 1) (hF : F.Nonempty) (hmpos : 0 < m)
    (hm : ∀ q ∈ F, q.fourth ≤ m) (huniq : pairUnique F) :
    ∃ s t v : ℝ, s < t ∧ t < v ∧
      (W.filter (fun x => s < x ∧ x < t)).card = 2 * F.card / (3 * m) + 1 ∧
      4 * F.card ^ 3 ≤ 27 * m ^ 4 * (realFamily W F s t v).card := by
  obtain ⟨u, hu, s, t, v, hst, htv, hs, ht, hv, hwidth, hcount⟩ :=
    exists_real_strips_cubic W F hW hF hmpos hm huniq
  simp only [cutCube, Finset.mem_product, Finset.mem_range] at hu
  have he := captured_eq_realFamily (F := F) (fun q hq => (hm q hq).trans_lt (by omega)) hs ht hv
  rw [he] at hcount
  exact ⟨s, t, v, hst, htv, (middle_strip_card (by omega) hs ht).trans (by rw [hwidth, Nat.add_sub_cancel_left]), hcount⟩

end FourPointLines.StripCuts
