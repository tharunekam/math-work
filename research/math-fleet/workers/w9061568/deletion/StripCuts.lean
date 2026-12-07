import Mathlib

/-!
Double counting three simultaneous cuts of a linearly ordered point set.
Ranks start at zero. If the largest rank is m, the possible cut positions are
0 through m − 1, where the cut after position i separates i from i + 1.
-/

namespace FourPointLines.StripCuts

open Finset

structure Ranks where
  first : ℕ
  second : ℕ
  third : ℕ
  fourth : ℕ
  first_lt_second : first < second
  second_lt_third : second < third
  third_lt_fourth : third < fourth
  deriving DecidableEq

abbrev CutTriple := ℕ × ℕ × ℕ

def cutCube (m : ℕ) : Finset CutTriple :=
  range m ×ˢ (range m ×ˢ range m)

def cutBox (q : Ranks) : Finset CutTriple :=
  Ico q.first q.second ×ˢ (Ico q.second q.third ×ˢ Ico q.third q.fourth)

def gapProduct (q : Ranks) : ℕ :=
  (q.second - q.first) * ((q.third - q.second) * (q.fourth - q.third))

def captured (F : Finset Ranks) (u : CutTriple) : Finset Ranks :=
  F.filter (fun q => u ∈ cutBox q)

theorem cutCube_card (m : ℕ) : (cutCube m).card = m ^ 3 := by
  simp [cutCube, Finset.card_product, pow_succ, Nat.mul_assoc]

theorem cutBox_card (q : Ranks) : (cutBox q).card = gapProduct q := by
  simp [cutBox, Finset.card_product, gapProduct]

theorem cutBox_subset_cube {q : Ranks} {m : ℕ} (h : q.fourth ≤ m) :
    cutBox q ⊆ cutCube m := by
  intro u hu
  simp only [cutBox, cutCube, Finset.mem_product, Finset.mem_Ico, Finset.mem_range] at hu ⊢
  have h₂ := q.second_lt_third
  have h₃ := q.third_lt_fourth
  omega

theorem cutBox_strict_order {q : Ranks} {u : CutTriple} (hu : u ∈ cutBox q) :
    u.1 < u.2.1 ∧ u.2.1 < u.2.2 := by
  simp only [cutBox, Finset.mem_product, Finset.mem_Ico] at hu
  omega

/-- The number of admissible pairs of a quadruple and a cut triple, in both orders. -/
theorem sum_captured_eq_gap_products (F : Finset Ranks) {m : ℕ}
    (hm : ∀ q ∈ F, q.fourth ≤ m) :
    (∑ q ∈ F, gapProduct q) = ∑ u ∈ cutCube m, (captured F u).card := by
  let relates := fun (q : Ranks) (u : CutTriple) => u ∈ cutBox q
  calc
    (∑ q ∈ F, gapProduct q) = ∑ q ∈ F, ((cutCube m).bipartiteAbove relates q).card := by
      apply Finset.sum_congr rfl
      intro q hq
      have he : (cutCube m).bipartiteAbove relates q = cutBox q := by
        ext u
        change (u ∈ (cutCube m).filter (fun v => v ∈ cutBox q)) ↔ u ∈ cutBox q
        rw [Finset.mem_filter]
        exact ⟨And.right, fun hv => ⟨cutBox_subset_cube (hm q hq) hv, hv⟩⟩
      rw [he, cutBox_card]
    _ = ∑ u ∈ cutCube m, (captured F u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := F) (t := cutCube m) relates

/-- Some cut triple captures at least the average expressed without division. -/
theorem exists_cut_of_gap_sum (F : Finset Ranks) {m : ℕ} (hmpos : 0 < m)
    (hm : ∀ q ∈ F, q.fourth ≤ m) :
    ∃ u ∈ cutCube m, (∑ q ∈ F, gapProduct q) ≤ m ^ 3 * (captured F u).card := by
  have hcube : (cutCube m).Nonempty := ⟨(0, 0, 0), by simp [cutCube, hmpos]⟩
  obtain ⟨u, hu, hmax⟩ :=
    (cutCube m).exists_max_image (fun v => (captured F v).card) hcube
  refine ⟨u, hu, ?_⟩
  calc
    (∑ q ∈ F, gapProduct q) = ∑ v ∈ cutCube m, (captured F v).card :=
      sum_captured_eq_gap_products F hm
    _ ≤ ∑ _v ∈ cutCube m, (captured F u).card := Finset.sum_le_sum hmax
    _ = m ^ 3 * (captured F u).card := by simp [cutCube_card]

/-- Three ordered cuts exist when every quadruple has three positive gaps at least h. -/
theorem exists_ordered_cut_of_min_gap {F : Finset Ranks} {m h : ℕ}
    (hF : F.Nonempty) (hmpos : 0 < m) (hh : 0 < h)
    (hm : ∀ q ∈ F, q.fourth ≤ m)
    (hg : ∀ q ∈ F, h ≤ q.second - q.first ∧ h ≤ q.third - q.second ∧
      h ≤ q.fourth - q.third) :
    ∃ u ∈ cutCube m, (u.1 < u.2.1 ∧ u.2.1 < u.2.2) ∧
      F.card * h ^ 3 ≤ m ^ 3 * (captured F u).card := by
  obtain ⟨u, hu, htotal⟩ := exists_cut_of_gap_sum F hmpos hm
  have hscore : F.card * h ^ 3 ≤ m ^ 3 * (captured F u).card := by
    apply le_trans _ htotal
    calc
      F.card * h ^ 3 = ∑ _q ∈ F, h ^ 3 := by simp
      _ ≤ ∑ q ∈ F, gapProduct q := by
        apply Finset.sum_le_sum
        intro q hq
        obtain ⟨h₁, h₂, h₃⟩ := hg q hq
        calc
          h ^ 3 = h * (h * h) := by ring
          _ ≤ gapProduct q := Nat.mul_le_mul h₁ (Nat.mul_le_mul h₂ h₃)
  have hpositive : 0 < (captured F u).card := by
    by_contra hn
    have hz : (captured F u).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hscore
    have hleft : 0 < F.card * h ^ 3 := Nat.mul_pos (Finset.card_pos.mpr hF) (pow_pos hh _)
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpositive
  have hmem : u ∈ cutBox q := (Finset.mem_filter.mp hq).2
  exact ⟨u, hu, cutBox_strict_order hmem, hscore⟩

/-- Membership in the four ordered ranks of a support. -/
def onRanks (q : Ranks) (i : ℕ) : Prop :=
  i = q.first ∨ i = q.second ∨ i = q.third ∨ i = q.fourth

/-- The hypothesis supplied by geometric supports: two positions determine at most one support. -/
def pairUnique (F : Finset Ranks) : Prop :=
  ∀ q ∈ F, ∀ r ∈ F, ∀ i j : ℕ, i < j →
    onRanks q i → onRanks q j → onRanks r i → onRanks r j → q = r

abbrev wide (h : ℕ) (q : Ranks) : Prop :=
  h < q.second - q.first ∧ h < q.third - q.second ∧ h < q.fourth - q.third

/-- The first short consecutive pair when one exists. -/
def shortPair (h : ℕ) (q : Ranks) : ℕ × ℕ :=
  if q.second - q.first ≤ h then (q.first, q.second)
  else if q.third - q.second ≤ h then (q.second, q.third)
  else (q.third, q.fourth)

theorem shortPair_spec {q : Ranks} {h : ℕ} (hs : ¬ wide h q) :
    onRanks q (shortPair h q).1 ∧ onRanks q (shortPair h q).2 ∧
    (shortPair h q).1 < (shortPair h q).2 ∧ (shortPair h q).2 ≤ q.fourth ∧
    (shortPair h q).2 - (shortPair h q).1 ≤ h := by
  have h₂ := q.second_lt_third
  have h₃ := q.third_lt_fourth
  by_cases h₁₂ : q.second - q.first ≤ h
  · have hp : shortPair h q = (q.first, q.second) := by simp [shortPair, h₁₂]
    rw [hp]
    exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), q.first_lt_second, by omega, h₁₂⟩
  · by_cases h₂₃ : q.third - q.second ≤ h
    · have hp : shortPair h q = (q.second, q.third) := by simp [shortPair, h₁₂, h₂₃]
      rw [hp]
      exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), h₂, h₃.le, h₂₃⟩
    · have h₃₄ : q.fourth - q.third ≤ h := by
        by_contra hn
        exact hs ⟨by omega, by omega, by omega⟩
      have hp : shortPair h q = (q.third, q.fourth) := by simp [shortPair, h₁₂, h₂₃]
      rw [hp]
      exact ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inr (Or.inr rfl)), h₃, le_rfl, h₃₄⟩

/-- A short quadruple is charged by its starting position and its positive offset minus one. -/
theorem short_gap_card_le (F : Finset Ranks) {m h : ℕ}
    (hm : ∀ q ∈ F, q.fourth ≤ m) (huniq : pairUnique F) :
    (F.filter (fun q => ¬ wide h q)).card ≤ m * h := by
  let B := F.filter (fun q => ¬ wide h q)
  let key := fun q : Ranks =>
    ((shortPair h q).1, (shortPair h q).2 - (shortPair h q).1 - 1)
  have hb : ∀ q ∈ B, q ∈ F ∧ ¬ wide h q := by
    intro q hq
    exact Finset.mem_filter.mp hq
  have bound : B.card ≤ (range m ×ˢ range h).card := by
    apply Finset.card_le_card_of_injOn key
    · intro q hq
      obtain ⟨hqF, hqn⟩ := hb q hq
      obtain ⟨_, _, hlt, htop, hgap⟩ := shortPair_spec hqn
      have hqm := hm q hqF
      change ((shortPair h q).1, (shortPair h q).2 - (shortPair h q).1 - 1) ∈
        range m ×ˢ range h
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · intro q hq r hr heq
      obtain ⟨hqF, hqn⟩ := hb q hq
      obtain ⟨hrF, hrn⟩ := hb r hr
      obtain ⟨hqi, hqj, hqlt, _, _⟩ := shortPair_spec hqn
      obtain ⟨hri, hrj, hrlt, _, _⟩ := shortPair_spec hrn
      have hi := congrArg (fun x : ℕ × ℕ => x.1) heq
      have hd := congrArg (fun x : ℕ × ℕ => x.2) heq
      change (shortPair h q).1 = (shortPair h r).1 at hi
      change (shortPair h q).2 - (shortPair h q).1 - 1 =
          (shortPair h r).2 - (shortPair h r).1 - 1 at hd
      have hj : (shortPair h q).2 = (shortPair h r).2 := by omega
      exact huniq q hqF r hrF _ _ hqlt hqi hqj (hi.symm ▸ hri) (hj.symm ▸ hrj)
  simpa [B, Finset.card_product] using bound

/-- For the full pair-unique family, remove at most m*h short supports and capture the rest
according to the three gap lengths. The score uses all supports captured by the chosen cuts. -/
theorem exists_ordered_cut_of_pair_unique (F : Finset Ranks) {m h : ℕ}
    (hmpos : 0 < m) (hm : ∀ q ∈ F, q.fourth ≤ m) (huniq : pairUnique F)
    (hmany : m * h < F.card) :
    ∃ u ∈ cutCube m, (u.1 < u.2.1 ∧ u.2.1 < u.2.2) ∧
      (F.card - m * h) * (h + 1) ^ 3 ≤ m ^ 3 * (captured F u).card := by
  let G := F.filter (wide h)
  have hbad := short_gap_card_le (h := h) F hm huniq
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (wide h)
  have hsize : F.card - m * h ≤ G.card := by
    change F.card - m * h ≤ (F.filter (wide h)).card
    omega
  have hG : G.Nonempty := Finset.card_pos.mp (by omega)
  have hsub : G ⊆ F := Finset.filter_subset _ _
  have hg : ∀ q ∈ G, h + 1 ≤ q.second - q.first ∧ h + 1 ≤ q.third - q.second ∧
      h + 1 ≤ q.fourth - q.third := by
    intro q hq
    exact (Finset.mem_filter.mp hq).2
  obtain ⟨u, hu, huord, hscore⟩ :=
    exists_ordered_cut_of_min_gap hG hmpos (Nat.zero_lt_succ h)
      (fun q hq => hm q (hsub hq)) hg
  have hcap : captured G u ⊆ captured F u := by
    intro q hq
    obtain ⟨hqG, hbox⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hsub hqG, hbox⟩
  refine ⟨u, hu, huord, ?_⟩
  calc
    (F.card - m * h) * (h + 1) ^ 3 ≤ G.card * (h + 1) ^ 3 :=
      Nat.mul_le_mul_right _ hsize
    _ ≤ m ^ 3 * (captured G u).card := hscore
    _ ≤ m ^ 3 * (captured F u).card := Nat.mul_le_mul_left _ (Finset.card_le_card hcap)

/-- Optimizing the minimum admissible gap gives a scale-free estimate for all nonempty
pair-unique families. Here m is the greatest allowed zero-based point rank, so there are
exactly m possible cuts, between m+1 ranks. -/
theorem exists_ordered_cut_density (F : Finset Ranks) {m : ℕ}
    (hF : F.Nonempty) (hmpos : 0 < m) (hm : ∀ q ∈ F, q.fourth ≤ m)
    (huniq : pairUnique F) :
    ∃ u ∈ cutCube m, (u.1 < u.2.1 ∧ u.2.1 < u.2.2) ∧
      27 * F.card ^ 4 ≤ 256 * m ^ 6 * (captured F u).card := by
  let h := 3 * F.card / (4 * m)
  have hpos : 0 < F.card := Finset.card_pos.mpr hF
  have hlower : 4 * m * h ≤ 3 * F.card := Nat.mul_div_le _ _
  have hl : 4 * (m * h) ≤ 3 * F.card := by
    simpa only [Nat.mul_assoc] using hlower
  have hupper : 3 * F.card < (h + 1) * (4 * m) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 4 * m)).mp (Nat.lt_succ_self h)
  have hmany : m * h < F.card := by omega
  have hremaining : F.card ≤ 4 * (F.card - m * h) := by omega
  have hgap : 3 * F.card ≤ (4 * m) * (h + 1) := by
    rw [Nat.mul_comm (4 * m) (h + 1)]
    exact hupper.le
  obtain ⟨u, hu, huord, hscore⟩ := exists_ordered_cut_of_pair_unique F hmpos hm huniq hmany
  refine ⟨u, hu, huord, ?_⟩
  calc
    27 * F.card ^ 4 = F.card * (3 * F.card) ^ 3 := by ring
    _ ≤ (4 * (F.card - m * h)) * ((4 * m) * (h + 1)) ^ 3 :=
      Nat.mul_le_mul hremaining (Nat.pow_le_pow_left hgap 3)
    _ = (256 * m ^ 3) * ((F.card - m * h) * (h + 1) ^ 3) := by ring
    _ ≤ (256 * m ^ 3) * (m ^ 3 * (captured F u).card) := Nat.mul_le_mul_left _ hscore
    _ = 256 * m ^ 6 * (captured F u).card := by ring

def linkedCut (z : ℕ) (p : ℕ × ℕ) : CutTriple := (p.1, p.1 + z, p.2)

def linkedBox (z : ℕ) (q : Ranks) : Finset (ℕ × ℕ) :=
  Ico (q.second - z) q.second ×ˢ Ico q.third (q.third + z)

theorem linkedBox_card {z : ℕ} {q : Ranks} (hz : z ≤ q.second) :
    (linkedBox z q).card = z ^ 2 := by
  simp only [linkedBox, Finset.card_product, Nat.card_Ico]
  have h₁ : q.second - (q.second - z) = z := by omega
  have h₂ : q.third + z - q.third = z := by omega
  rw [h₁, h₂, pow_two]

theorem linkedBox_mem {z m : ℕ} {q : Ranks} {p : ℕ × ℕ}
    (hm : q.fourth ≤ m)
    (hg : z ≤ q.second - q.first ∧ z ≤ q.third - q.second ∧ z ≤ q.fourth - q.third)
    (hp : p ∈ linkedBox z q) :
    p ∈ range m ×ˢ range m ∧ linkedCut z p ∈ cutBox q := by
  have h₁ := q.first_lt_second
  have h₂ := q.second_lt_third
  have h₃ := q.third_lt_fourth
  simp only [linkedBox, linkedCut, cutBox, Finset.mem_product, Finset.mem_Ico,
    Finset.mem_range] at hp ⊢
  omega

theorem exists_ordered_cut_cubic (F : Finset Ranks) {m : ℕ}
    (hF : F.Nonempty) (hmpos : 0 < m) (hm : ∀ q ∈ F, q.fourth ≤ m)
    (huniq : pairUnique F) :
    ∃ u ∈ cutCube m, (u.1 < u.2.1 ∧ u.2.1 < u.2.2) ∧
      u.2.1 = u.1 + (2 * F.card / (3 * m) + 1) ∧
      4 * F.card ^ 3 ≤ 27 * m ^ 4 * (captured F u).card := by
  let h := 2 * F.card / (3 * m)
  let z := h + 1
  let G := F.filter (wide h)
  let T : Finset (ℕ × ℕ) := range m ×ˢ range m
  have hpos : 0 < F.card := Finset.card_pos.mpr hF
  have hlower : 3 * m * h ≤ 2 * F.card := Nat.mul_div_le _ _
  have hl : 3 * (m * h) ≤ 2 * F.card := by simpa only [Nat.mul_assoc] using hlower
  have hupper : 2 * F.card < (h + 1) * (3 * m) :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < 3 * m)).mp (Nat.lt_succ_self h)
  have hgap : 2 * F.card ≤ (3 * m) * z := by
    change 2 * F.card ≤ (3 * m) * (h + 1)
    rw [Nat.mul_comm (3 * m) (h + 1)]
    exact hupper.le
  have hbad := short_gap_card_le (h := h) F hm huniq
  have hpart := Finset.card_filter_add_card_filter_not (s := F) (wide h)
  have hleft : F.card ≤ 3 * G.card := by
    change F.card ≤ 3 * (F.filter (wide h)).card
    omega
  have hsub : G ⊆ F := Finset.filter_subset _ _
  have hT : T.Nonempty := ⟨(0, 0), by simp [T, hmpos]⟩
  obtain ⟨p, _, hmax⟩ := T.exists_max_image (fun v => (captured F (linkedCut z v)).card) hT
  have hdouble : G.card * z ^ 2 ≤ T.card * (captured F (linkedCut z p)).card := by
    apply Finset.card_mul_le_card_mul
      (fun (q : Ranks) (v : ℕ × ℕ) => linkedCut z v ∈ cutBox q)
    · intro q hq
      have hg : z ≤ q.second - q.first ∧ z ≤ q.third - q.second ∧ z ≤ q.fourth - q.third :=
        (Finset.mem_filter.mp hq).2
      have hz : z ≤ q.second := by omega
      rw [← linkedBox_card hz]
      apply Finset.card_le_card
      intro v hv
      exact (Finset.mem_bipartiteAbove _).mpr (linkedBox_mem (hm q (hsub hq)) hg hv)
    · intro v hv
      apply le_trans _ (hmax v hv)
      apply Finset.card_le_card
      intro q hq
      obtain ⟨hqG, hbox⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hsub hqG, hbox⟩
  have hcount : T.card = m ^ 2 := by simp [T, Finset.card_product, pow_two]
  rw [hcount] at hdouble
  have hfin : 4 * F.card ^ 3 ≤ 27 * m ^ 4 * (captured F (linkedCut z p)).card := by
    calc
      4 * F.card ^ 3 = F.card * (2 * F.card) ^ 2 := by ring
      _ ≤ 3 * G.card * ((3 * m) * z) ^ 2 := Nat.mul_le_mul hleft (Nat.pow_le_pow_left hgap 2)
      _ = (27 * m ^ 2) * (G.card * z ^ 2) := by ring
      _ ≤ (27 * m ^ 2) * (m ^ 2 * (captured F (linkedCut z p)).card) :=
        Nat.mul_le_mul_left _ hdouble
      _ = 27 * m ^ 4 * (captured F (linkedCut z p)).card := by ring
  have hc : 0 < (captured F (linkedCut z p)).card := by
    by_contra hn
    have hz : (captured F (linkedCut z p)).card = 0 := by omega
    rw [hz, Nat.mul_zero] at hfin
    have hprod : 0 < 4 * F.card ^ 3 := by positivity
    omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hc
  obtain ⟨hqF, hbox⟩ := Finset.mem_filter.mp hq
  exact ⟨_, cutBox_subset_cube (hm q hqF) hbox, cutBox_strict_order hbox, rfl, hfin⟩

end FourPointLines.StripCuts
