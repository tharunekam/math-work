import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib

namespace MathFleetVegaStructure

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance

def certNat : V → ℕ
  | Sum.inl p => if p.val = 0 ∨ p.val = 5 then 1 else 3
  | Sum.inr t =>
    if t.val = 6 ∨ t.val = 7 then 1
    else if t.val = 2 ∨ t.val = 5 then 6 else 7

theorem certNat_pos : ∀ v : V, 0 < certNat v := by decide
theorem certNat_sum : (∑ v : V, certNat v) = 62 := by decide
theorem certNat_column : ∀ y : V,
    (∑ x : V, if adj x y then certNat x else 0) = 21 := by
  decide
theorem adj_symmetric : ∀ x y : V, adj x y ↔ adj y x := by decide
theorem adj_triangle_free :
    ∀ x y z : V, adj x y → adj y z → ¬ adj x z := by decide

theorem exists_neighborhood_ge_of_certificate
    {W : Type*} [Fintype W] [Nonempty W]
    (R : W → W → Prop) [DecidableRel R]
    (a : W → ℝ) (ha : ∀ x, 0 < a x)
    (ha_sum : (∑ x : W, a x) = 62)
    (ha_column : ∀ y, (∑ x : W, if R x y then a x else 0) = 21)
    (w : W → ℝ) (hw_sum : (∑ y : W, w y) = 1) :
    ∃ x : W, 21 / 62 ≤ ∑ y : W, if R x y then w y else 0 := by
  classical
  by_contra h
  push_neg at h
  have hterm : ∀ x : W,
      a x * (∑ y : W, if R x y then w y else 0) < a x * (21 / 62) := by
    intro x
    exact mul_lt_mul_of_pos_left (h x) (ha x)
  have hlt :
      (∑ x : W, a x * (∑ y : W, if R x y then w y else 0)) <
        ∑ x : W, a x * (21 / 62) := by
    apply Finset.sum_lt_sum
    · intro x _
      exact le_of_lt (hterm x)
    · exact ⟨Classical.arbitrary W, Finset.mem_univ _, hterm _⟩
  have hleft :
      (∑ x : W, a x * (∑ y : W, if R x y then w y else 0)) = 21 := by
    calc
      _ = ∑ y : W, (∑ x : W, if R x y then a x else 0) * w y := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro x _
        by_cases hxy : R x y <;> simp [hxy]
      _ = ∑ y : W, 21 * w y := by simp_rw [ha_column]
      _ = 21 := by rw [← Finset.mul_sum, hw_sum]; norm_num
  have hright : (∑ x : W, a x * (21 / 62)) = 21 := by
    rw [← Finset.sum_mul, ha_sum]
    norm_num
  rw [hleft, hright] at hlt
  exact (lt_irrefl (21 : ℝ)) hlt

theorem exists_neighborhood_ge
    (w : V → ℝ) (hw_sum : (∑ y : V, w y) = 1) :
    ∃ x : V, 21 / 62 ≤ ∑ y : V, if adj x y then w y else 0 := by
  apply exists_neighborhood_ge_of_certificate adj (fun v => (certNat v : ℝ))
  · intro v
    exact_mod_cast certNat_pos v
  · exact_mod_cast certNat_sum
  · intro y
    exact_mod_cast certNat_column y
  · exact hw_sum

theorem exists_independent_ge
    (w : V → ℝ) (hw_sum : (∑ y : V, w y) = 1) :
    ∃ I : Finset V,
      (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) ∧
      21 / 62 ≤ ∑ y ∈ I, w y := by
  classical
  obtain ⟨v, hv⟩ := exists_neighborhood_ge w hw_sum
  refine ⟨Finset.univ.filter (adj v), ?_, ?_⟩
  · intro x hx y hy
    exact adj_triangle_free x v y
      ((adj_symmetric v x).mp (Finset.mem_filter.mp hx).2)
      (Finset.mem_filter.mp hy).2
  · simpa only [Finset.sum_filter] using hv

end MathFleetVegaStructure

namespace MathFleetVegaStructure

abbrev L (i : Fin 8) : V := Sum.inl i
abbrev R (i : Fin 8) : V := Sum.inr i

theorem univ_eq : (Finset.univ : Finset V) =
    {L 0, L 1, L 2, L 3, L 4, L 5, L 6, L 7,
     R 0, R 1, R 2, R 3, R 4, R 5, R 6, R 7} := by decide

theorem sum_V (f : V → ℝ) :
    (∑ z, f z) =
      f (Sum.inl 0) +
      f (Sum.inl 1) +
      f (Sum.inl 2) +
      f (Sum.inl 3) +
      f (Sum.inl 4) +
      f (Sum.inl 5) +
      f (Sum.inl 6) +
      f (Sum.inl 7) +
      f (Sum.inr 0) +
      f (Sum.inr 1) +
      f (Sum.inr 2) +
      f (Sum.inr 3) +
      f (Sum.inr 4) +
      f (Sum.inr 5) +
      f (Sum.inr 6) +
      f (Sum.inr 7) := by
  norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

noncomputable def degree (w : V → ℝ) (v : V) : ℝ :=
  ∑ z : V, if adj v z then w z else 0
noncomputable def mass (w : V → ℝ) (I : Finset V) : ℝ := ∑ z ∈ I, w z

def base0 : Finset V := {L 3, L 4, L 5, R 0, R 3}
def base5 : Finset V := {L 0, L 1, L 2, R 1, R 4}

set_option maxHeartbeats 2000000 in
theorem degree_cell_bounds
    (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 61 / 180) :
    (1 / 3 ≤ mass w base0 ∨ 1 / 3 ≤ mass w base5) ∧
    mass w base0 ≤ 61 / 180 ∧ mass w base5 ≤ 61 / 180 ∧
    w (R 0) ≤ 7 / 60 ∧ w (R 1) ≤ 7 / 60 ∧
    w (R 3) ≤ 7 / 60 ∧ w (R 4) ≤ 7 / 60 ∧
    4 / 45 ≤ w (R 2) ∧ 4 / 45 ≤ w (R 5) := by
  have h0 := hd (L 0)
  have h1 := hd (L 1)
  have h2 := hd (L 2)
  have h3 := hd (L 3)
  have h4 := hd (L 4)
  have h5 := hd (L 5)
  have h6 := hd (L 6)
  have h7 := hd (L 7)
  have h8 := hd (R 0)
  have h9 := hd (R 1)
  have h10 := hd (R 2)
  have h11 := hd (R 3)
  have h12 := hd (R 4)
  have h13 := hd (R 5)
  have h14 := hd (R 6)
  have h15 := hd (R 7)
  simp only [degree, sum_V, L, R] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [sum_V] at hw_sum
  have hsum05 : 2 / 3 ≤ mass w base0 + mass w base5 := by
    norm_num [mass, base0, base5, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
    linarith only [hw_sum, h1, h2, h3, h4, h6, h7,
      h8, h9, h10, h11, h12, h13, h14, h15]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases h : 1 / 3 ≤ mass w base0
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · norm_num [mass, base0, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
    linarith only [h0]
  · norm_num [mass, base5, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
    linarith only [h5]
  · dsimp [R]
    linarith only [hw_sum, h0, h1, h2, h3, h4, h6, h7,
      h8, h9, h10, h11, h12, h13, h14]
  · dsimp [R]
    linarith only [hw_sum, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h15]
  · dsimp [R]
    linarith only [hw_sum, h0, h1, h2, h3, h4, h6, h7,
      h8, h9, h10, h11, h12, h13, h15]
  · dsimp [R]
    linarith only [hw_sum, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14]
  · dsimp [R]
    linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h15]
  · dsimp [R]
    linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, h11, h12, h13, h14]

noncomputable def Q (f : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, if adj x y then f x * f y else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Q_expansion (f : V → ℝ) :
    Q f = 2 * (
      f (Sum.inl 0) * f (Sum.inl 3) +
      f (Sum.inl 0) * f (Sum.inl 4) +
      f (Sum.inl 0) * f (Sum.inl 5) +
      f (Sum.inl 0) * f (Sum.inr 0) +
      f (Sum.inl 0) * f (Sum.inr 3) +
      f (Sum.inl 1) * f (Sum.inl 4) +
      f (Sum.inl 1) * f (Sum.inl 5) +
      f (Sum.inl 1) * f (Sum.inl 6) +
      f (Sum.inl 1) * f (Sum.inr 0) +
      f (Sum.inl 1) * f (Sum.inr 3) +
      f (Sum.inl 2) * f (Sum.inl 5) +
      f (Sum.inl 2) * f (Sum.inl 6) +
      f (Sum.inl 2) * f (Sum.inl 7) +
      f (Sum.inl 2) * f (Sum.inr 0) +
      f (Sum.inl 2) * f (Sum.inr 3) +
      f (Sum.inl 3) * f (Sum.inl 6) +
      f (Sum.inl 3) * f (Sum.inl 7) +
      f (Sum.inl 3) * f (Sum.inr 1) +
      f (Sum.inl 3) * f (Sum.inr 4) +
      f (Sum.inl 4) * f (Sum.inl 7) +
      f (Sum.inl 4) * f (Sum.inr 1) +
      f (Sum.inl 4) * f (Sum.inr 4) +
      f (Sum.inl 5) * f (Sum.inr 1) +
      f (Sum.inl 5) * f (Sum.inr 4) +
      f (Sum.inl 6) * f (Sum.inr 2) +
      f (Sum.inl 6) * f (Sum.inr 5) +
      f (Sum.inl 7) * f (Sum.inr 2) +
      f (Sum.inl 7) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 1) +
      f (Sum.inr 0) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 6) +
      f (Sum.inr 1) * f (Sum.inr 2) +
      f (Sum.inr 1) * f (Sum.inr 7) +
      f (Sum.inr 2) * f (Sum.inr 3) +
      f (Sum.inr 2) * f (Sum.inr 6) +
      f (Sum.inr 3) * f (Sum.inr 4) +
      f (Sum.inr 3) * f (Sum.inr 7) +
      f (Sum.inr 4) * f (Sum.inr 5) +
      f (Sum.inr 4) * f (Sum.inr 6) +
      f (Sum.inr 5) * f (Sum.inr 7) +
      f (Sum.inr 6) * f (Sum.inr 7)) := by
  classical
  simp only [Q, sum_V]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

noncomputable def choose (w : V → ℝ) (I : Finset V) (j : V) : V → ℝ :=
  fun z => if z ∈ I then w z else if z = j then 1 / 2 - mass w I else 0

theorem two_slot_sparse
    (w : V → ℝ) (I : Finset V) (u v : V) (p q : ℝ)
    (hu : u ∉ I) (hv : v ∉ I) (hvu : v ≠ u)
    (hmlo : 1 / 3 ≤ mass w I) (hmhi : mass w I ≤ 61 / 180)
    (hcu : 4 / 45 ≤ w u) (hcv : 4 / 45 ≤ w v)
    (hp : p ≤ 7 / 60) (hq : q ≤ 7 / 60)
    (hE1 : Q (choose w I u) = 2 * (1 / 2 - mass w I) * p)
    (hE2 : Q (choose w (insert u I) v) =
      2 * (w u * p + (1 / 2 - mass w I - w u) * q)) :
    ∃ (J : Finset V) (j : V), j ∉ J ∧
      mass w J ≤ 1 / 2 ∧ 1 / 2 - mass w J ≤ w j ∧
      25 * Q (choose w J j) ≤ 1 := by
  have hd0 : 0 ≤ 1 / 2 - mass w I := by linarith only [hmhi]
  have hdmax : 1 / 2 - mass w I ≤ 1 / 6 := by linarith only [hmlo]
  by_cases h : 1 / 2 - mass w I ≤ w u
  · refine ⟨I, u, hu, ?_, h, ?_⟩
    · linarith only [hmhi]
    · rw [hE1]
      have ht := mul_le_mul_of_nonneg_left hp hd0
      nlinarith only [ht, hdmax]
  · have hlt : w u < 1 / 2 - mass w I := lt_of_not_ge h
    have hres : 0 ≤ 1 / 2 - mass w I - w u := sub_nonneg.mpr (le_of_lt hlt)
    have hmass : mass w (insert u I) = w u + mass w I := by
      simp [mass, hu]
    have hv' : v ∉ insert u I := by simp [hvu, hv]
    refine ⟨insert u I, v, hv', ?_, ?_, ?_⟩
    · rw [hmass]
      linarith only [hres]
    · rw [hmass]
      linarith only [hdmax, hcu, hcv]
    · rw [hE2]
      have hwu : 0 ≤ w u := by linarith only [hcu]
      have ht1 := mul_le_mul_of_nonneg_left hp hwu
      have ht2 := mul_le_mul_of_nonneg_left hq hres
      nlinarith only [ht1, ht2, hdmax]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem degree_cell_sparse_mask
    (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 61 / 180) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1 / 2 ∧ 1 / 2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  rcases degree_cell_bounds w hw_sum hd with
    ⟨hc, hm0, hm5, hp0, hp1, hp3, hp4, hcap2, hcap5⟩
  rcases hc with h0 | h5
  · apply two_slot_sparse w base0 (R 2) (R 5) (w (R 3)) (w (R 0))
      (by decide) (by decide) (by decide) h0 hm0 hcap2 hcap5 hp3 hp0
    · simp only [Q_expansion]
      norm_num [choose, mass, base0, L, R,
        Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring
    · simp only [Q_expansion]
      norm_num [choose, mass, base0, L, R,
        Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring
  · apply two_slot_sparse w base5 (R 2) (R 5) (w (R 1)) (w (R 4))
      (by decide) (by decide) (by decide) h5 hm5 hcap2 hcap5 hp1 hp4
    · simp only [Q_expansion]
      norm_num [choose, mass, base5, L, R,
        Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring
    · simp only [Q_expansion]
      norm_num [choose, mass, base5, L, R,
        Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

end MathFleetVegaStructure


namespace MathFleetVegaStructure

noncomputable def deficit34 (w : V → ℝ) (i : Fin 16) : ℝ :=
  match i.val with
  | 0 => (25 / 2) * (17 / 50 - degree w (L 0))
  | 1 => (75 / 2) * (17 / 50 - degree w (L 1))
  | 2 => (75 / 2) * (17 / 50 - degree w (L 2))
  | 3 => (75 / 2) * (17 / 50 - degree w (L 3))
  | 4 => (75 / 2) * (17 / 50 - degree w (L 4))
  | 5 => (25 / 2) * (17 / 50 - degree w (L 5))
  | 6 => (75 / 2) * (17 / 50 - degree w (L 6))
  | 7 => (75 / 2) * (17 / 50 - degree w (L 7))
  | 8 => (175 / 2) * (17 / 50 - degree w (R 0))
  | 9 => (175 / 2) * (17 / 50 - degree w (R 1))
  | 10 => (150 / 2) * (17 / 50 - degree w (R 2))
  | 11 => (175 / 2) * (17 / 50 - degree w (R 3))
  | 12 => (175 / 2) * (17 / 50 - degree w (R 4))
  | 13 => (150 / 2) * (17 / 50 - degree w (R 5))
  | 14 => (25 / 2) * (17 / 50 - degree w (R 6))
  | 15 => (25 / 2) * (17 / 50 - degree w (R 7))
  | _ => 0

theorem sum_fin16 (f : Fin 16 → ℝ) :
    (∑ i : Fin 16, f i) = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have hU : (Finset.univ : Finset (Fin 16)) = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide
  norm_num [hU, Fin.ext_iff] <;> ring

theorem deficit34_nonneg (w : V → ℝ)
    (hd : ∀ v : V, degree w v ≤ 17 / 50) :
    ∀ i, 0 ≤ deficit34 w i := by
  intro i
  fin_cases i
  · norm_num [deficit34]
    nlinarith only [hd (L 0)]
  · norm_num [deficit34]
    nlinarith only [hd (L 1)]
  · norm_num [deficit34]
    nlinarith only [hd (L 2)]
  · norm_num [deficit34]
    nlinarith only [hd (L 3)]
  · norm_num [deficit34]
    nlinarith only [hd (L 4)]
  · norm_num [deficit34]
    nlinarith only [hd (L 5)]
  · norm_num [deficit34]
    nlinarith only [hd (L 6)]
  · norm_num [deficit34]
    nlinarith only [hd (L 7)]
  · norm_num [deficit34]
    nlinarith only [hd (R 0)]
  · norm_num [deficit34]
    nlinarith only [hd (R 1)]
  · norm_num [deficit34]
    nlinarith only [hd (R 2)]
  · norm_num [deficit34]
    nlinarith only [hd (R 3)]
  · norm_num [deficit34]
    nlinarith only [hd (R 4)]
  · norm_num [deficit34]
    nlinarith only [hd (R 5)]
  · norm_num [deficit34]
    nlinarith only [hd (R 6)]
  · norm_num [deficit34]
    nlinarith only [hd (R 7)]

set_option maxHeartbeats 4000000 in
theorem deficit34_sum (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    (∑ i : Fin 16, deficit34 w i) = 1 := by
  rw [sum_fin16]
  norm_num [deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxHeartbeats 4000000 in
theorem degree34_capacity (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 17 / 50) :
    mass w base0 ≤ 1 / 2 ∧ mass w base5 ≤ 1 / 2 ∧
    1 / 2 ≤ mass w base0 + w (R 2) + w (R 5) ∧
    1 / 2 ≤ mass w base5 + w (R 2) + w (R 5) ∧
    4 / 25 ≤ w (R 2) + w (R 5) := by
  have h0 := hd (L 0)
  have h1 := hd (L 1)
  have h2 := hd (L 2)
  have h3 := hd (L 3)
  have h4 := hd (L 4)
  have h5 := hd (L 5)
  have h6 := hd (L 6)
  have h7 := hd (L 7)
  have h8 := hd (R 0)
  have h9 := hd (R 1)
  have h10 := hd (R 2)
  have h11 := hd (R 3)
  have h12 := hd (R 4)
  have h13 := hd (R 5)
  have h14 := hd (R 6)
  have h15 := hd (R 7)
  simp only [degree, sum_V, L, R] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [sum_V] at hw_sum
  norm_num [mass, base0, base5, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [h0]
  · linarith only [h5]
  · linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]
  · linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem mass_base0_degree (w : V → ℝ) : mass w base0 = degree w (L 0) := by
  simp only [degree, sum_V]
  norm_num [mass, base0, L, R, adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem mass_base5_degree (w : V → ℝ) : mass w base5 = degree w (L 5) := by
  simp only [degree, sum_V]
  norm_num [mass, base5, L, R, adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

end MathFleetVegaStructure

namespace MathFleetVegaStructure

theorem two_slot_weighted_sparse
    (w : V → ℝ) (I : Finset V) (u v : V) (p q : ℝ)
    (hu : u ∉ I) (hv : v ∉ I) (hvu : v ≠ u)
    (hm : mass w I ≤ 1 / 2)
    (hwu : 0 ≤ w u) (hwv : 0 ≤ w v)
    (hr : 0 < w u + w v)
    (hcap : 1 / 2 - mass w I ≤ w u + w v)
    (havg : 50 * (1 / 2 - mass w I) * (w u * p + w v * q) ≤ w u + w v)
    (hE1 : Q (choose w I u) = 2 * (1 / 2 - mass w I) * p)
    (hE2 : Q (choose w (insert u I) v) =
      2 * (w u * p + (1 / 2 - mass w I - w u) * q))
    (hE3 : Q (choose w I v) = 2 * (1 / 2 - mass w I) * q)
    (hE4 : Q (choose w (insert v I) u) =
      2 * (w v * q + (1 / 2 - mass w I - w v) * p)) :
    ∃ (J : Finset V) (j : V), j ∉ J ∧
      mass w J ≤ 1 / 2 ∧ 1 / 2 - mass w J ≤ w j ∧
      25 * Q (choose w J j) ≤ 1 := by
  have hd : 0 ≤ 1 / 2 - mass w I := sub_nonneg.mpr hm
  have aux :
      ∀ (u v : V) (p q : ℝ),
        u ∉ I → v ∉ I → v ≠ u →
        0 ≤ w u → 0 ≤ w v → 0 < w u + w v →
        1 / 2 - mass w I ≤ w u + w v →
        50 * (1 / 2 - mass w I) * (w u * p + w v * q) ≤ w u + w v →
        p ≤ q →
        Q (choose w I u) = 2 * (1 / 2 - mass w I) * p →
        Q (choose w (insert u I) v) =
          2 * (w u * p + (1 / 2 - mass w I - w u) * q) →
        ∃ (J : Finset V) (j : V), j ∉ J ∧
          mass w J ≤ 1 / 2 ∧ 1 / 2 - mass w J ≤ w j ∧
          25 * Q (choose w J j) ≤ 1 := by
    intro u v p q hu hv hvu hwu hwv hr hcap havg hpq hE1 hE2
    by_cases h : 1 / 2 - mass w I ≤ w u
    · refine ⟨I, u, hu, hm, h, ?_⟩
      rw [hE1]
      have hdiff : 0 ≤ (1 / 2 - mass w I) * w v * (q - p) :=
        mul_nonneg (mul_nonneg hd hwv) (sub_nonneg.mpr hpq)
      have hc : (25 * (2 * (1 / 2 - mass w I) * p)) * (w u + w v) ≤
          1 * (w u + w v) := by
        nlinarith only [havg, hdiff]
      by_contra hn
      have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hr
      nlinarith only [hc, hpos]
    · have hlt : w u < 1 / 2 - mass w I := lt_of_not_ge h
      have hmass : mass w (insert u I) = w u + mass w I := by
        simp [mass, hu]
      have hv' : v ∉ insert u I := by simp [hvu, hv]
      refine ⟨insert u I, v, hv', ?_, ?_, ?_⟩
      · rw [hmass]
        linarith only [hlt]
      · rw [hmass]
        linarith only [hcap]
      · rw [hE2]
        have hdiff : 0 ≤ w u * (w u + w v - (1 / 2 - mass w I)) * (q - p) :=
          mul_nonneg (mul_nonneg hwu (sub_nonneg.mpr hcap)) (sub_nonneg.mpr hpq)
        have hc : (25 * (2 * (w u * p + (1 / 2 - mass w I - w u) * q))) *
            (w u + w v) ≤ 1 * (w u + w v) := by
          nlinarith only [havg, hdiff]
        by_contra hn
        have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hr
        nlinarith only [hc, hpos]
  by_cases hpq : p ≤ q
  · exact aux u v p q hu hv hvu hwu hwv hr hcap havg hpq hE1 hE2
  · have hqp : q ≤ p := le_of_lt (lt_of_not_ge hpq)
    apply aux v u q p hv hu (Ne.symm hvu) hwv hwu
    · simpa only [add_comm] using hr
    · simpa only [add_comm] using hcap
    · simpa only [add_comm] using havg
    · exact hqp
    · exact hE3
    · exact hE4

end MathFleetVegaStructure

namespace MathFleetVegaStructure

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem base0_weighted_energies (w : V → ℝ) :
    Q (choose w base0 (R 2)) =
      2 * (1 / 2 - mass w base0) * w (R 3) ∧
    Q (choose w (insert (R 2) base0) (R 5)) =
      2 * (w (R 2) * w (R 3) +
        (1 / 2 - mass w base0 - w (R 2)) * w (R 0)) ∧
    Q (choose w base0 (R 5)) =
      2 * (1 / 2 - mass w base0) * w (R 0) ∧
    Q (choose w (insert (R 5) base0) (R 2)) =
      2 * (w (R 5) * w (R 0) +
        (1 / 2 - mass w base0 - w (R 5)) * w (R 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Q_expansion] <;>
    norm_num [choose, mass, base0, L, R,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem base5_weighted_energies (w : V → ℝ) :
    Q (choose w base5 (R 2)) =
      2 * (1 / 2 - mass w base5) * w (R 1) ∧
    Q (choose w (insert (R 2) base5) (R 5)) =
      2 * (w (R 2) * w (R 1) +
        (1 / 2 - mass w base5 - w (R 2)) * w (R 4)) ∧
    Q (choose w base5 (R 5)) =
      2 * (1 / 2 - mass w base5) * w (R 4) ∧
    Q (choose w (insert (R 5) base5) (R 2)) =
      2 * (w (R 5) * w (R 4) +
        (1 / 2 - mass w base5 - w (R 5)) * w (R 1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Q_expansion] <;>
    norm_num [choose, mass, base5, L, R,
      Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

end MathFleetVegaStructure

namespace MathFleetVegaStructure

noncomputable def deficit340025 (w : V → ℝ) (i : Fin 16) : ℝ :=
  match i.val with
  | 0 => (20000 / 1631) * (13601 / 40000 - degree w (L 0))
  | 1 => (60000 / 1631) * (13601 / 40000 - degree w (L 1))
  | 2 => (60000 / 1631) * (13601 / 40000 - degree w (L 2))
  | 3 => (60000 / 1631) * (13601 / 40000 - degree w (L 3))
  | 4 => (60000 / 1631) * (13601 / 40000 - degree w (L 4))
  | 5 => (20000 / 1631) * (13601 / 40000 - degree w (L 5))
  | 6 => (60000 / 1631) * (13601 / 40000 - degree w (L 6))
  | 7 => (60000 / 1631) * (13601 / 40000 - degree w (L 7))
  | 8 => (140000 / 1631) * (13601 / 40000 - degree w (R 0))
  | 9 => (140000 / 1631) * (13601 / 40000 - degree w (R 1))
  | 10 => (120000 / 1631) * (13601 / 40000 - degree w (R 2))
  | 11 => (140000 / 1631) * (13601 / 40000 - degree w (R 3))
  | 12 => (140000 / 1631) * (13601 / 40000 - degree w (R 4))
  | 13 => (120000 / 1631) * (13601 / 40000 - degree w (R 5))
  | 14 => (20000 / 1631) * (13601 / 40000 - degree w (R 6))
  | 15 => (20000 / 1631) * (13601 / 40000 - degree w (R 7))
  | _ => 0

theorem deficit340025_nonneg (w : V → ℝ)
    (hd : ∀ v : V, degree w v ≤ 13601 / 40000) :
    ∀ i, 0 ≤ deficit340025 w i := by
  intro i
  fin_cases i
  · norm_num [deficit340025]
    nlinarith only [hd (L 0)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 1)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 2)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 3)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 4)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 5)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 6)]
  · norm_num [deficit340025]
    nlinarith only [hd (L 7)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 0)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 1)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 2)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 3)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 4)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 5)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 6)]
  · norm_num [deficit340025]
    nlinarith only [hd (R 7)]

set_option maxHeartbeats 4000000 in
theorem deficit340025_sum (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    (∑ i : Fin 16, deficit340025 w i) = 1 := by
  rw [sum_fin16]
  norm_num [deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxHeartbeats 4000000 in
theorem degree340025_slot_bound (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 13601 / 40000) :
    3187 / 20000 ≤ w (R 2) + w (R 5) := by
  have h0 := hd (L 0)
  have h1 := hd (L 1)
  have h2 := hd (L 2)
  have h3 := hd (L 3)
  have h4 := hd (L 4)
  have h5 := hd (L 5)
  have h6 := hd (L 6)
  have h7 := hd (L 7)
  have h8 := hd (R 0)
  have h9 := hd (R 1)
  have h10 := hd (R 2)
  have h11 := hd (R 3)
  have h12 := hd (R 4)
  have h13 := hd (R 5)
  have h14 := hd (R 6)
  have h15 := hd (R 7)
  simp only [degree, sum_V, L, R] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [sum_V] at hw_sum
  dsimp [R]
  linarith only [hw_sum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

end MathFleetVegaStructure


namespace MathFleetVegaDegree34

abbrev V := Fin 16

def W8 (j : V) : ℤ :=
  match j.val with
  | 0 => 63
  | 1 => 119
  | 2 => 119
  | 3 => 119
  | 4 => 119
  | 5 => 147
  | 6 => 119
  | 7 => 119
  | 8 => 111
  | 9 => 123
  | 10 => 119
  | 11 => 123
  | 12 => 123
  | 13 => 119
  | 14 => 63
  | 15 => 147
  | _ => 0
def W9 (j : V) : ℤ :=
  match j.val with
  | 0 => 147
  | 1 => 119
  | 2 => 119
  | 3 => 119
  | 4 => 119
  | 5 => 63
  | 6 => 119
  | 7 => 119
  | 8 => 123
  | 9 => 111
  | 10 => 119
  | 11 => 123
  | 12 => 123
  | 13 => 119
  | 14 => 147
  | 15 => 63
  | _ => 0
def W10 (j : V) : ℤ :=
  match j.val with
  | 0 => 126
  | 1 => 98
  | 2 => 98
  | 3 => 98
  | 4 => 98
  | 5 => 126
  | 6 => 98
  | 7 => 98
  | 8 => 102
  | 9 => 102
  | 10 => 98
  | 11 => 102
  | 12 => 102
  | 13 => 112
  | 14 => 42
  | 15 => 126
  | _ => 0
def W11 (j : V) : ℤ :=
  match j.val with
  | 0 => 63
  | 1 => 119
  | 2 => 119
  | 3 => 119
  | 4 => 119
  | 5 => 147
  | 6 => 119
  | 7 => 119
  | 8 => 123
  | 9 => 123
  | 10 => 119
  | 11 => 111
  | 12 => 123
  | 13 => 119
  | 14 => 147
  | 15 => 63
  | _ => 0
def W12 (j : V) : ℤ :=
  match j.val with
  | 0 => 147
  | 1 => 119
  | 2 => 119
  | 3 => 119
  | 4 => 119
  | 5 => 63
  | 6 => 119
  | 7 => 119
  | 8 => 123
  | 9 => 123
  | 10 => 119
  | 11 => 123
  | 12 => 111
  | 13 => 119
  | 14 => 63
  | 15 => 147
  | _ => 0
def W13 (j : V) : ℤ :=
  match j.val with
  | 0 => 126
  | 1 => 98
  | 2 => 98
  | 3 => 98
  | 4 => 98
  | 5 => 126
  | 6 => 98
  | 7 => 98
  | 8 => 102
  | 9 => 102
  | 10 => 112
  | 11 => 102
  | 12 => 102
  | 13 => 98
  | 14 => 126
  | 15 => 42
  | _ => 0

def W (i j : V) : ℤ :=
  match i.val with
  | 8 => W8 j
  | 9 => W9 j
  | 10 => W10 j
  | 11 => W11 j
  | 12 => W12 j
  | 13 => W13 j
  | _ => 0

def A (i : V) : ℤ := 336 + if i = 0 then 168 else 0
def B (i : V) : ℤ := 336 + if i = 5 then 168 else 0
def R (i : V) : ℤ := W10 i + W13 i
def diff (i : V) : ℤ := (if i = 0 then 1 else 0) - (if i = 5 then 1 else 0)
def ell (i : V) : ℤ :=
  if i = 0 ∨ i = 5 then 1778112
  else if i = 8 ∨ i = 9 ∨ i = 11 ∨ i = 12 then 169344 else 0

def tensor (i j k : V) : ℤ :=
  88200 * R i -
    A i * (W10 j * W11 k + W13 j * W8 k) -
    B i * (W10 j * W9 k + W13 j * W12 k)

def corrected (i j k : V) : ℤ :=
  tensor i j k - diff i * diff j * ell k

def symmetrized (i j k : V) : ℤ :=
  corrected i j k + corrected i k j + corrected j i k +
    corrected j k i + corrected k i j + corrected k j i

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem symmetrized_nonneg : ∀ i j k : V, 0 ≤ symmetrized i j k := by
  decide

theorem ell_nonneg : ∀ i : V, 0 ≤ ell i := by decide

noncomputable def weight (p : V → ℝ) (i : V) : ℝ :=
  (∑ j, (W i j : ℝ) * p j) / 1050
noncomputable def degree0 (p : V → ℝ) : ℝ := 17 / 50 - (2 / 25) * p 0
noncomputable def degree5 (p : V → ℝ) : ℝ := 17 / 50 - (2 / 25) * p 5

end MathFleetVegaDegree34

namespace MathFleetVegaDegree34

noncomputable def cubic {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, c i j k * p i * p j * p k

noncomputable def symReal {ι : Type*} (c : ι → ι → ι → ℝ) (i j k : ι) : ℝ :=
  c i j k + c i k j + c j i k + c j k i + c k i j + c k j i

theorem cubic_add {ι : Type*} [Fintype ι]
    (c d : ι → ι → ι → ℝ) (p : ι → ℝ) :
    cubic (fun i j k => c i j k + d i j k) p = cubic c p + cubic d p := by
  simp only [cubic, add_mul, Finset.sum_add_distrib]

theorem cubic_sub {ι : Type*} [Fintype ι]
    (c d : ι → ι → ι → ℝ) (p : ι → ℝ) :
    cubic (fun i j k => c i j k - d i j k) p = cubic c p - cubic d p := by
  simp only [cubic, sub_mul, Finset.sum_sub_distrib]

theorem cubic_swap12 {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ) :
    cubic (fun i j k => c j i k) p = cubic c p := by
  unfold cubic
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem cubic_swap23 {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ) :
    cubic (fun i j k => c i k j) p = cubic c p := by
  unfold cubic
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem cubic_sym {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ) :
    cubic (symReal c) p = 6 * cubic c p := by
  have h12 := cubic_swap12 c p
  have h23 := cubic_swap23 c p
  have h231 : cubic (fun i j k => c j k i) p = cubic c p :=
    (cubic_swap12 (fun i j k => c i k j) p).trans h23
  have h312 : cubic (fun i j k => c k i j) p = cubic c p :=
    (cubic_swap23 (fun i j k => c j i k) p).trans h12
  have h321 : cubic (fun i j k => c k j i) p = cubic c p :=
    (cubic_swap12 (fun i j k => c k i j) p).trans h312
  have hsplit : cubic (symReal c) p =
      cubic c p + cubic (fun i j k => c i k j) p +
      cubic (fun i j k => c j i k) p + cubic (fun i j k => c j k i) p +
      cubic (fun i j k => c k i j) p + cubic (fun i j k => c k j i) p := by
    unfold cubic symReal
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hsplit, h23, h12, h231, h312, h321]
  ring

theorem cubic_separable {ι : Type*} [Fintype ι]
    (f g h p : ι → ℝ) :
    cubic (fun i j k => f i * g j * h k) p =
      (∑ i, f i * p i) * (∑ j, g j * p j) * (∑ k, h k * p k) := by
  unfold cubic
  calc
    _ = ∑ i, ∑ j, (f i * p i) * (g j * p j) * (∑ k, h k * p k) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    _ = ∑ i, (f i * p i) * (∑ j, g j * p j) * (∑ k, h k * p k) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]

theorem cubic_nonneg {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ)
    (hc : ∀ i j k, 0 ≤ c i j k) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cubic c p := by
  unfold cubic
  apply Finset.sum_nonneg
  intro i hi
  apply Finset.sum_nonneg
  intro j hj
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (mul_nonneg (mul_nonneg (hc i j k) (hp i)) (hp j)) (hp k)

theorem corrected_cubic_nonneg (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cubic (fun i j k => (corrected i j k : ℝ)) p := by
  have hs : 0 ≤ cubic (fun i j k => (symmetrized i j k : ℝ)) p := by
    refine cubic_nonneg _ _ ?_ hp
    intro i j k
    exact_mod_cast symmetrized_nonneg i j k
  have heq : (fun i j k => (symmetrized i j k : ℝ)) =
      symReal (fun i j k => (corrected i j k : ℝ)) := by
    funext i j k
    simp only [symmetrized, symReal, Int.cast_add]
  rw [heq, cubic_sym] at hs
  linarith

theorem tensor_cubic_nonneg (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    0 ≤ cubic (fun i j k => (tensor i j k : ℝ)) p := by
  have hc := corrected_cubic_nonneg p hp
  have hell : 0 ≤ ∑ i, (ell i : ℝ) * p i := by
    apply Finset.sum_nonneg
    intro i hi
    apply mul_nonneg
    · exact_mod_cast ell_nonneg i
    · exact hp i
  have hs := mul_nonneg (sq_nonneg (∑ i, (diff i : ℝ) * p i)) hell
  have heq : (fun i j k => (corrected i j k : ℝ)) =
      fun i j k => (tensor i j k : ℝ) -
        (diff i : ℝ) * (diff j : ℝ) * (ell k : ℝ) := by
    funext i j k
    simp only [corrected, Int.cast_sub, Int.cast_mul]
  have hdecomp :
      cubic (fun i j k => (corrected i j k : ℝ)) p =
      cubic (fun i j k => (tensor i j k : ℝ)) p -
        (∑ i, (diff i : ℝ) * p i) ^ 2 * (∑ i, (ell i : ℝ) * p i) := by
    rw [heq, cubic_sub, cubic_separable]
    ring
  linarith

end MathFleetVegaDegree34

namespace MathFleetVegaDegree34

noncomputable def linear (p : V → ℝ) (c : V → ℤ) : ℝ :=
  ∑ i, (c i : ℝ) * p i

theorem linear_R (p : V → ℝ) :
    linear p R = linear p W10 + linear p W13 := by
  simp only [linear, R, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem linear_A (p : V → ℝ) :
    linear p A = 336 * (∑ i, p i) + 168 * p 0 := by
  calc
    linear p A = ∑ i, ((336 : ℝ) + (if i = 0 then 168 else 0)) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = 0 <;> norm_num [A, h]
    _ = 336 * (∑ i, p i) + 168 * p 0 := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      simp [ite_mul]

theorem linear_B (p : V → ℝ) :
    linear p B = 336 * (∑ i, p i) + 168 * p 5 := by
  calc
    linear p B = ∑ i, ((336 : ℝ) + (if i = 5 then 168 else 0)) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = 5 <;> norm_num [B, h]
    _ = 336 * (∑ i, p i) + 168 * p 5 := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      simp [ite_mul]

theorem tensor_expansion (p : V → ℝ) :
    cubic (fun i j k => (tensor i j k : ℝ)) p =
      88200 * linear p R * (∑ i, p i) ^ 2 -
      linear p A * (linear p W10 * linear p W11 + linear p W13 * linear p W8) -
      linear p B * (linear p W10 * linear p W9 + linear p W13 * linear p W12) := by
  have heq : (fun i j k => (tensor i j k : ℝ)) =
      fun i j k =>
        ((88200 : ℝ) * (R i : ℝ)) * 1 * 1 -
        (A i : ℝ) * (W10 j : ℝ) * (W11 k : ℝ) -
        (A i : ℝ) * (W13 j : ℝ) * (W8 k : ℝ) -
        (B i : ℝ) * (W10 j : ℝ) * (W9 k : ℝ) -
        (B i : ℝ) * (W13 j : ℝ) * (W12 k : ℝ) := by
    funext i j k
    simp only [tensor]
    push_cast
    ring
  unfold linear
  rw [heq]
  simp only [cubic_sub, cubic_separable, one_mul]
  have hscale : (∑ i, ((88200 : ℝ) * (R i : ℝ)) * p i) =
      88200 * (∑ i, (R i : ℝ) * p i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hscale]
  ring

theorem tensor_weight_identity (p : V → ℝ) (hsum : (∑ i, p i) = 1) :
    cubic (fun i j k => (tensor i j k : ℝ)) p =
      1050 ^ 3 * (
        (2 / 25) * (weight p 10 + weight p 13) -
        (1 - 2 * degree0 p) * (weight p 10 * weight p 11 + weight p 13 * weight p 8) -
        (1 - 2 * degree5 p) * (weight p 10 * weight p 9 + weight p 13 * weight p 12)) := by
  have h8 : linear p W8 = 1050 * weight p 8 := by
    change (∑ j, (W8 j : ℝ) * p j) = 1050 * ((∑ j, (W8 j : ℝ) * p j) / 1050)
    ring
  have h9 : linear p W9 = 1050 * weight p 9 := by
    change (∑ j, (W9 j : ℝ) * p j) = 1050 * ((∑ j, (W9 j : ℝ) * p j) / 1050)
    ring
  have h10 : linear p W10 = 1050 * weight p 10 := by
    change (∑ j, (W10 j : ℝ) * p j) = 1050 * ((∑ j, (W10 j : ℝ) * p j) / 1050)
    ring
  have h11 : linear p W11 = 1050 * weight p 11 := by
    change (∑ j, (W11 j : ℝ) * p j) = 1050 * ((∑ j, (W11 j : ℝ) * p j) / 1050)
    ring
  have h12 : linear p W12 = 1050 * weight p 12 := by
    change (∑ j, (W12 j : ℝ) * p j) = 1050 * ((∑ j, (W12 j : ℝ) * p j) / 1050)
    ring
  have h13 : linear p W13 = 1050 * weight p 13 := by
    change (∑ j, (W13 j : ℝ) * p j) = 1050 * ((∑ j, (W13 j : ℝ) * p j) / 1050)
    ring
  rw [tensor_expansion, linear_R, linear_A, linear_B]
  simp only [hsum, h8, h9, h10, h11, h12, h13]
  unfold degree0 degree5
  ring

theorem degree34_polynomial (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    (1 - 2 * degree0 p) * (weight p 10 * weight p 11 + weight p 13 * weight p 8) +
      (1 - 2 * degree5 p) * (weight p 10 * weight p 9 + weight p 13 * weight p 12) ≤
      (2 / 25) * (weight p 10 + weight p 13) := by
  have h := tensor_cubic_nonneg p hp
  rw [tensor_weight_identity p hsum] at h
  nlinarith

end MathFleetVegaDegree34

namespace MathFleetVegaStructure

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight8 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 8 = w (R 0) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W8, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight9 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 9 = w (R 1) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W9, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight10 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 10 = w (R 2) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W10, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight11 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 11 = w (R 3) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W11, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight12 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 12 = w (R 4) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W12, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]


set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit34_weight13 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.weight (deficit34 w) 13 = w (R 5) := by
  unfold MathFleetVegaDegree34.weight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.W, MathFleetVegaDegree34.W13, deficit34]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

theorem deficit34_degree0 (w : V → ℝ) :
    MathFleetVegaDegree34.degree0 (deficit34 w) = degree w (L 0) := by
  norm_num [MathFleetVegaDegree34.degree0, deficit34] <;> ring

theorem deficit34_degree5 (w : V → ℝ) :
    MathFleetVegaDegree34.degree5 (deficit34 w) = degree w (L 5) := by
  norm_num [MathFleetVegaDegree34.degree5, deficit34] <;> ring

end MathFleetVegaStructure

namespace MathFleetVegaStructure

theorem degree34_graph_polynomial (w : V → ℝ)
    (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 17 / 50) :
    (1 - 2 * mass w base0) * (w (R 2) * w (R 3) + w (R 5) * w (R 0)) +
      (1 - 2 * mass w base5) * (w (R 2) * w (R 1) + w (R 5) * w (R 4)) ≤
      (2 / 25) * (w (R 2) + w (R 5)) := by
  have h := MathFleetVegaDegree34.degree34_polynomial (deficit34 w)
    (deficit34_nonneg w hd) (deficit34_sum w hw_sum)
  rw [deficit34_degree0, deficit34_degree5,
    deficit34_weight8 w hw_sum, deficit34_weight9 w hw_sum,
    deficit34_weight10 w hw_sum, deficit34_weight11 w hw_sum,
    deficit34_weight12 w hw_sum, deficit34_weight13 w hw_sum] at h
  simpa only [mass_base0_degree, mass_base5_degree] using h

theorem degree34_sparse_mask (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hw_sum : (∑ z : V, w z) = 1)
    (hd : ∀ v : V, degree w v ≤ 17 / 50) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1 / 2 ∧ 1 / 2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  have hp := degree34_graph_polynomial w hw_sum hd
  rcases degree34_capacity w hw_sum hd with ⟨hm0, hm5, hc0, hc5, hr⟩
  have hrpos : 0 < w (R 2) + w (R 5) := by linarith only [hr]
  by_cases h0 : 50 * (1 / 2 - mass w base0) *
      (w (R 2) * w (R 3) + w (R 5) * w (R 0)) ≤ w (R 2) + w (R 5)
  · rcases base0_weighted_energies w with ⟨hE1, hE2, hE3, hE4⟩
    exact two_slot_weighted_sparse w base0 (R 2) (R 5) (w (R 3)) (w (R 0))
      (by decide) (by decide) (by decide) hm0 (hw _) (hw _) hrpos
      (by linarith only [hc0]) h0 hE1 hE2 hE3 hE4
  · have h5 : 50 * (1 / 2 - mass w base5) *
        (w (R 2) * w (R 1) + w (R 5) * w (R 4)) ≤ w (R 2) + w (R 5) := by
      nlinarith only [hp, lt_of_not_ge h0]
    rcases base5_weighted_energies w with ⟨hE1, hE2, hE3, hE4⟩
    exact two_slot_weighted_sparse w base5 (R 2) (R 5) (w (R 1)) (w (R 4))
      (by decide) (by decide) (by decide) hm5 (hw _) (hw _) hrpos
      (by linarith only [hc5]) h5 hE1 hE2 hE3 hE4

end MathFleetVegaStructure

namespace MathFleetVegaDegree34

def outside (i : V) : ℤ := if i = 0 ∨ i = 5 then 0 else 1

def symInt (c : V → V → V → ℤ) (i j k : V) : ℤ :=
  c i j k + c i k j + c j i k + c j k i + c k i j + c k j i

def stabilityCorrected (i j k : V) : ℤ :=
  corrected i j k - 1206576 * outside i -
    1206576 * diff i * diff j * outside k

def newW8 (i : V) : ℤ := 1631 * W8 i - 3675
def newW9 (i : V) : ℤ := 1631 * W9 i - 3675
def newW10 (i : V) : ℤ := 1631 * W10 i - 3150
def newW11 (i : V) : ℤ := 1631 * W11 i - 3675
def newW12 (i : V) : ℤ := 1631 * W12 i - 3675
def newW13 (i : V) : ℤ := 1631 * W13 i - 3150

def newW (i j : V) : ℤ :=
  match i.val with
  | 8 => newW8 j
  | 9 => newW9 j
  | 10 => newW10 j
  | 11 => newW11 j
  | 12 => newW12 j
  | 13 => newW13 j
  | _ => 0

def newA (i : V) : ℤ := 537516 + if i = 0 then 274008 else 0
def newB (i : V) : ℤ := 537516 + if i = 5 then 274008 else 0
def newR (i : V) : ℤ := newW10 i + newW13 i

def newTensor (i j k : V) : ℤ :=
  225792000000 * newR i -
    newA i * (newW10 j * newW11 k + newW13 j * newW8 k) -
    newB i * (newW10 j * newW9 k + newW13 j * newW12 k)

def perturbTensor (i j k : V) : ℤ :=
  newTensor i j k - 4096000000 * tensor i j k + 237081600000000

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem stability_sym_nonneg : ∀ i j k : V, 0 ≤ symInt stabilityCorrected i j k := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem perturb_sym_nonneg : ∀ i j k : V, 0 ≤ symInt perturbTensor i j k := by
  decide

theorem outside_nonneg : ∀ i : V, 0 ≤ outside i := by decide

theorem ell_points_lower : ∀ i : V,
    (if i = 0 then (1778112 : ℤ) else 0) +
      (if i = 5 then (1778112 : ℤ) else 0) ≤ ell i := by decide

theorem cubic_int_nonneg_of_sym (c : V → V → V → ℤ) (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hc : ∀ i j k, 0 ≤ symInt c i j k) :
    0 ≤ cubic (fun i j k => (c i j k : ℝ)) p := by
  have hs : 0 ≤ cubic (fun i j k => (symInt c i j k : ℝ)) p := by
    refine cubic_nonneg _ _ ?_ hp
    intro i j k
    exact_mod_cast hc i j k
  have heq : (fun i j k => (symInt c i j k : ℝ)) =
      symReal (fun i j k => (c i j k : ℝ)) := by
    funext i j k
    simp only [symInt, symReal, Int.cast_add]
  rw [heq, cubic_sym] at hs
  linarith

theorem cubic_scale {ι : Type*} [Fintype ι]
    (c : ι → ι → ι → ℝ) (p : ι → ℝ) (a : ℝ) :
    cubic (fun i j k => a * c i j k) p = a * cubic c p := by
  unfold cubic
  simp only [mul_assoc, ← Finset.mul_sum]

theorem cubic_constant {ι : Type*} [Fintype ι] (p : ι → ℝ) (a : ℝ) :
    cubic (fun _ _ _ => a) p = a * (∑ i, p i) ^ 3 := by
  have h := cubic_separable (fun _ : ι => a) (fun _ => 1) (fun _ => 1) p
  simp only [mul_one, one_mul] at h
  rw [← Finset.mul_sum] at h
  rw [h]
  ring

theorem linear_outside (p : V → ℝ) :
    linear p outside = (∑ i, p i) - p 0 - p 5 := by
  calc
    linear p outside =
        ∑ i, ((1 : ℝ) - (if i = 0 then 1 else 0) -
          (if i = 5 then 1 else 0)) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h0 : i = 0
      · subst i
        norm_num [outside, Fin.ext_iff]
      · by_cases h5 : i = 5
        · subst i
          norm_num [outside, Fin.ext_iff]
        · norm_num [outside, h0, h5]
    _ = (∑ i, p i) - p 0 - p 5 := by
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem linear_diff (p : V → ℝ) :
    linear p diff = p 0 - p 5 := by
  calc
    linear p diff =
        ∑ i, ((if i = 0 then (1 : ℝ) else 0) -
          (if i = 5 then (1 : ℝ) else 0)) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h0 : i = 0 <;> by_cases h5 : i = 5 <;> norm_num [diff, h0, h5]
    _ = p 0 - p 5 := by
      simp [sub_mul, Finset.sum_sub_distrib, ite_mul]

theorem linear_ell_lower (p : V → ℝ) (hp : ∀ i, 0 ≤ p i) :
    1778112 * (p 0 + p 5) ≤ linear p ell := by
  have hle : (∑ i, ((if i = 0 then (1778112 : ℝ) else 0) +
      (if i = 5 then (1778112 : ℝ) else 0)) * p i) ≤ linear p ell := by
    unfold linear
    apply Finset.sum_le_sum
    intro i hi
    apply mul_le_mul_of_nonneg_right _ (hp i)
    exact_mod_cast ell_points_lower i
  simpa [add_mul, Finset.sum_add_distrib, ite_mul, mul_add] using hle

theorem tensor_cubic_stability (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    1206576 * (1 - p 0 - p 5) +
      1778112 * (p 0 + p 5) * (p 0 - p 5) ^ 2 ≤
        cubic (fun i j k => (tensor i j k : ℝ)) p := by
  have hc := cubic_int_nonneg_of_sym stabilityCorrected p hp stability_sym_nonneg
  have ht : 0 ≤ linear p outside := by
    unfold linear
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (by exact_mod_cast outside_nonneg i) (hp i)
  rw [linear_outside, hsum] at ht
  have hell := linear_ell_lower p hp
  have hellprod := mul_le_mul_of_nonneg_left hell (sq_nonneg (p 0 - p 5))
  have hextra := mul_nonneg (sq_nonneg (p 0 - p 5)) ht
  have hfun : (fun i j k => (stabilityCorrected i j k : ℝ)) =
      fun i j k => (tensor i j k : ℝ) -
        (diff i : ℝ) * (diff j : ℝ) * (ell k : ℝ) -
        ((1206576 : ℝ) * (outside i : ℝ)) * 1 * 1 -
        (diff i : ℝ) * (diff j : ℝ) * ((1206576 : ℝ) * (outside k : ℝ)) := by
    funext i j k
    simp only [stabilityCorrected, corrected]
    push_cast
    ring
  have hscale : (∑ i, ((1206576 : ℝ) * (outside i : ℝ)) * p i) =
      1206576 * linear p outside := by
    unfold linear
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hdecomp : cubic (fun i j k => (stabilityCorrected i j k : ℝ)) p =
      cubic (fun i j k => (tensor i j k : ℝ)) p -
        (linear p diff) ^ 2 * linear p ell -
        1206576 * linear p outside * (∑ i, p i) ^ 2 -
        (linear p diff) ^ 2 * (1206576 * linear p outside) := by
    rw [hfun]
    simp only [cubic_sub, cubic_separable, one_mul]
    rw [hscale]
    unfold linear
    ring
  rw [linear_diff, linear_outside, hsum] at hdecomp
  nlinarith only [hc, hdecomp, hellprod, hextra]

theorem perturbed_tensor_lower (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    4096000000 * cubic (fun i j k => (tensor i j k : ℝ)) p -
      237081600000000 ≤ cubic (fun i j k => (newTensor i j k : ℝ)) p := by
  have h := cubic_int_nonneg_of_sym perturbTensor p hp perturb_sym_nonneg
  have hfun : (fun i j k => (perturbTensor i j k : ℝ)) =
      fun i j k => ((newTensor i j k : ℝ) -
        (4096000000 : ℝ) * (tensor i j k : ℝ)) + 237081600000000 := by
    funext i j k
    simp only [perturbTensor]
    push_cast
    ring
  rw [hfun, cubic_add, cubic_sub, cubic_scale, cubic_constant, hsum] at h
  norm_num at h
  linarith

noncomputable def newWeight (p : V → ℝ) (i : V) : ℝ :=
  (∑ j, (newW i j : ℝ) * p j) / 1680000

noncomputable def newDegree0 (p : V → ℝ) : ℝ :=
  13601 / 40000 - (1631 / 20000) * p 0
noncomputable def newDegree5 (p : V → ℝ) : ℝ :=
  13601 / 40000 - (1631 / 20000) * p 5

end MathFleetVegaDegree34

namespace MathFleetVegaDegree34

theorem linear_newR (p : V → ℝ) :
    linear p newR = linear p newW10 + linear p newW13 := by
  simp only [linear, newR, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem linear_newA (p : V → ℝ) :
    linear p newA = 537516 * (∑ i, p i) + 274008 * p 0 := by
  calc
    linear p newA = ∑ i, ((537516 : ℝ) + if i = 0 then 274008 else 0) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = 0 <;> norm_num [newA, h]
    _ = 537516 * (∑ i, p i) + 274008 * p 0 := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      simp [ite_mul]

theorem linear_newB (p : V → ℝ) :
    linear p newB = 537516 * (∑ i, p i) + 274008 * p 5 := by
  calc
    linear p newB = ∑ i, ((537516 : ℝ) + if i = 5 then 274008 else 0) * p i := by
      unfold linear
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i = 5 <;> norm_num [newB, h]
    _ = 537516 * (∑ i, p i) + 274008 * p 5 := by
      simp only [add_mul, Finset.sum_add_distrib]
      rw [← Finset.mul_sum]
      simp [ite_mul]

theorem new_tensor_expansion (p : V → ℝ) :
    cubic (fun i j k => (newTensor i j k : ℝ)) p =
      225792000000 * linear p newR * (∑ i, p i) ^ 2 -
      linear p newA * (linear p newW10 * linear p newW11 + linear p newW13 * linear p newW8) -
      linear p newB * (linear p newW10 * linear p newW9 + linear p newW13 * linear p newW12) := by
  have heq : (fun i j k => (newTensor i j k : ℝ)) =
      fun i j k =>
        ((225792000000 : ℝ) * (newR i : ℝ)) * 1 * 1 -
        (newA i : ℝ) * (newW10 j : ℝ) * (newW11 k : ℝ) -
        (newA i : ℝ) * (newW13 j : ℝ) * (newW8 k : ℝ) -
        (newB i : ℝ) * (newW10 j : ℝ) * (newW9 k : ℝ) -
        (newB i : ℝ) * (newW13 j : ℝ) * (newW12 k : ℝ) := by
    funext i j k
    simp only [newTensor]
    push_cast
    ring
  unfold linear
  rw [heq]
  simp only [cubic_sub, cubic_separable, one_mul]
  have hscale : (∑ i, ((225792000000 : ℝ) * (newR i : ℝ)) * p i) =
      225792000000 * (∑ i, (newR i : ℝ) * p i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [hscale]
  ring

theorem new_tensor_weight_identity (p : V → ℝ) (hsum : (∑ i, p i) = 1) :
    cubic (fun i j k => (newTensor i j k : ℝ)) p =
      1680000 ^ 3 * (
        (2 / 25) * (newWeight p 10 + newWeight p 13) -
        (1 - 2 * newDegree0 p) * (newWeight p 10 * newWeight p 11 + newWeight p 13 * newWeight p 8) -
        (1 - 2 * newDegree5 p) * (newWeight p 10 * newWeight p 9 + newWeight p 13 * newWeight p 12)) := by
  have h8 : linear p newW8 = 1680000 * newWeight p 8 := by
    change (∑ j, (newW8 j : ℝ) * p j) = 1680000 * ((∑ j, (newW8 j : ℝ) * p j) / 1680000)
    ring
  have h9 : linear p newW9 = 1680000 * newWeight p 9 := by
    change (∑ j, (newW9 j : ℝ) * p j) = 1680000 * ((∑ j, (newW9 j : ℝ) * p j) / 1680000)
    ring
  have h10 : linear p newW10 = 1680000 * newWeight p 10 := by
    change (∑ j, (newW10 j : ℝ) * p j) = 1680000 * ((∑ j, (newW10 j : ℝ) * p j) / 1680000)
    ring
  have h11 : linear p newW11 = 1680000 * newWeight p 11 := by
    change (∑ j, (newW11 j : ℝ) * p j) = 1680000 * ((∑ j, (newW11 j : ℝ) * p j) / 1680000)
    ring
  have h12 : linear p newW12 = 1680000 * newWeight p 12 := by
    change (∑ j, (newW12 j : ℝ) * p j) = 1680000 * ((∑ j, (newW12 j : ℝ) * p j) / 1680000)
    ring
  have h13 : linear p newW13 = 1680000 * newWeight p 13 := by
    change (∑ j, (newW13 j : ℝ) * p j) = 1680000 * ((∑ j, (newW13 j : ℝ) * p j) / 1680000)
    ring
  rw [new_tensor_expansion, linear_newR, linear_newA, linear_newB]
  simp only [hsum, h8, h9, h10, h11, h12, h13]
  unfold newDegree0 newDegree5
  ring

end MathFleetVegaDegree34

namespace MathFleetVegaDegree34

noncomputable def gap34 (p : V → ℝ) : ℝ :=
  (2 / 25) * (weight p 10 + weight p 13) -
    (1 - 2 * degree0 p) * (weight p 10 * weight p 11 + weight p 13 * weight p 8) -
    (1 - 2 * degree5 p) * (weight p 10 * weight p 9 + weight p 13 * weight p 12)

noncomputable def gapNew (p : V → ℝ) : ℝ :=
  (2 / 25) * (newWeight p 10 + newWeight p 13) -
    (1 - 2 * newDegree0 p) * (newWeight p 10 * newWeight p 11 + newWeight p 13 * newWeight p 8) -
    (1 - 2 * newDegree5 p) * (newWeight p 10 * newWeight p 9 + newWeight p 13 * newWeight p 12)

theorem gap34_stability (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    (114 / 109375) * (1 - p 0 - p 5) +
      (24 / 15625) * (p 0 + p 5) * (p 0 - p 5) ^ 2 ≤ gap34 p := by
  have h := tensor_cubic_stability p hp hsum
  rw [tensor_weight_identity p hsum] at h
  change 1206576 * (1 - p 0 - p 5) +
    1778112 * (p 0 + p 5) * (p 0 - p 5) ^ 2 ≤ 1050 ^ 3 * gap34 p at h
  norm_num at h
  nlinarith only [h]

theorem gap_new_lower (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1) :
    gap34 p - 1 / 20000 ≤ gapNew p := by
  have h := perturbed_tensor_lower p hp hsum
  rw [tensor_weight_identity p hsum, new_tensor_weight_identity p hsum] at h
  change 4096000000 * (1050 ^ 3 * gap34 p) - 237081600000000 ≤
    1680000 ^ 3 * gapNew p at h
  norm_num at h
  nlinarith only [h]

theorem gap_new_negative_region (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (hneg : gapNew p < 0) :
    1 - p 0 - p 5 ≤ 1 / 20 ∧
      -(1 : ℝ) / 5 ≤ p 0 - p 5 ∧ p 0 - p 5 ≤ 1 / 5 := by
  have h0 := gap34_stability p hp hsum
  have hn := gap_new_lower p hp hsum
  have ht : 0 ≤ 1 - p 0 - p 5 := by
    have h : 0 ≤ linear p outside := by
      unfold linear
      apply Finset.sum_nonneg
      intro i hi
      exact mul_nonneg (by exact_mod_cast outside_nonneg i) (hp i)
    rwa [linear_outside, hsum] at h
  have hq : 0 ≤ p 0 + p 5 := add_nonneg (hp 0) (hp 5)
  have hsq := sq_nonneg (p 0 - p 5)
  have hprod := mul_nonneg hq hsq
  have htmax : 1 - p 0 - p 5 ≤ 1 / 20 := by
    nlinarith only [h0, hn, hneg, hprod]
  have hqmin : (19 : ℝ) / 20 ≤ p 0 + p 5 := by linarith
  have hprodmin := mul_le_mul_of_nonneg_right hqmin hsq
  have hsmax : (p 0 - p 5) ^ 2 ≤ (1 : ℝ) / 25 := by
    nlinarith only [h0, hn, hneg, ht, hprodmin]
  refine ⟨htmax, ?_, ?_⟩
  · nlinarith only [hsmax, sq_nonneg (p 0 - p 5 + 1 / 5)]
  · nlinarith only [hsmax, sq_nonneg (p 0 - p 5 - 1 / 5)]

end MathFleetVegaDegree34


namespace MathFleetVegaDegree34

def regularA (i : V) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 1
  | 6 => 3
  | 7 => 3
  | 8 => 7
  | 9 => 7
  | 10 => 6
  | 11 => 7
  | 12 => 7
  | 13 => 6
  | 14 => 1
  | _ => 1

def equalityA (i : V) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 1
  | 3 => 1
  | 4 => 3
  | 5 => 1
  | 6 => 3
  | 7 => 3
  | 8 => 5
  | 9 => 5
  | 10 => 6
  | 11 => 5
  | 12 => 5
  | 13 => 6
  | 14 => 1
  | _ => 1

def coreSlope (i : V) : ℤ :=
  match i.val with
  | 0 => -2
  | 1 => 0
  | 2 => 1
  | 3 => -1
  | 4 => 0
  | 5 => 2
  | 6 => 0
  | 7 => 0
  | 8 => -1
  | 9 => 1
  | 10 => 0
  | 11 => -1
  | 12 => 1
  | 13 => 0
  | 14 => 0
  | _ => 0

def coreDev (i : V) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 1
  | 10 => 0
  | 11 => 1
  | 12 => 1
  | 13 => 0
  | 14 => 2
  | _ => 2

def coreOffset (i : V) : ℤ :=
  match i.val with
  | 0 => 4
  | 1 => 3
  | 2 => 20
  | 3 => 20
  | 4 => 3
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 20
  | 9 => 20
  | 10 => 5
  | 11 => 20
  | 12 => 20
  | 13 => 5
  | 14 => 42
  | _ => 42

def faceBase (i : V) : ℤ :=
  match i.val with
  | 0 => 1
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 1
  | 6 => 3
  | 7 => 3
  | 8 => 5
  | 9 => 5
  | 10 => 4
  | 11 => 5
  | 12 => 5
  | 13 => 4
  | 14 => 1
  | _ => 1

def faceHub (i : V) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => -2
  | 9 => 2
  | 10 => -2
  | 11 => 2
  | 12 => -2
  | 13 => 2
  | 14 => -4
  | _ => 4

def faceSlope0 (i : V) : ℤ :=
  match i.val with
  | 0 => -4
  | 1 => 0
  | 2 => 0
  | 3 => -4
  | 4 => 0
  | 5 => 4
  | 6 => 0
  | 7 => 0
  | 8 => -2
  | 9 => 2
  | 10 => 2
  | 11 => -2
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | _ => 0

def faceSlope5 (i : V) : ℤ :=
  match i.val with
  | 0 => 4
  | 1 => 0
  | 2 => -4
  | 3 => 0
  | 4 => 0
  | 5 => -4
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => -2
  | 10 => 2
  | 11 => 2
  | 12 => -2
  | 13 => 2
  | 14 => 0
  | _ => 0

def faceDev0 (i : V) : ℤ :=
  match i.val with
  | 0 => 4
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 2
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 1
  | 13 => 2
  | 14 => 0
  | _ => 0

def faceOffset0 (i : V) : ℤ :=
  match i.val with
  | 0 => 35
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 17
  | 6 => 3
  | 7 => 3
  | 8 => 15
  | 9 => 10
  | 10 => 14
  | 11 => 15
  | 12 => 10
  | 13 => 14
  | 14 => 17
  | _ => 17

def globalSlope (i : V) : ℤ :=
  match i.val with
  | 0 => 65
  | 1 => 9
  | 2 => 9
  | 3 => 9
  | 4 => 9
  | 5 => 65
  | 6 => 9
  | 7 => 9
  | 8 => 21
  | 9 => 21
  | 10 => 18
  | 11 => 21
  | 12 => 21
  | 13 => 18
  | 14 => 65
  | _ => 65

def faceDev5 (i : V) : ℤ :=
  match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 4
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 0
  | _ => 0

def faceOffset5 (i : V) : ℤ :=
  match i.val with
  | 0 => 17
  | 1 => 3
  | 2 => 3
  | 3 => 3
  | 4 => 3
  | 5 => 35
  | 6 => 3
  | 7 => 3
  | 8 => 10
  | 9 => 15
  | 10 => 14
  | 11 => 10
  | 12 => 15
  | 13 => 14
  | 14 => 17
  | _ => 17

def fullW0 (i : V) : ℤ :=
  match i.val with
  | 0 => -63
  | 1 => 21
  | 2 => 21
  | 3 => -7
  | 4 => 21
  | 5 => 105
  | 6 => 21
  | 7 => 21
  | 8 => 9
  | 9 => 21
  | 10 => 21
  | 11 => 9
  | 12 => 21
  | 13 => 21
  | 14 => 21
  | _ => 21

def fullW1 (i : V) : ℤ :=
  match i.val with
  | 0 => 63
  | 1 => 35
  | 2 => 63
  | 3 => 63
  | 4 => 35
  | 5 => 63
  | 6 => 35
  | 7 => 63
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW2 (i : V) : ℤ :=
  match i.val with
  | 0 => 63
  | 1 => 63
  | 2 => 35
  | 3 => 63
  | 4 => 63
  | 5 => -21
  | 6 => 63
  | 7 => 35
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW3 (i : V) : ℤ :=
  match i.val with
  | 0 => -21
  | 1 => 63
  | 2 => 63
  | 3 => 35
  | 4 => 63
  | 5 => 63
  | 6 => 35
  | 7 => 63
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW4 (i : V) : ℤ :=
  match i.val with
  | 0 => 63
  | 1 => 35
  | 2 => 63
  | 3 => 63
  | 4 => 35
  | 5 => 63
  | 6 => 63
  | 7 => 35
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW5 (i : V) : ℤ :=
  match i.val with
  | 0 => 105
  | 1 => 21
  | 2 => -7
  | 3 => 21
  | 4 => 21
  | 5 => -63
  | 6 => 21
  | 7 => 21
  | 8 => 21
  | 9 => 9
  | 10 => 21
  | 11 => 21
  | 12 => 9
  | 13 => 21
  | 14 => 21
  | _ => 21

def fullW6 (i : V) : ℤ :=
  match i.val with
  | 0 => 63
  | 1 => 35
  | 2 => 63
  | 3 => 35
  | 4 => 63
  | 5 => 63
  | 6 => 35
  | 7 => 63
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW7 (i : V) : ℤ :=
  match i.val with
  | 0 => 63
  | 1 => 63
  | 2 => 35
  | 3 => 63
  | 4 => 35
  | 5 => 63
  | 6 => 63
  | 7 => 35
  | 8 => 51
  | 9 => 51
  | 10 => 49
  | 11 => 51
  | 12 => 51
  | 13 => 49
  | 14 => 63
  | _ => 63

def fullW14 (i : V) : ℤ :=
  match i.val with
  | 0 => 21
  | 1 => 21
  | 2 => 21
  | 3 => 21
  | 4 => 21
  | 5 => 21
  | 6 => 21
  | 7 => 21
  | 8 => 9
  | 9 => 21
  | 10 => 7
  | 11 => 21
  | 12 => 9
  | 13 => 21
  | 14 => -63
  | _ => 105

def fullW15 (i : V) : ℤ :=
  match i.val with
  | 0 => 21
  | 1 => 21
  | 2 => 21
  | 3 => 21
  | 4 => 21
  | 5 => 21
  | 6 => 21
  | 7 => 21
  | 8 => 21
  | 9 => 9
  | 10 => 21
  | 11 => 9
  | 12 => 21
  | 13 => 7
  | 14 => 105
  | _ => -63

def fullW (i j : V) : ℤ :=
  match i.val with
  | 0 => fullW0 j
  | 1 => fullW1 j
  | 2 => fullW2 j
  | 3 => fullW3 j
  | 4 => fullW4 j
  | 5 => fullW5 j
  | 6 => fullW6 j
  | 7 => fullW7 j
  | 8 => W8 j
  | 9 => W9 j
  | 10 => W10 j
  | 11 => W11 j
  | 12 => W12 j
  | 13 => W13 j
  | 14 => fullW14 j
  | _ => fullW15 j

def fullNewW (i j : V) : ℤ := 1631 * fullW i j - 525 * regularA i

noncomputable def fullWeight (p : V → ℝ) (i : V) : ℝ :=
  (∑ j, (fullNewW i j : ℝ) * p j) / 1680000

def point (k i : V) : ℤ := if i = k then 1 else 0
def hubDiff (i : V) : ℤ := point 14 i - point 15 i
def outsideFace0 (i : V) : ℤ := if i = 0 ∨ i = 14 ∨ i = 15 then 0 else 1
def outsideFace5 (i : V) : ℤ := if i = 5 ∨ i = 14 ∨ i = 15 then 0 else 1

noncomputable def coreFinCap (r : ℝ) (i : V) : ℝ :=
  (200 * (equalityA i : ℝ) + (coreOffset i : ℝ) + 400 * (coreSlope i : ℝ) * r) / 10000

noncomputable def capacityFin0 (s h : ℝ) (i : V) : ℝ :=
  (200 * (faceBase i : ℝ) + (faceOffset0 i : ℝ) +
    200 * (faceSlope0 i : ℝ) * s + 200 * (faceHub i : ℝ) * h) / 10000

noncomputable def capacityFin5 (s h : ℝ) (i : V) : ℝ :=
  (200 * (faceBase i : ℝ) + (faceOffset5 i : ℝ) +
    200 * (faceSlope5 i : ℝ) * s + 200 * (faceHub i : ℝ) * h) / 10000

theorem full_weight_8 (p : V → ℝ) : fullWeight p 8 = newWeight p 8 := by rfl

theorem full_weight_9 (p : V → ℝ) : fullWeight p 9 = newWeight p 9 := by rfl

theorem full_weight_10 (p : V → ℝ) : fullWeight p 10 = newWeight p 10 := by rfl

theorem full_weight_11 (p : V → ℝ) : fullWeight p 11 = newWeight p 11 := by rfl

theorem full_weight_12 (p : V → ℝ) : fullWeight p 12 = newWeight p 12 := by rfl

theorem full_weight_13 (p : V → ℝ) : fullWeight p 13 = newWeight p 13 := by rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem full_core_coefficient : ∀ i j : V, fullNewW i j ≤
    (34251 * equalityA i - 525 * regularA i) +
      (68502 * coreSlope i) * diff j + (68502 * coreDev i) * outside j := by decide

theorem core_offset_bound : ∀ i : V,
    5208 * |coreSlope i| + 68502 * coreDev i ≤
      20 * (168 * coreOffset i - 651 * equalityA i + 525 * regularA i) := by decide

theorem core_dev_nonneg : ∀ i : V, 0 ≤ coreDev i := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem full_face0_coefficient : ∀ i j : V, fullNewW i j ≤
    33600 * (faceBase i + faceSlope0 i * point 0 j +
      faceHub i * hubDiff j + faceDev0 i * outsideFace0 j) +
      42 * globalSlope i := by decide

theorem face0_offset_bound : ∀ i : V,
    1575 * faceDev0 i + 84 * globalSlope i ≤ 336 * faceOffset0 i := by decide

theorem face0_dev_nonneg : ∀ i : V, 0 ≤ faceDev0 i := by decide

theorem capacity0_coefficient : ∀ i : V,
    89600 * outsideFace0 i - 2100 ≤ 2 * newR i - newA i := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem full_face5_coefficient : ∀ i j : V, fullNewW i j ≤
    33600 * (faceBase i + faceSlope5 i * point 5 j +
      faceHub i * hubDiff j + faceDev5 i * outsideFace5 j) +
      42 * globalSlope i := by decide

theorem face5_offset_bound : ∀ i : V,
    1575 * faceDev5 i + 84 * globalSlope i ≤ 336 * faceOffset5 i := by decide

theorem face5_dev_nonneg : ∀ i : V, 0 ≤ faceDev5 i := by decide

theorem capacity5_coefficient : ∀ i : V,
    89600 * outsideFace5 i - 2100 ≤ 2 * newR i - newB i := by decide

theorem linInt_add (p : V → ℝ) (c d : V → ℤ) :
    linear p (fun i => c i + d i) = linear p c + linear p d := by
  simp only [linear, Int.cast_add, add_mul, Finset.sum_add_distrib]

theorem linInt_sub (p : V → ℝ) (c d : V → ℤ) :
    linear p (fun i => c i - d i) = linear p c - linear p d := by
  simp only [linear, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]

theorem linInt_scale (p : V → ℝ) (c : V → ℤ) (a : ℤ) :
    linear p (fun i => a * c i) = (a : ℝ) * linear p c := by
  simp only [linear, Int.cast_mul, mul_assoc, ← Finset.mul_sum]

theorem linInt_const (p : V → ℝ) (a : ℤ) :
    linear p (fun _ => a) = (a : ℝ) * (∑ i, p i) := by
  simp only [linear, ← Finset.mul_sum]

theorem linInt_mono (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (c d : V → ℤ) (hcd : ∀ i, c i ≤ d i) : linear p c ≤ linear p d := by
  unfold linear
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcd i) (hp i)

theorem linear_point (p : V → ℝ) (k : V) : linear p (point k) = p k := by
  simp [linear, point, ite_mul]

theorem linear_hubDiff (p : V → ℝ) : linear p hubDiff = p 14 - p 15 := by
  unfold hubDiff
  rw [linInt_sub, linear_point, linear_point]

theorem linear_outsideFace0 (p : V → ℝ) :
    linear p outsideFace0 = (∑ i, p i) - p 0 - p 14 - p 15 := by
  have heq : outsideFace0 = fun i => ((1 : ℤ) - point 0 i - point 14 i) - point 15 i := by
    funext i
    have h : ∀ i : V, outsideFace0 i = ((1 : ℤ) - point 0 i - point 14 i) - point 15 i := by decide
    exact h i
  rw [heq, linInt_sub, linInt_sub, linInt_sub, linInt_const,
    linear_point, linear_point, linear_point]
  norm_num

theorem linear_outsideFace5 (p : V → ℝ) :
    linear p outsideFace5 = (∑ i, p i) - p 5 - p 14 - p 15 := by
  have heq : outsideFace5 = fun i => ((1 : ℤ) - point 5 i - point 14 i) - point 15 i := by
    funext i
    have h : ∀ i : V, outsideFace5 i = ((1 : ℤ) - point 5 i - point 14 i) - point 15 i := by decide
    exact h i
  rw [heq, linInt_sub, linInt_sub, linInt_sub, linInt_const,
    linear_point, linear_point, linear_point]
  norm_num

theorem full_weight_numerator (p : V → ℝ) (i : V) :
    1680000 * fullWeight p i = linear p (fullNewW i) := by
  unfold fullWeight linear
  ring

theorem full_weight_core_upper (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1) (i : V) :
    1680000 * fullWeight p i ≤
      34251 * (equalityA i : ℝ) - 525 * (regularA i : ℝ) +
        68502 * (coreSlope i : ℝ) * (p 0 - p 5) +
        68502 * (coreDev i : ℝ) * (1 - p 0 - p 5) := by
  have h := linInt_mono p hp (fullNewW i)
    (fun j => (34251 * equalityA i - 525 * regularA i) +
      (68502 * coreSlope i) * diff j + (68502 * coreDev i) * outside j)
    (full_core_coefficient i)
  simp only [linInt_add, linInt_scale, linInt_const,
    linear_diff, linear_outside, hsum] at h
  rw [← full_weight_numerator] at h
  push_cast at h
  simpa only [mul_one] using h

theorem full_weight_core_cap (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1)
    (ht : 1 - p 0 - p 5 ≤ 1 / 20)
    (hrmin : -(1 : ℝ) / 5 ≤ p 0 - p 5)
    (hrmax : p 0 - p 5 ≤ 1 / 5) (i : V) :
    fullWeight p i ≤ coreFinCap (p 0 - p 5) i := by
  have hnum := full_weight_core_upper p hp hsum i
  have hdev : (0 : ℝ) ≤ coreDev i := by exact_mod_cast core_dev_nonneg i
  have htm := mul_le_mul_of_nonneg_left ht hdev
  have habsr : |p 0 - p 5| ≤ (1 : ℝ) / 5 := abs_le.mpr ⟨by linarith only [hrmin], hrmax⟩
  have hsr : (coreSlope i : ℝ) * (p 0 - p 5) ≤ |(coreSlope i : ℝ)| / 5 := by
    calc
      _ ≤ |(coreSlope i : ℝ) * (p 0 - p 5)| := le_abs_self _
      _ = |(coreSlope i : ℝ)| * |p 0 - p 5| := abs_mul _ _
      _ ≤ |(coreSlope i : ℝ)| * (1 / 5) :=
        mul_le_mul_of_nonneg_left habsr (abs_nonneg _)
      _ = _ := by ring
  have hoff : 5208 * |(coreSlope i : ℝ)| + 68502 * (coreDev i : ℝ) ≤
      20 * (168 * (coreOffset i : ℝ) - 651 * (equalityA i : ℝ) + 525 * (regularA i : ℝ)) := by
    exact_mod_cast core_offset_bound i
  unfold coreFinCap
  nlinarith only [hnum, htm, hsr, hoff]

theorem full_weight_capacity0_upper (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1) (i : V) :
    1680000 * fullWeight p i ≤
      33600 * ((faceBase i : ℝ) + (faceSlope0 i : ℝ) * p 0 +
        (faceHub i : ℝ) * (p 14 - p 15) +
        (faceDev0 i : ℝ) * (1 - p 0 - p 14 - p 15)) +
          42 * (globalSlope i : ℝ) := by
  have h := linInt_mono p hp (fullNewW i)
    (fun j => 33600 * (faceBase i + faceSlope0 i * point 0 j +
      faceHub i * hubDiff j + faceDev0 i * outsideFace0 j) + 42 * globalSlope i)
    (full_face0_coefficient i)
  simp only [linInt_add, linInt_scale, linInt_const,
    linear_point, linear_hubDiff, linear_outsideFace0, hsum] at h
  rw [← full_weight_numerator] at h
  push_cast at h
  simpa only [mul_one] using h

theorem full_weight_capacity0_cap (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1)
    (ht : 1 - p 0 - p 14 - p 15 ≤ 3 / 128) (i : V) :
    fullWeight p i ≤ capacityFin0 (p 0) (p 14 - p 15) i := by
  have hnum := full_weight_capacity0_upper p hp hsum i
  have hdev : (0 : ℝ) ≤ faceDev0 i := by exact_mod_cast face0_dev_nonneg i
  have htm := mul_le_mul_of_nonneg_left ht hdev
  have hoff : 1575 * (faceDev0 i : ℝ) + 84 * (globalSlope i : ℝ) ≤
      336 * (faceOffset0 i : ℝ) := by exact_mod_cast face0_offset_bound i
  unfold capacityFin0
  nlinarith only [hnum, htm, hoff]

theorem full_weight_capacity5_upper (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1) (i : V) :
    1680000 * fullWeight p i ≤
      33600 * ((faceBase i : ℝ) + (faceSlope5 i : ℝ) * p 5 +
        (faceHub i : ℝ) * (p 14 - p 15) +
        (faceDev5 i : ℝ) * (1 - p 5 - p 14 - p 15)) +
          42 * (globalSlope i : ℝ) := by
  have h := linInt_mono p hp (fullNewW i)
    (fun j => 33600 * (faceBase i + faceSlope5 i * point 5 j +
      faceHub i * hubDiff j + faceDev5 i * outsideFace5 j) + 42 * globalSlope i)
    (full_face5_coefficient i)
  simp only [linInt_add, linInt_scale, linInt_const,
    linear_point, linear_hubDiff, linear_outsideFace5, hsum] at h
  rw [← full_weight_numerator] at h
  push_cast at h
  simpa only [mul_one] using h

theorem full_weight_capacity5_cap (p : V → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hsum : (∑ i, p i) = 1)
    (ht : 1 - p 5 - p 14 - p 15 ≤ 3 / 128) (i : V) :
    fullWeight p i ≤ capacityFin5 (p 5) (p 14 - p 15) i := by
  have hnum := full_weight_capacity5_upper p hp hsum i
  have hdev : (0 : ℝ) ≤ faceDev5 i := by exact_mod_cast face5_dev_nonneg i
  have htm := mul_le_mul_of_nonneg_left ht hdev
  have hoff : 1575 * (faceDev5 i : ℝ) + 84 * (globalSlope i : ℝ) ≤
      336 * (faceOffset5 i : ℝ) := by exact_mod_cast face5_offset_bound i
  unfold capacityFin5
  nlinarith only [hnum, htm, hoff]

theorem linear_newR_weight (p : V → ℝ) :
    linear p newR = 1680000 * (newWeight p 10 + newWeight p 13) := by
  rw [linear_newR]
  change (∑ j, (newW10 j : ℝ) * p j) + (∑ j, (newW13 j : ℝ) * p j) =
    1680000 * ((∑ j, (newW10 j : ℝ) * p j) / 1680000 +
      (∑ j, (newW13 j : ℝ) * p j) / 1680000)
  ring

theorem linear_newA_degree (p : V → ℝ) (hsum : (∑ i, p i) = 1) :
    linear p newA = 1680000 * (1 - 2 * newDegree0 p) := by
  rw [linear_newA, hsum]
  unfold newDegree0
  ring

theorem capacity_failure0_region (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (hcap : newWeight p 10 + newWeight p 13 < 1 / 2 - newDegree0 p) :
    1 - p 0 - p 14 - p 15 ≤ 3 / 128 := by
  have h := linInt_mono p hp
    (fun i => 89600 * outsideFace0 i - 2100)
    (fun i => 2 * newR i - newA i) capacity0_coefficient
  simp only [linInt_sub, linInt_scale, linInt_const,
    linear_outsideFace0, hsum] at h
  rw [linear_newR_weight, linear_newA_degree p hsum] at h
  norm_num at h
  nlinarith only [h, hcap]

theorem linear_newB_degree (p : V → ℝ) (hsum : (∑ i, p i) = 1) :
    linear p newB = 1680000 * (1 - 2 * newDegree5 p) := by
  rw [linear_newB, hsum]
  unfold newDegree5
  ring

theorem capacity_failure5_region (p : V → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hsum : (∑ i, p i) = 1)
    (hcap : newWeight p 10 + newWeight p 13 < 1 / 2 - newDegree5 p) :
    1 - p 5 - p 14 - p 15 ≤ 3 / 128 := by
  have h := linInt_mono p hp
    (fun i => 89600 * outsideFace5 i - 2100)
    (fun i => 2 * newR i - newB i) capacity5_coefficient
  simp only [linInt_sub, linInt_scale, linInt_const,
    linear_outsideFace5, hsum] at h
  rw [linear_newR_weight, linear_newB_degree p hsum] at h
  norm_num at h
  nlinarith only [h, hcap]

end MathFleetVegaDegree34


namespace MathFleetVegaStructure

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight0 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 0 = w (L 0) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW0, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight1 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 1 = w (L 1) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW1, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight2 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 2 = w (L 2) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW2, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight3 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 3 = w (L 3) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW3, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight4 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 4 = w (L 4) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW4, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight5 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 5 = w (L 5) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW5, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight6 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 6 = w (L 6) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW6, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight7 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 7 = w (L 7) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW7, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight8 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 8 = w (R 0) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W8, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight9 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 9 = w (R 1) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W9, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight10 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 10 = w (R 2) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W10, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight11 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 11 = w (R 3) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W11, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight12 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 12 = w (R 4) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W12, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight13 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 13 = w (R 5) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.W13, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight14 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 14 = w (R 6) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW14, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem deficit340025_weight15 (w : V → ℝ) (hw_sum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) 15 = w (R 7) := by
  unfold MathFleetVegaDegree34.fullWeight
  rw [sum_fin16]
  norm_num [MathFleetVegaDegree34.fullNewW, MathFleetVegaDegree34.fullW,
    MathFleetVegaDegree34.fullW15, MathFleetVegaDegree34.regularA, deficit340025]
  simp only [degree, sum_V, L, R]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]
  rw [sum_V] at hw_sum
  linarith only [hw_sum]

theorem deficit340025_degree0 (w : V → ℝ) :
    MathFleetVegaDegree34.newDegree0 (deficit340025 w) = degree w (L 0) := by
  norm_num [MathFleetVegaDegree34.newDegree0, deficit340025] <;> ring

theorem deficit340025_degree5 (w : V → ℝ) :
    MathFleetVegaDegree34.newDegree5 (deficit340025 w) = degree w (L 5) := by
  norm_num [MathFleetVegaDegree34.newDegree5, deficit340025] <;> ring

end MathFleetVegaStructure


namespace MathFleetVegaCap

abbrev V := Fin 8 ⊕ Fin 8

def adj (x y : V) : Prop :=
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

noncomputable def Q (f : V → ℝ) : ℝ := by
  classical
  exact ∑ x, ∑ y, if adj x y then f x * f y else 0

theorem univ_eq : (Finset.univ : Finset V) =
    {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3,
     Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
     Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3,
     Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7} := by
  decide

theorem sum_V (f : V → ℝ) :
    (∑ z, f z) =
      f (Sum.inl 0) +
      f (Sum.inl 1) +
      f (Sum.inl 2) +
      f (Sum.inl 3) +
      f (Sum.inl 4) +
      f (Sum.inl 5) +
      f (Sum.inl 6) +
      f (Sum.inl 7) +
      f (Sum.inr 0) +
      f (Sum.inr 1) +
      f (Sum.inr 2) +
      f (Sum.inr 3) +
      f (Sum.inr 4) +
      f (Sum.inr 5) +
      f (Sum.inr 6) +
      f (Sum.inr 7) := by
  norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem Q_expansion (f : V → ℝ) :
    Q f = 2 * (
      f (Sum.inl 0) * f (Sum.inl 3) +
      f (Sum.inl 0) * f (Sum.inl 4) +
      f (Sum.inl 0) * f (Sum.inl 5) +
      f (Sum.inl 0) * f (Sum.inr 0) +
      f (Sum.inl 0) * f (Sum.inr 3) +
      f (Sum.inl 1) * f (Sum.inl 4) +
      f (Sum.inl 1) * f (Sum.inl 5) +
      f (Sum.inl 1) * f (Sum.inl 6) +
      f (Sum.inl 1) * f (Sum.inr 0) +
      f (Sum.inl 1) * f (Sum.inr 3) +
      f (Sum.inl 2) * f (Sum.inl 5) +
      f (Sum.inl 2) * f (Sum.inl 6) +
      f (Sum.inl 2) * f (Sum.inl 7) +
      f (Sum.inl 2) * f (Sum.inr 0) +
      f (Sum.inl 2) * f (Sum.inr 3) +
      f (Sum.inl 3) * f (Sum.inl 6) +
      f (Sum.inl 3) * f (Sum.inl 7) +
      f (Sum.inl 3) * f (Sum.inr 1) +
      f (Sum.inl 3) * f (Sum.inr 4) +
      f (Sum.inl 4) * f (Sum.inl 7) +
      f (Sum.inl 4) * f (Sum.inr 1) +
      f (Sum.inl 4) * f (Sum.inr 4) +
      f (Sum.inl 5) * f (Sum.inr 1) +
      f (Sum.inl 5) * f (Sum.inr 4) +
      f (Sum.inl 6) * f (Sum.inr 2) +
      f (Sum.inl 6) * f (Sum.inr 5) +
      f (Sum.inl 7) * f (Sum.inr 2) +
      f (Sum.inl 7) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 1) +
      f (Sum.inr 0) * f (Sum.inr 5) +
      f (Sum.inr 0) * f (Sum.inr 6) +
      f (Sum.inr 1) * f (Sum.inr 2) +
      f (Sum.inr 1) * f (Sum.inr 7) +
      f (Sum.inr 2) * f (Sum.inr 3) +
      f (Sum.inr 2) * f (Sum.inr 6) +
      f (Sum.inr 3) * f (Sum.inr 4) +
      f (Sum.inr 3) * f (Sum.inr 7) +
      f (Sum.inr 4) * f (Sum.inr 5) +
      f (Sum.inr 4) * f (Sum.inr 6) +
      f (Sum.inr 5) * f (Sum.inr 7) +
      f (Sum.inr 6) * f (Sum.inr 7)) := by
  classical
  simp only [Q, sum_V]
  norm_num [adj, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

def maskI : Finset V :=
  {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7,
   Sum.inr 0, Sum.inr 3, Sum.inr 6}

def maskJ : Finset V :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2,
   Sum.inr 1, Sum.inr 2, Sum.inr 4, Sum.inr 5, Sum.inr 7}

noncomputable def fill (w : V → ℝ) (S : Finset V) (j : V) (r : ℝ)
    (z : V) : ℝ :=
  if z ∈ S then w z else if z = j then r else 0

noncomputable def choose (w : V → ℝ) (S : Finset V) (j : V)
    (z : V) : ℝ :=
  fill w S j (1 / 2 - ∑ x ∈ S, w x) z

noncomputable def upper (S : Finset V) (j : V) (M r : ℝ)
    (z : V) : ℝ :=
  if z ∈ S then M else if z = j then r else 0

noncomputable def upperComplement (S : Finset V) (j : V) (M r : ℝ)
    (z : V) : ℝ :=
  if z ∈ S then 0 else if z = j then M - r else M

theorem Q_mono (f g : V → ℝ)
    (hf : ∀ z, 0 ≤ f z) (hfg : ∀ z, f z ≤ g z) :
    Q f ≤ Q g := by
  classical
  unfold Q
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  by_cases h : adj x y
  · simp only [if_pos h]
    exact mul_le_mul (hfg x) (hfg y) (hf y) (le_trans (hf x) (hfg x))
  · simp [h]

theorem pair_le_upper (w : V → ℝ) (M : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hcap : ∀ z, w z ≤ M)
    (S : Finset V) (j : V) (r : ℝ)
    (hr : 0 ≤ r) (hj : r ≤ w j) :
    Q (fill w S j r) + Q (fun z => w z - fill w S j r z) ≤
      Q (upper S j M r) + Q (upperComplement S j M r) := by
  have hf : ∀ z, 0 ≤ fill w S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simpa [fill, hz] using hw z
    · by_cases hzj : z = j
      · subst z
        simpa [fill, hz] using hr
      · simp [fill, hz, hzj]
  have hfu : ∀ z, fill w S j r z ≤ upper S j M r z := by
    intro z
    by_cases hz : z ∈ S
    · simpa [fill, upper, hz] using hcap z
    · by_cases hzj : z = j
      · subst z
        simp [fill, upper, hz]
      · simp [fill, upper, hz, hzj]
  have hc : ∀ z, 0 ≤ w z - fill w S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, hz]
    · by_cases hzj : z = j
      · subst z
        simpa [fill, hz] using sub_nonneg.mpr hj
      · simpa [fill, hz, hzj] using hw z
  have hcu : ∀ z, w z - fill w S j r z ≤ upperComplement S j M r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, upperComplement, hz]
    · by_cases hzj : z = j
      · subst z
        simpa [fill, upperComplement, hz] using sub_le_sub_right (hcap j) r
      · simpa [fill, upperComplement, hz, hzj] using hcap z
  exact add_le_add (Q_mono _ _ hf hfu) (Q_mono _ _ hc hcu)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_I_5 (M r : ℝ) :
    Q (upper maskI (Sum.inr 5) M r) +
      Q (upperComplement maskI (Sum.inr 5) M r) =
        16 * M ^ 2 + 2 * M * r := by
  simp only [Q_expansion]
  norm_num [upper, upperComplement, maskI,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_I_7 (M r : ℝ) :
    Q (upper maskI (Sum.inr 7) M r) +
      Q (upperComplement maskI (Sum.inr 7) M r) =
        16 * M ^ 2 := by
  simp only [Q_expansion]
  norm_num [upper, upperComplement, maskI,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_J_3 (M r : ℝ) :
    Q (upper maskJ (Sum.inl 3) M r) +
      Q (upperComplement maskJ (Sum.inl 3) M r) =
        16 * M ^ 2 + 2 * M * r := by
  simp only [Q_expansion]
  norm_num [upper, upperComplement, maskJ,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_J_7 (M r : ℝ) :
    Q (upper maskJ (Sum.inl 7) M r) +
      Q (upperComplement maskJ (Sum.inl 7) M r) =
        16 * M ^ 2 + 2 * M * r := by
  simp only [Q_expansion]
  norm_num [upper, upperComplement, maskJ,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

theorem small_cap_pair (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hcap : ∀ z, w z ≤ 1 / 15) :
    ∃ (S : Finset V) (j : V), j ∉ S ∧
      (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z)) < 2 := by
  have hcardI : maskI.card = 8 := by decide
  have hcardJ : maskJ.card = 8 := by decide
  have hcompl : maskIᶜ = maskJ := by decide
  have htotal := Finset.sum_compl_add_sum maskI w
  rw [hcompl, hsum] at htotal
  have hIcap : (∑ z ∈ maskI, w z) ≤ 8 / 15 := by
    calc
      _ ≤ ∑ z ∈ maskI, (1 : ℝ) / 15 :=
        Finset.sum_le_sum fun z _ => hcap z
      _ = 8 / 15 := by norm_num [hcardI]
  have hJcap : (∑ z ∈ maskJ, w z) ≤ 8 / 15 := by
    calc
      _ ≤ ∑ z ∈ maskJ, (1 : ℝ) / 15 :=
        Finset.sum_le_sum fun z _ => hcap z
      _ = 8 / 15 := by norm_num [hcardJ]
  have hpairI : (1 : ℝ) / 15 ≤ w (Sum.inr 5) + w (Sum.inr 7) := by
    have hs := hsum
    norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] at hs
    linarith [
      hcap (Sum.inl 0), hcap (Sum.inl 1), hcap (Sum.inl 2), hcap (Sum.inl 3),
      hcap (Sum.inl 4), hcap (Sum.inl 5), hcap (Sum.inl 6), hcap (Sum.inl 7),
      hcap (Sum.inr 0), hcap (Sum.inr 1), hcap (Sum.inr 2), hcap (Sum.inr 3),
      hcap (Sum.inr 4), hcap (Sum.inr 6)]
  have hpairJ : (1 : ℝ) / 15 ≤ w (Sum.inl 3) + w (Sum.inl 7) := by
    have hs := hsum
    norm_num [univ_eq, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] at hs
    linarith [
      hcap (Sum.inl 0), hcap (Sum.inl 1), hcap (Sum.inl 2),
      hcap (Sum.inl 4), hcap (Sum.inl 5), hcap (Sum.inl 6),
      hcap (Sum.inr 0), hcap (Sum.inr 1), hcap (Sum.inr 2), hcap (Sum.inr 3),
      hcap (Sum.inr 4), hcap (Sum.inr 5), hcap (Sum.inr 6), hcap (Sum.inr 7)]
  by_cases hm : (∑ z ∈ maskI, w z) ≤ 1 / 2
  · let r : ℝ := 1 / 2 - ∑ z ∈ maskI, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrmax : r ≤ 1 / 30 := by dsimp [r]; linarith
    by_cases hj : r ≤ w (Sum.inr 5)
    · refine ⟨maskI, Sum.inr 5, by decide, hm, hj, ?_⟩
      change 25 * (Q (fill w maskI (Sum.inr 5) r) +
        Q (fun z => w z - fill w maskI (Sum.inr 5) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskI (Sum.inr 5) r hr hj
      rw [upper_I_5] at he
      nlinarith
    · have hj7 : r ≤ w (Sum.inr 7) := by linarith
      refine ⟨maskI, Sum.inr 7, by decide, hm, hj7, ?_⟩
      change 25 * (Q (fill w maskI (Sum.inr 7) r) +
        Q (fun z => w z - fill w maskI (Sum.inr 7) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskI (Sum.inr 7) r hr hj7
      rw [upper_I_7] at he
      nlinarith
  · have hmJ : (∑ z ∈ maskJ, w z) ≤ 1 / 2 := by linarith
    let r : ℝ := 1 / 2 - ∑ z ∈ maskJ, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrmax : r ≤ 1 / 30 := by dsimp [r]; linarith
    by_cases hj : r ≤ w (Sum.inl 3)
    · refine ⟨maskJ, Sum.inl 3, by decide, hmJ, hj, ?_⟩
      change 25 * (Q (fill w maskJ (Sum.inl 3) r) +
        Q (fun z => w z - fill w maskJ (Sum.inl 3) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskJ (Sum.inl 3) r hr hj
      rw [upper_J_3] at he
      nlinarith
    · have hj7 : r ≤ w (Sum.inl 7) := by linarith
      refine ⟨maskJ, Sum.inl 7, by decide, hmJ, hj7, ?_⟩
      change 25 * (Q (fill w maskJ (Sum.inl 7) r) +
        Q (fun z => w z - fill w maskJ (Sum.inl 7) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskJ (Sum.inl 7) r hr hj7
      rw [upper_J_7] at he
      nlinarith

theorem large_vertex_of_obstruction (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hobs : ∀ (S : Finset V) (j : V), j ∉ S →
      (∑ z ∈ S, w z) ≤ 1 / 2 →
      1 / 2 - (∑ z ∈ S, w z) ≤ w j →
      2 < 25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z))) :
    ∃ z, (1 : ℝ) / 15 < w z := by
  classical
  by_contra! hcap
  obtain ⟨S, j, hj, hS, hp, hE⟩ := small_cap_pair w hw hsum hcap
  have hbad := hobs S j hj hS hp
  linarith

end MathFleetVegaCap

namespace MathFleetVegaCap

def regularNat (z : V) : ℕ :=
  match z with
  | Sum.inl p => if p.val = 0 ∨ p.val = 5 then 1 else 3
  | Sum.inr t =>
    if t.val = 6 ∨ t.val = 7 then 1
    else if t.val = 2 ∨ t.val = 5 then 6 else 7

noncomputable def regularCap (z : V) : ℝ :=
  (regularNat z : ℝ) / 61

def regularMask : Finset V :=
  {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 2, Sum.inr 3}

theorem pair_le_weighted_upper (w c : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hcap : ∀ z, w z ≤ c z)
    (S : Finset V) (j : V) (r : ℝ)
    (hr : 0 ≤ r) (hj : r ≤ w j) :
    Q (fill w S j r) + Q (fun z => w z - fill w S j r z) ≤
      Q (fill c S j r) + Q (fun z => c z - fill c S j r z) := by
  have hf : ∀ z, 0 ≤ fill w S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simpa [fill, hz] using hw z
    · by_cases hzj : z = j
      · subst z
        simpa [fill, hz] using hr
      · simp [fill, hz, hzj]
  have hfu : ∀ z, fill w S j r z ≤ fill c S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simpa [fill, hz] using hcap z
    · by_cases hzj : z = j
      · subst z
        simp [fill, hz]
      · simp [fill, hz, hzj]
  have hc : ∀ z, 0 ≤ w z - fill w S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, hz]
    · by_cases hzj : z = j
      · subst z
        simpa [fill, hz] using sub_nonneg.mpr hj
      · simpa [fill, hz, hzj] using hw z
  have hcu : ∀ z, w z - fill w S j r z ≤ c z - fill c S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, hz]
    · by_cases hzj : z = j
      · subst z
        simpa [fill, hz] using sub_le_sub_right (hcap j) r
      · simpa [fill, hz, hzj] using hcap z
  exact add_le_add (Q_mono _ _ hf hfu) (Q_mono _ _ hc hcu)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem regular_upper (r : ℝ) :
    Q (fill regularCap regularMask (Sum.inr 5) r) +
      Q (fun z => regularCap z - fill regularCap regularMask (Sum.inr 5) r z) =
        336 / 61 ^ 2 - (14 / 61) * r := by
  simp only [Q_expansion]
  norm_num [fill, regularCap, regularNat, regularMask,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

theorem regular_cap_pair (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hcap : ∀ z, w z ≤ regularCap z) :
    ∃ (S : Finset V) (j : V), j ∉ S ∧
      (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z)) < 2 := by
  have hj : (Sum.inr 5 : V) ∉ regularMask := by decide
  have hbase : (∑ z ∈ regularMask, regularCap z) = 27 / 61 := by
    have hn : (∑ z ∈ regularMask, regularNat z) = 27 := by decide
    have hr : (∑ z ∈ regularMask, (regularNat z : ℝ)) = 27 := by exact_mod_cast hn
    change (∑ z ∈ regularMask, (regularNat z : ℝ) / 61) = 27 / 61
    rw [← Finset.sum_div, hr]
  have htotalcap : (∑ z, regularCap z) = 62 / 61 := by
    have hn : (∑ z, regularNat z) = 62 := by decide
    have hr : (∑ z, (regularNat z : ℝ)) = 62 := by exact_mod_cast hn
    change (∑ z, (regularNat z : ℝ) / 61) = 62 / 61
    rw [← Finset.sum_div, hr]
  have hpivotcap : regularCap (Sum.inr 5) = 6 / 61 := by
    have hn : regularNat (Sum.inr 5) = 6 := by decide
    simp [regularCap, hn]
  have hrestcap :
      (∑ z ∈ (insert (Sum.inr 5) regularMask)ᶜ, regularCap z) = 29 / 61 := by
    have h := Finset.sum_compl_add_sum (insert (Sum.inr 5) regularMask) regularCap
    rw [Finset.sum_insert hj, hbase, hpivotcap, htotalcap] at h
    linarith
  have hIcap : (∑ z ∈ regularMask, w z) ≤ 27 / 61 := by
    calc
      _ ≤ ∑ z ∈ regularMask, regularCap z :=
        Finset.sum_le_sum (fun z _ => hcap z)
      _ = 27 / 61 := hbase
  have hrest :
      (∑ z ∈ (insert (Sum.inr 5) regularMask)ᶜ, w z) ≤ 29 / 61 := by
    calc
      _ ≤ ∑ z ∈ (insert (Sum.inr 5) regularMask)ᶜ, regularCap z :=
        Finset.sum_le_sum (fun z _ => hcap z)
      _ = 29 / 61 := hrestcap
  have htotal := Finset.sum_compl_add_sum (insert (Sum.inr 5) regularMask) w
  rw [Finset.sum_insert hj, hsum] at htotal
  have hm : (∑ z ∈ regularMask, w z) ≤ 1 / 2 := by linarith
  let r : ℝ := 1 / 2 - ∑ z ∈ regularMask, w z
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hrmin : (7 : ℝ) / 122 ≤ r := by dsimp [r]; linarith
  have hp : r ≤ w (Sum.inr 5) := by dsimp [r]; linarith
  refine ⟨regularMask, Sum.inr 5, hj, hm, hp, ?_⟩
  change 25 * (Q (fill w regularMask (Sum.inr 5) r) +
    Q (fun z => w z - fill w regularMask (Sum.inr 5) r z)) < 2
  have he := pair_le_weighted_upper w regularCap hw hcap regularMask (Sum.inr 5) r hr hp
  rw [regular_upper] at he
  nlinarith

theorem outside_regular_cap_of_obstruction (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hobs : ∀ (S : Finset V) (j : V), j ∉ S →
      (∑ z ∈ S, w z) ≤ 1 / 2 →
      1 / 2 - (∑ z ∈ S, w z) ≤ w j →
      2 < 25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z))) :
    ∃ z, regularCap z < w z := by
  classical
  by_contra! hcap
  obtain ⟨S, j, hj, hS, hp, hE⟩ := regular_cap_pair w hw hsum hcap
  have hbad := hobs S j hj hS hp
  linarith

end MathFleetVegaCap

namespace MathFleetVegaCap

def boundaryNat (z : V) : ℕ :=
  match z with
  | Sum.inl p => if p.val = 1 ∨ p.val = 4 ∨ p.val = 6 ∨ p.val = 7 then 3 else 1
  | Sum.inr t =>
    if t.val = 6 ∨ t.val = 7 then 1
    else if t.val = 2 ∨ t.val = 5 then 6 else 5

noncomputable def boundaryCap (z : V) : ℝ :=
  3 * (boundaryNat z : ℝ) / 146

def boundaryMaskI : Finset V :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 7,
   Sum.inr 1, Sum.inr 3, Sum.inr 5, Sum.inr 6}

def boundaryMaskJ : Finset V :=
  {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6,
   Sum.inr 0, Sum.inr 2, Sum.inr 4, Sum.inr 7}

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem boundary_upper_I (r : ℝ) :
    Q (fill boundaryCap boundaryMaskI (Sum.inl 6) r) +
      Q (fun z => boundaryCap z - fill boundaryCap boundaryMaskI (Sum.inl 6) r z) =
        414 / 5329 + (9 / 73) * r := by
  simp only [Q_expansion]
  norm_num [fill, boundaryCap, boundaryNat, boundaryMaskI,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem boundary_upper_J (r : ℝ) :
    Q (fill boundaryCap boundaryMaskJ (Sum.inl 7) r) +
      Q (fun z => boundaryCap z - fill boundaryCap boundaryMaskJ (Sum.inl 7) r z) =
        414 / 5329 + (9 / 73) * r := by
  simp only [Q_expansion]
  norm_num [fill, boundaryCap, boundaryNat, boundaryMaskJ,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

theorem boundary_cap_pair (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hcap : ∀ z, w z ≤ boundaryCap z) :
    ∃ (S : Finset V) (j : V), j ∉ S ∧
      (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z)) < 2 := by
  have htotalcap : (∑ z, boundaryCap z) = 75 / 73 := by
    have hn : (∑ z, boundaryNat z) = 50 := by decide
    have hr : (∑ z, (boundaryNat z : ℝ)) = 50 := by exact_mod_cast hn
    change (∑ z, (3 : ℝ) * (boundaryNat z : ℝ) / 146) = 75 / 73
    rw [← Finset.sum_div, ← Finset.mul_sum, hr]
    norm_num
  have hIconst : (∑ z ∈ boundaryMaskI, boundaryCap z) = 75 / 146 := by
    have hn : (∑ z ∈ boundaryMaskI, boundaryNat z) = 25 := by decide
    have hr : (∑ z ∈ boundaryMaskI, (boundaryNat z : ℝ)) = 25 := by exact_mod_cast hn
    change (∑ z ∈ boundaryMaskI, (3 : ℝ) * (boundaryNat z : ℝ) / 146) = 75 / 146
    rw [← Finset.sum_div, ← Finset.mul_sum, hr]
    norm_num
  have hJconst : (∑ z ∈ boundaryMaskJ, boundaryCap z) = 75 / 146 := by
    have hn : (∑ z ∈ boundaryMaskJ, boundaryNat z) = 25 := by decide
    have hr : (∑ z ∈ boundaryMaskJ, (boundaryNat z : ℝ)) = 25 := by exact_mod_cast hn
    change (∑ z ∈ boundaryMaskJ, (3 : ℝ) * (boundaryNat z : ℝ) / 146) = 75 / 146
    rw [← Finset.sum_div, ← Finset.mul_sum, hr]
    norm_num
  have hIcap : (∑ z ∈ boundaryMaskI, w z) ≤ 75 / 146 := by
    calc
      _ ≤ ∑ z ∈ boundaryMaskI, boundaryCap z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = 75 / 146 := hIconst
  have hJcap : (∑ z ∈ boundaryMaskJ, w z) ≤ 75 / 146 := by
    calc
      _ ≤ ∑ z ∈ boundaryMaskJ, boundaryCap z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = 75 / 146 := hJconst
  have hdiffsum : (∑ z, (boundaryCap z - w z)) = 2 / 73 := by
    rw [Finset.sum_sub_distrib, htotalcap, hsum]
    norm_num
  have hpivot (j : V) (hj : boundaryNat j = 3) : (5 : ℝ) / 146 ≤ w j := by
    have hle : boundaryCap j - w j ≤ ∑ z, (boundaryCap z - w z) :=
      Finset.single_le_sum (fun z _ => sub_nonneg.mpr (hcap z)) (Finset.mem_univ j)
    have hc : boundaryCap j = 9 / 146 := by
      rw [boundaryCap, hj]
      norm_num
    rw [hdiffsum, hc] at hle
    linarith
  have hp6 := hpivot (Sum.inl 6) (by decide)
  have hp7 := hpivot (Sum.inl 7) (by decide)
  have hcompl : boundaryMaskIᶜ = boundaryMaskJ := by decide
  have htotal := Finset.sum_compl_add_sum boundaryMaskI w
  rw [hcompl, hsum] at htotal
  by_cases hm : (∑ z ∈ boundaryMaskI, w z) ≤ 1 / 2
  · let r : ℝ := 1 / 2 - ∑ z ∈ boundaryMaskI, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrmax : r ≤ 1 / 73 := by dsimp [r]; linarith
    have hp : r ≤ w (Sum.inl 6) := by linarith
    refine ⟨boundaryMaskI, Sum.inl 6, by decide, hm, hp, ?_⟩
    change 25 * (Q (fill w boundaryMaskI (Sum.inl 6) r) +
      Q (fun z => w z - fill w boundaryMaskI (Sum.inl 6) r z)) < 2
    have he := pair_le_weighted_upper w boundaryCap hw hcap boundaryMaskI (Sum.inl 6) r hr hp
    rw [boundary_upper_I] at he
    nlinarith
  · have hmJ : (∑ z ∈ boundaryMaskJ, w z) ≤ 1 / 2 := by linarith
    let r : ℝ := 1 / 2 - ∑ z ∈ boundaryMaskJ, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith
    have hrmax : r ≤ 1 / 73 := by dsimp [r]; linarith
    have hp : r ≤ w (Sum.inl 7) := by linarith
    refine ⟨boundaryMaskJ, Sum.inl 7, by decide, hmJ, hp, ?_⟩
    change 25 * (Q (fill w boundaryMaskJ (Sum.inl 7) r) +
      Q (fun z => w z - fill w boundaryMaskJ (Sum.inl 7) r z)) < 2
    have he := pair_le_weighted_upper w boundaryCap hw hcap boundaryMaskJ (Sum.inl 7) r hr hp
    rw [boundary_upper_J] at he
    nlinarith

theorem outside_boundary_cap_of_obstruction (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hobs : ∀ (S : Finset V) (j : V), j ∉ S →
      (∑ z ∈ S, w z) ≤ 1 / 2 →
      1 / 2 - (∑ z ∈ S, w z) ≤ w j →
      2 < 25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z))) :
    ∃ z, boundaryCap z < w z := by
  classical
  by_contra! hcap
  obtain ⟨S, j, hj, hS, hp, hE⟩ := boundary_cap_pair w hw hsum hcap
  have hbad := hobs S j hj hS hp
  linarith

end MathFleetVegaCap

namespace MathFleetVegaCap

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def capacityProfile0 (s h : ℝ) : V → ℝ
  | Sum.inl p =>
    match p.val with
    | 0 => (235 - 800 * s) / 10000
    | 3 => (603 - 800 * s) / 10000
    | 5 => (217 + 800 * s) / 10000
    | _ => 603 / 10000
  | Sum.inr p =>
    match p.val with
    | 0 => (1015 - 400 * s - 400 * h) / 10000
    | 1 => (1010 + 400 * s + 400 * h) / 10000
    | 2 => (814 + 400 * s - 400 * h) / 10000
    | 3 => (1015 - 400 * s + 400 * h) / 10000
    | 4 => (1010 + 400 * s - 400 * h) / 10000
    | 5 => (814 + 400 * s + 400 * h) / 10000
    | 6 => (217 - 800 * h) / 10000
    | _ => (217 + 800 * h) / 10000

noncomputable def capacityProfile5 (s h : ℝ) : V → ℝ
  | Sum.inl p =>
    match p.val with
    | 0 => (217 + 800 * s) / 10000
    | 2 => (603 - 800 * s) / 10000
    | 5 => (235 - 800 * s) / 10000
    | _ => 603 / 10000
  | Sum.inr p =>
    match p.val with
    | 0 => (1010 + 400 * s - 400 * h) / 10000
    | 1 => (1015 - 400 * s + 400 * h) / 10000
    | 2 => (814 + 400 * s - 400 * h) / 10000
    | 3 => (1010 + 400 * s + 400 * h) / 10000
    | 4 => (1015 - 400 * s - 400 * h) / 10000
    | 5 => (814 + 400 * s + 400 * h) / 10000
    | 6 => (217 - 800 * h) / 10000
    | _ => (217 + 800 * h) / 10000

def capacityMask0 : Finset V :=
  {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 5}

def capacityMask5 : Finset V :=
  {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 1, Sum.inr 2, Sum.inr 4, Sum.inr 5}

theorem capacity_profile_pair_aux
    (w c : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1) (hcap : ∀ z, w z ≤ c z)
    (S : Finset V) (j k : V) (s h : ℝ) (hs : s ≤ 1)
    (hj : j ∉ S) (hk : k ∉ Sᶜ)
    (htotal : (∑ z, c z) = 10182 / 10000)
    (hbase : (∑ z ∈ S, c z) = 5081 / 10000)
    (hcj : c j = 603 / 10000) (hck : c k = 603 / 10000)
    (hupperI : ∀ r : ℝ,
      Q (fill c S j r) + Q (fun z => c z - fill c S j r z) =
        (6457352 + 668800 * s - 640000 * s ^ 2 - 640000 * h ^ 2) / 100000000 +
          (4494 / 10000) * r)
    (hupperJ : ∀ r : ℝ,
      Q (fill c Sᶜ k r) + Q (fun z => c z - fill c Sᶜ k r z) =
        (6457352 + 668800 * s - 640000 * s ^ 2 - 640000 * h ^ 2) / 100000000 +
          (6922 / 10000) * r) :
    ∃ (T : Finset V) (v : V), v ∉ T ∧
      (∑ z ∈ T, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ T, w z) ≤ w v ∧
      25 * (Q (choose w T v) + Q (fun z => w z - choose w T v z)) < 2 := by
  classical
  have hcomp : (∑ z ∈ Sᶜ, c z) = 5101 / 10000 := by
    have htot := Finset.sum_compl_add_sum S c
    rw [htotal, hbase] at htot
    linarith only [htot]
  have hI : (∑ z ∈ S, w z) ≤ 5081 / 10000 := by
    calc
      _ ≤ ∑ z ∈ S, c z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = _ := hbase
  have hJ : (∑ z ∈ Sᶜ, w z) ≤ 5101 / 10000 := by
    calc
      _ ≤ ∑ z ∈ Sᶜ, c z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = _ := hcomp
  have hpivot : ∀ v : V, c v = 603 / 10000 → 421 / 10000 ≤ w v := by
    intro v hv
    have hrest : (∑ z ∈ ({v} : Finset V)ᶜ, w z) ≤
        ∑ z ∈ ({v} : Finset V)ᶜ, c z :=
      Finset.sum_le_sum (fun z _ => hcap z)
    have htw := Finset.sum_compl_add_sum ({v} : Finset V) w
    have htc := Finset.sum_compl_add_sum ({v} : Finset V) c
    simp only [Finset.sum_singleton] at htw htc
    rw [hsum] at htw
    rw [htotal, hv] at htc
    linarith only [hrest, htw, htc]
  have hpj := hpivot j hcj
  have hpk := hpivot k hck
  have hsplit := Finset.sum_compl_add_sum S w
  rw [hsum] at hsplit
  by_cases hm : (∑ z ∈ S, w z) ≤ 1 / 2
  · let r : ℝ := 1 / 2 - ∑ z ∈ S, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith only [hm]
    have hrmax : r ≤ 101 / 10000 := by dsimp [r]; linarith only [hsplit, hJ]
    have hp : r ≤ w j := by linarith only [hrmax, hpj]
    refine ⟨S, j, hj, hm, hp, ?_⟩
    change 25 * (Q (fill w S j r) + Q (fun z => w z - fill w S j r z)) < 2
    have he := pair_le_weighted_upper w c hw hcap S j r hr hp
    rw [hupperI r] at he
    nlinarith only [he, hrmax, hs, sq_nonneg s, sq_nonneg h]
  · have hmJ : (∑ z ∈ Sᶜ, w z) ≤ 1 / 2 := by
      have hm' : 1 / 2 < ∑ z ∈ S, w z := lt_of_not_ge hm
      linarith only [hsplit, hm']
    let r : ℝ := 1 / 2 - ∑ z ∈ Sᶜ, w z
    have hr : 0 ≤ r := by dsimp [r]; linarith only [hmJ]
    have hrmax : r ≤ 81 / 10000 := by dsimp [r]; linarith only [hsplit, hI]
    have hp : r ≤ w k := by linarith only [hrmax, hpk]
    refine ⟨Sᶜ, k, hk, hmJ, hp, ?_⟩
    change 25 * (Q (fill w Sᶜ k r) + Q (fun z => w z - fill w Sᶜ k r z)) < 2
    have he := pair_le_weighted_upper w c hw hcap Sᶜ k r hr hp
    rw [hupperJ r] at he
    nlinarith only [he, hrmax, hs, sq_nonneg s, sq_nonneg h]

theorem capacity_profile0_pair
    (w : V → ℝ) (s h : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hs : s ≤ 1) (hcap : ∀ z, w z ≤ capacityProfile0 s h z) :
    ∃ (T : Finset V) (v : V), v ∉ T ∧
      (∑ z ∈ T, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ T, w z) ≤ w v ∧
      25 * (Q (choose w T v) + Q (fun z => w z - choose w T v z)) < 2 := by
  refine capacity_profile_pair_aux w (capacityProfile0 s h) hw hsum hcap
    capacityMask0 (Sum.inl 1) (Sum.inl 4) s h hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · rw [sum_V]
    norm_num [capacityProfile0, Fin.ext_iff] <;> ring
  · have hm : ∀ f : V → ℝ,
        (∑ z ∈ capacityMask0, f z) =
          f (Sum.inl 3) + f (Sum.inl 4) + f (Sum.inl 5) +
          f (Sum.inr 0) + f (Sum.inr 2) + f (Sum.inr 3) + f (Sum.inr 5) := by
      intro f
      norm_num [capacityMask0, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring
    rw [hm]
    norm_num [capacityProfile0, Fin.ext_iff] <;> ring
  · norm_num [capacityProfile0]
  · norm_num [capacityProfile0]
  · intro r
    simp only [Q_expansion]
    norm_num [fill, capacityProfile0, capacityMask0, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Fin.ext_iff] <;> ring
  · intro r
    simp only [Q_expansion]
    norm_num [fill, capacityProfile0, capacityMask0, Finset.mem_compl,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

theorem capacity_profile5_pair
    (w : V → ℝ) (s h : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hs : s ≤ 1) (hcap : ∀ z, w z ≤ capacityProfile5 s h z) :
    ∃ (T : Finset V) (v : V), v ∉ T ∧
      (∑ z ∈ T, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ T, w z) ≤ w v ∧
      25 * (Q (choose w T v) + Q (fun z => w z - choose w T v z)) < 2 := by
  refine capacity_profile_pair_aux w (capacityProfile5 s h) hw hsum hcap
    capacityMask5 (Sum.inl 4) (Sum.inl 1) s h hs ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · decide
  · decide
  · rw [sum_V]
    norm_num [capacityProfile5, Fin.ext_iff] <;> ring
  · have hm : ∀ f : V → ℝ,
        (∑ z ∈ capacityMask5, f z) =
          f (Sum.inl 0) + f (Sum.inl 1) + f (Sum.inl 2) +
          f (Sum.inr 1) + f (Sum.inr 2) + f (Sum.inr 4) + f (Sum.inr 5) := by
      intro f
      norm_num [capacityMask5, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring
    rw [hm]
    norm_num [capacityProfile5, Fin.ext_iff] <;> ring
  · norm_num [capacityProfile5]
  · norm_num [capacityProfile5]
  · intro r
    simp only [Q_expansion]
    norm_num [fill, capacityProfile5, capacityMask5, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Fin.ext_iff] <;> ring
  · intro r
    simp only [Q_expansion]
    norm_num [fill, capacityProfile5, capacityMask5, Finset.mem_compl,
      Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

end MathFleetVegaCap

namespace MathFleetVegaCap

def coreProfileBase (z : V) : ℤ :=
  match z with
  | Sum.inl p => match p.val with
    | 0 => 204
    | 1 => 603
    | 2 => 220
    | 3 => 220
    | 4 => 603
    | 5 => 204
    | 6 => 603
    | _ => 603
  | Sum.inr p => match p.val with
    | 0 => 1020
    | 1 => 1020
    | 2 => 1205
    | 3 => 1020
    | 4 => 1020
    | 5 => 1205
    | 6 => 242
    | _ => 242

def coreProfileSlope (z : V) : ℤ :=
  match z with
  | Sum.inl p => match p.val with
    | 0 => -800
    | 1 => 0
    | 2 => 400
    | 3 => -400
    | 4 => 0
    | 5 => 800
    | 6 => 0
    | _ => 0
  | Sum.inr p => match p.val with
    | 0 => -400
    | 1 => 400
    | 2 => 0
    | 3 => -400
    | 4 => 400
    | 5 => 0
    | 6 => 0
    | _ => 0

noncomputable def coreProfile (r : ℝ) (z : V) : ℝ :=
  ((coreProfileBase z : ℝ) + (coreProfileSlope z : ℝ) * r) / 10000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem core_profile_upper_I (r u : ℝ) :
    Q (fill (coreProfile r) boundaryMaskI (Sum.inl 6) u) +
      Q (fun z => coreProfile r z - fill (coreProfile r) boundaryMaskI (Sum.inl 6) u z) =
        7627260 / 100000000 + (4 / 625) * r ^ 2 +
          2 * u * (603 / 10000 + (2 / 25) * r) := by
  simp only [Q_expansion]
  norm_num [fill, coreProfile, coreProfileBase, coreProfileSlope, boundaryMaskI,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem core_profile_upper_J (r u : ℝ) :
    Q (fill (coreProfile r) boundaryMaskJ (Sum.inl 7) u) +
      Q (fun z => coreProfile r z - fill (coreProfile r) boundaryMaskJ (Sum.inl 7) u z) =
        7627260 / 100000000 + (4 / 625) * r ^ 2 +
          2 * u * (603 / 10000 - (2 / 25) * r) := by
  simp only [Q_expansion]
  norm_num [fill, coreProfile, coreProfileBase, coreProfileSlope, boundaryMaskJ,
    Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
theorem boundary_sum_I (f : V → ℝ) :
    (∑ z ∈ boundaryMaskI, f z) =
      f (Sum.inl 0) + f (Sum.inl 1) + f (Sum.inl 2) + f (Sum.inl 7) +
      f (Sum.inr 1) + f (Sum.inr 3) + f (Sum.inr 5) + f (Sum.inr 6) := by
  norm_num [boundaryMaskI, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
theorem boundary_sum_J (f : V → ℝ) :
    (∑ z ∈ boundaryMaskJ, f z) =
      f (Sum.inl 3) + f (Sum.inl 4) + f (Sum.inl 5) + f (Sum.inl 6) +
      f (Sum.inr 0) + f (Sum.inr 2) + f (Sum.inr 4) + f (Sum.inr 7) := by
  norm_num [boundaryMaskJ, Sum.inl_ne_inr, Sum.inr_ne_inl, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem core_profile_pair (w : V → ℝ) (r : ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hrmin : -(1 : ℝ) / 5 ≤ r) (hrmax : r ≤ 1 / 5)
    (hcap : ∀ z, w z ≤ coreProfile r z) :
    ∃ (S : Finset V) (j : V), j ∉ S ∧
      (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z)) < 2 := by
  have htotalcap : (∑ z, coreProfile r z) = 5117 / 5000 := by
    simp only [sum_V]
    norm_num [coreProfile, coreProfileBase, coreProfileSlope, Fin.ext_iff] <;> ring
  have hIconst : (∑ z ∈ boundaryMaskI, coreProfile r z) = 5117 / 10000 - r / 25 := by
    rw [boundary_sum_I]
    norm_num [coreProfile, coreProfileBase, coreProfileSlope, Fin.ext_iff] <;> ring
  have hJconst : (∑ z ∈ boundaryMaskJ, coreProfile r z) = 5117 / 10000 + r / 25 := by
    rw [boundary_sum_J]
    norm_num [coreProfile, coreProfileBase, coreProfileSlope, Fin.ext_iff] <;> ring
  have hIcap : (∑ z ∈ boundaryMaskI, w z) ≤ 5117 / 10000 - r / 25 := by
    calc
      _ ≤ ∑ z ∈ boundaryMaskI, coreProfile r z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = _ := hIconst
  have hJcap : (∑ z ∈ boundaryMaskJ, w z) ≤ 5117 / 10000 + r / 25 := by
    calc
      _ ≤ ∑ z ∈ boundaryMaskJ, coreProfile r z := Finset.sum_le_sum (fun z _ => hcap z)
      _ = _ := hJconst
  have hdiffsum : (∑ z, (coreProfile r z - w z)) = 117 / 5000 := by
    rw [Finset.sum_sub_distrib, htotalcap, hsum]
    norm_num
  have hpivot (j : V) (hj : coreProfile r j = 603 / 10000) :
      (369 : ℝ) / 10000 ≤ w j := by
    have hle : coreProfile r j - w j ≤ ∑ z, (coreProfile r z - w z) :=
      Finset.single_le_sum (fun z _ => sub_nonneg.mpr (hcap z)) (Finset.mem_univ j)
    rw [hdiffsum, hj] at hle
    linarith
  have hp6 := hpivot (Sum.inl 6) (by norm_num [coreProfile, coreProfileBase, coreProfileSlope])
  have hp7 := hpivot (Sum.inl 7) (by norm_num [coreProfile, coreProfileBase, coreProfileSlope])
  have hrsq : r ^ 2 ≤ (1 : ℝ) / 25 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hrmax) (sub_nonneg.mpr hrmin)]
  have hcompl : boundaryMaskIᶜ = boundaryMaskJ := by decide
  have htotal := Finset.sum_compl_add_sum boundaryMaskI w
  rw [hcompl, hsum] at htotal
  by_cases hm : (∑ z ∈ boundaryMaskI, w z) ≤ 1 / 2
  · let u : ℝ := 1 / 2 - ∑ z ∈ boundaryMaskI, w z
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have humax : u ≤ 197 / 10000 := by dsimp [u]; linarith
    have hp : u ≤ w (Sum.inl 6) := by linarith
    refine ⟨boundaryMaskI, Sum.inl 6, by decide, hm, hp, ?_⟩
    change 25 * (Q (fill w boundaryMaskI (Sum.inl 6) u) +
      Q (fun z => w z - fill w boundaryMaskI (Sum.inl 6) u z)) < 2
    have he := pair_le_weighted_upper w (coreProfile r) hw hcap boundaryMaskI (Sum.inl 6) u hu hp
    rw [core_profile_upper_I] at he
    have hd0 : 0 ≤ (603 : ℝ) / 10000 + (2 / 25) * r := by linarith
    have hd1 : (603 : ℝ) / 10000 + (2 / 25) * r ≤ 763 / 10000 := by linarith
    have hmprod := mul_le_mul humax hd1 hd0 (by norm_num : (0 : ℝ) ≤ 197 / 10000)
    nlinarith only [he, hrsq, hmprod]
  · have hmJ : (∑ z ∈ boundaryMaskJ, w z) ≤ 1 / 2 := by linarith
    let u : ℝ := 1 / 2 - ∑ z ∈ boundaryMaskJ, w z
    have hu : 0 ≤ u := by dsimp [u]; linarith
    have humax : u ≤ 197 / 10000 := by dsimp [u]; linarith
    have hp : u ≤ w (Sum.inl 7) := by linarith
    refine ⟨boundaryMaskJ, Sum.inl 7, by decide, hmJ, hp, ?_⟩
    change 25 * (Q (fill w boundaryMaskJ (Sum.inl 7) u) +
      Q (fun z => w z - fill w boundaryMaskJ (Sum.inl 7) u z)) < 2
    have he := pair_le_weighted_upper w (coreProfile r) hw hcap boundaryMaskJ (Sum.inl 7) u hu hp
    rw [core_profile_upper_J] at he
    have hd0 : 0 ≤ (603 : ℝ) / 10000 - (2 / 25) * r := by linarith
    have hd1 : (603 : ℝ) / 10000 - (2 / 25) * r ≤ 763 / 10000 := by linarith
    have hmprod := mul_le_mul humax hd1 hd0 (by norm_num : (0 : ℝ) ≤ 197 / 10000)
    nlinarith only [he, hrsq, hmprod]

end MathFleetVegaCap


namespace MathFleetVegaMasks

noncomputable def choose {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (I : Finset V) (j : V) (z : V) : ℝ :=
  if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0

theorem complement_mass {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I) :
    (∑ z ∈ (insert j I)ᶜ, w z) = 1 - w j - ∑ z ∈ I, w z := by
  have h := Finset.sum_compl_add_sum (insert j I) w
  rw [Finset.sum_insert hj, hsum] at h
  linarith

theorem complement_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I)
    (hI : (∑ z ∈ I, w z) ≤ 1 / 2)
    (hc : 1 / 2 - (∑ z ∈ I, w z) ≤ w j) :
    j ∉ (insert j I)ᶜ ∧
      (∑ z ∈ (insert j I)ᶜ, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ (insert j I)ᶜ, w z) ≤ w j := by
  have hm := complement_mass w hsum I j hj
  refine ⟨by simp, ?_, ?_⟩
  · rw [hm]
    linarith
  · rw [hm]
    linarith

theorem choose_complement {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I) :
    choose w (insert j I)ᶜ j = fun z => w z - choose w I j z := by
  have hm := complement_mass w hsum I j hj
  funext z
  by_cases hz : z ∈ I
  · have hzj : z ≠ j := by
      intro he
      subst z
      exact hj hz
    simp [choose, hz, hzj]
  · by_cases hzj : z = j
    · subst z
      have hjc : j ∉ (insert j I)ᶜ := by simp
      simp only [choose, if_neg hjc, if_neg hj, ite_true]
      rw [hm]
      ring
    · simp [choose, hz, hzj]

theorem sparse_mask_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (Q : (V → ℝ) → ℝ)
    (I : Finset V) (j : V) (hj : j ∉ I)
    (hI : (∑ z ∈ I, w z) ≤ 1 / 2)
    (hc : 1 / 2 - (∑ z ∈ I, w z) ≤ w j)
    (hp : 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z)) ≤ 2) :
    ∃ (J : Finset V) (k : V), k ∉ J ∧
      (∑ z ∈ J, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ J, w z) ≤ w k ∧
      25 * Q (choose w J k) ≤ 1 := by
  by_cases hg : 25 * Q (choose w I j) ≤ 1
  · exact ⟨I, j, hj, hI, hc, hg⟩
  · obtain ⟨hJj, hJ, hJc⟩ := complement_feasible w hsum I j hj hI hc
    refine ⟨(insert j I)ᶜ, j, hJj, hJ, hJc, ?_⟩
    rw [choose_complement w hsum I j hj]
    linarith [not_le.mp hg]

end MathFleetVegaMasks


namespace MathFleetVegaCap

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem core_fin_cap_inl (r : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.coreFinCap r
      (⟨p.val, by exact Nat.lt_trans p.isLt (by decide)⟩ : Fin 16) =
        coreProfile r (Sum.inl p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.coreFinCap, MathFleetVegaDegree34.equalityA, MathFleetVegaDegree34.coreOffset, MathFleetVegaDegree34.coreSlope, coreProfile, coreProfileBase, coreProfileSlope, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem core_fin_cap_inr (r : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.coreFinCap r
      (⟨8 + p.val, by have hp := p.isLt; omega⟩ : Fin 16) =
        coreProfile r (Sum.inr p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.coreFinCap, MathFleetVegaDegree34.equalityA, MathFleetVegaDegree34.coreOffset, MathFleetVegaDegree34.coreSlope, coreProfile, coreProfileBase, coreProfileSlope, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem capacity_fin0_inl (s h : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.capacityFin0 s h
      (⟨p.val, by exact Nat.lt_trans p.isLt (by decide)⟩ : Fin 16) =
        capacityProfile0 s h (Sum.inl p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.capacityFin0, MathFleetVegaDegree34.faceBase, MathFleetVegaDegree34.faceOffset0, MathFleetVegaDegree34.faceSlope0, MathFleetVegaDegree34.faceHub, capacityProfile0, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem capacity_fin0_inr (s h : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.capacityFin0 s h
      (⟨8 + p.val, by have hp := p.isLt; omega⟩ : Fin 16) =
        capacityProfile0 s h (Sum.inr p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.capacityFin0, MathFleetVegaDegree34.faceBase, MathFleetVegaDegree34.faceOffset0, MathFleetVegaDegree34.faceSlope0, MathFleetVegaDegree34.faceHub, capacityProfile0, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem capacity_fin5_inl (s h : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.capacityFin5 s h
      (⟨p.val, by exact Nat.lt_trans p.isLt (by decide)⟩ : Fin 16) =
        capacityProfile5 s h (Sum.inl p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.capacityFin5, MathFleetVegaDegree34.faceBase, MathFleetVegaDegree34.faceOffset5, MathFleetVegaDegree34.faceSlope5, MathFleetVegaDegree34.faceHub, capacityProfile5, Fin.ext_iff] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem capacity_fin5_inr (s h : ℝ) (p : Fin 8) :
    MathFleetVegaDegree34.capacityFin5 s h
      (⟨8 + p.val, by have hp := p.isLt; omega⟩ : Fin 16) =
        capacityProfile5 s h (Sum.inr p) := by
  fin_cases p <;>
    norm_num [MathFleetVegaDegree34.capacityFin5, MathFleetVegaDegree34.faceBase, MathFleetVegaDegree34.faceOffset5, MathFleetVegaDegree34.faceSlope5, MathFleetVegaDegree34.faceHub, capacityProfile5, Fin.ext_iff] <;> ring

end MathFleetVegaCap


namespace MathFleetVegaStructure

theorem deficit340025_full_inl (w : V → ℝ) (hsum : (∑ z : V, w z) = 1) (q : Fin 8) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) (⟨q.val, by exact Nat.lt_trans q.isLt (by decide)⟩ : Fin 16) = w (Sum.inl q) := by
  fin_cases q
  · exact deficit340025_weight0 w hsum
  · exact deficit340025_weight1 w hsum
  · exact deficit340025_weight2 w hsum
  · exact deficit340025_weight3 w hsum
  · exact deficit340025_weight4 w hsum
  · exact deficit340025_weight5 w hsum
  · exact deficit340025_weight6 w hsum
  · exact deficit340025_weight7 w hsum

theorem deficit340025_full_inr (w : V → ℝ) (hsum : (∑ z : V, w z) = 1) (q : Fin 8) :
    MathFleetVegaDegree34.fullWeight (deficit340025 w) (⟨8 + q.val, by have hq := q.isLt; omega⟩ : Fin 16) = w (Sum.inr q) := by
  fin_cases q
  · exact deficit340025_weight8 w hsum
  · exact deficit340025_weight9 w hsum
  · exact deficit340025_weight10 w hsum
  · exact deficit340025_weight11 w hsum
  · exact deficit340025_weight12 w hsum
  · exact deficit340025_weight13 w hsum
  · exact deficit340025_weight14 w hsum
  · exact deficit340025_weight15 w hsum

theorem deficit340025_core_cap (w : V → ℝ)
    (hsum : (∑ z : V, w z) = 1)
    (hd : ∀ z : V, degree w z ≤ 13601 / 40000)
    (ht : 1 - deficit340025 w 0 - deficit340025 w 5 ≤ 1 / 20)
    (hrmin : -(1 : ℝ) / 5 ≤ deficit340025 w 0 - deficit340025 w 5)
    (hrmax : deficit340025 w 0 - deficit340025 w 5 ≤ 1 / 5) :
    ∀ z, w z ≤ MathFleetVegaCap.coreProfile (deficit340025 w 0 - deficit340025 w 5) z := by
  intro z
  have hp := deficit340025_nonneg w hd
  have hs := deficit340025_sum w hsum
  rcases z with q | q
  · have h := MathFleetVegaDegree34.full_weight_core_cap (deficit340025 w) hp hs ht hrmin hrmax
      (⟨q.val, by exact Nat.lt_trans q.isLt (by decide)⟩ : Fin 16)
    simpa only [deficit340025_full_inl w hsum, MathFleetVegaCap.core_fin_cap_inl] using h
  · have h := MathFleetVegaDegree34.full_weight_core_cap (deficit340025 w) hp hs ht hrmin hrmax
      (⟨8 + q.val, by have hq := q.isLt; omega⟩ : Fin 16)
    simpa only [deficit340025_full_inr w hsum, MathFleetVegaCap.core_fin_cap_inr] using h

theorem deficit340025_capacity0_cap (w : V → ℝ)
    (hsum : (∑ z : V, w z) = 1)
    (hd : ∀ z : V, degree w z ≤ 13601 / 40000)
    (ht : 1 - deficit340025 w 0 - deficit340025 w 14 - deficit340025 w 15 ≤ 3 / 128) :
    ∀ z, w z ≤ MathFleetVegaCap.capacityProfile0 (deficit340025 w 0) (deficit340025 w 14 - deficit340025 w 15) z := by
  intro z
  have hp := deficit340025_nonneg w hd
  have hs := deficit340025_sum w hsum
  rcases z with q | q
  · have h := MathFleetVegaDegree34.full_weight_capacity0_cap (deficit340025 w) hp hs ht
      (⟨q.val, by exact Nat.lt_trans q.isLt (by decide)⟩ : Fin 16)
    simpa only [deficit340025_full_inl w hsum, MathFleetVegaCap.capacity_fin0_inl] using h
  · have h := MathFleetVegaDegree34.full_weight_capacity0_cap (deficit340025 w) hp hs ht
      (⟨8 + q.val, by have hq := q.isLt; omega⟩ : Fin 16)
    simpa only [deficit340025_full_inr w hsum, MathFleetVegaCap.capacity_fin0_inr] using h

theorem deficit340025_capacity5_cap (w : V → ℝ)
    (hsum : (∑ z : V, w z) = 1)
    (hd : ∀ z : V, degree w z ≤ 13601 / 40000)
    (ht : 1 - deficit340025 w 5 - deficit340025 w 14 - deficit340025 w 15 ≤ 3 / 128) :
    ∀ z, w z ≤ MathFleetVegaCap.capacityProfile5 (deficit340025 w 5) (deficit340025 w 14 - deficit340025 w 15) z := by
  intro z
  have hp := deficit340025_nonneg w hd
  have hs := deficit340025_sum w hsum
  rcases z with q | q
  · have h := MathFleetVegaDegree34.full_weight_capacity5_cap (deficit340025 w) hp hs ht
      (⟨q.val, by exact Nat.lt_trans q.isLt (by decide)⟩ : Fin 16)
    simpa only [deficit340025_full_inl w hsum, MathFleetVegaCap.capacity_fin5_inl] using h
  · have h := MathFleetVegaDegree34.full_weight_capacity5_cap (deficit340025 w) hp hs ht
      (⟨8 + q.val, by have hq := q.isLt; omega⟩ : Fin 16)
    simpa only [deficit340025_full_inr w hsum, MathFleetVegaCap.capacity_fin5_inr] using h

theorem degree340025_graph_gap (w : V → ℝ) (hsum : (∑ z : V, w z) = 1) :
    MathFleetVegaDegree34.gapNew (deficit340025 w) =
      (2 / 25) * (w (R 2) + w (R 5)) -
      (1 - 2 * mass w base0) * (w (R 2) * w (R 3) + w (R 5) * w (R 0)) -
      (1 - 2 * mass w base5) * (w (R 2) * w (R 1) + w (R 5) * w (R 4)) := by
  unfold MathFleetVegaDegree34.gapNew
  rw [← MathFleetVegaDegree34.full_weight_8, ← MathFleetVegaDegree34.full_weight_9,
    ← MathFleetVegaDegree34.full_weight_10, ← MathFleetVegaDegree34.full_weight_11,
    ← MathFleetVegaDegree34.full_weight_12, ← MathFleetVegaDegree34.full_weight_13]
  rw [deficit340025_weight8 w hsum, deficit340025_weight9 w hsum,
    deficit340025_weight10 w hsum, deficit340025_weight11 w hsum,
    deficit340025_weight12 w hsum, deficit340025_weight13 w hsum,
    deficit340025_degree0, deficit340025_degree5,
    mass_base0_degree, mass_base5_degree]

theorem sparse_mask_of_cap_pair (w : V → ℝ) (hsum : (∑ z : V, w z) = 1)
    (hpair : ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * (MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) +
        MathFleetVegaCap.Q (fun z => w z - MathFleetVegaCap.choose w I j z)) < 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1 / 2 ∧ 1 / 2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  obtain ⟨I, j, hj, hI, hc, hp⟩ := hpair
  have hQ : ∀ f : V → ℝ, MathFleetVegaCap.Q f = Q f := by
    intro f
    rw [MathFleetVegaCap.Q_expansion, Q_expansion]
  rw [hQ, hQ] at hp
  exact MathFleetVegaMasks.sparse_mask_of_pair w hsum Q I j hj hI hc (le_of_lt hp)

theorem degree340025_sparse_mask (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z : V, w z) = 1)
    (hd : ∀ z : V, degree w z ≤ 13601 / 40000) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1 / 2 ∧ 1 / 2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  let p := deficit340025 w
  have hp : ∀ i, 0 ≤ p i := deficit340025_nonneg w hd
  have hs : (∑ i, p i) = 1 := deficit340025_sum w hsum
  have hple : ∀ i, p i ≤ 1 := by
    intro i
    have h : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp j) (Finset.mem_univ i)
    simpa only [hs] using h
  have hm0 : mass w base0 ≤ 1 / 2 := by
    rw [mass_base0_degree]
    linarith only [hd (L 0)]
  have hm5 : mass w base5 ≤ 1 / 2 := by
    rw [mass_base5_degree]
    linarith only [hd (L 5)]
  by_cases hc0 : 1 / 2 - mass w base0 ≤ w (R 2) + w (R 5)
  · by_cases hc5 : 1 / 2 - mass w base5 ≤ w (R 2) + w (R 5)
    · by_cases hneg : MathFleetVegaDegree34.gapNew p < 0
      · obtain ⟨ht, hrmin, hrmax⟩ := MathFleetVegaDegree34.gap_new_negative_region p hp hs hneg
        have hcap := deficit340025_core_cap w hsum hd ht hrmin hrmax
        exact sparse_mask_of_cap_pair w hsum
          (MathFleetVegaCap.core_profile_pair w (p 0 - p 5) hw hsum hrmin hrmax hcap)
      · have hgap : 0 ≤ MathFleetVegaDegree34.gapNew (deficit340025 w) := le_of_not_gt hneg
        rw [degree340025_graph_gap w hsum] at hgap
        have hpoly :
            (1 - 2 * mass w base0) * (w (R 2) * w (R 3) + w (R 5) * w (R 0)) +
            (1 - 2 * mass w base5) * (w (R 2) * w (R 1) + w (R 5) * w (R 4)) ≤
              (2 / 25) * (w (R 2) + w (R 5)) := by linarith only [hgap]
        have hr := degree340025_slot_bound w hsum hd
        have hrpos : 0 < w (R 2) + w (R 5) := by linarith only [hr]
        by_cases h0 : 50 * (1 / 2 - mass w base0) *
            (w (R 2) * w (R 3) + w (R 5) * w (R 0)) ≤ w (R 2) + w (R 5)
        · rcases base0_weighted_energies w with ⟨hE1, hE2, hE3, hE4⟩
          exact two_slot_weighted_sparse w base0 (R 2) (R 5) (w (R 3)) (w (R 0))
            (by decide) (by decide) (by decide) hm0 (hw _) (hw _) hrpos
            hc0 h0 hE1 hE2 hE3 hE4
        · have h5 : 50 * (1 / 2 - mass w base5) *
              (w (R 2) * w (R 1) + w (R 5) * w (R 4)) ≤ w (R 2) + w (R 5) := by
            nlinarith only [hpoly, lt_of_not_ge h0]
          rcases base5_weighted_energies w with ⟨hE1, hE2, hE3, hE4⟩
          exact two_slot_weighted_sparse w base5 (R 2) (R 5) (w (R 1)) (w (R 4))
            (by decide) (by decide) (by decide) hm5 (hw _) (hw _) hrpos
            hc5 h5 hE1 hE2 hE3 hE4
    · have hf : MathFleetVegaDegree34.newWeight p 10 + MathFleetVegaDegree34.newWeight p 13 <
          1 / 2 - MathFleetVegaDegree34.newDegree5 p := by
        dsimp only [p]
        rw [← MathFleetVegaDegree34.full_weight_10, ← MathFleetVegaDegree34.full_weight_13,
          deficit340025_weight10 w hsum, deficit340025_weight13 w hsum,
          deficit340025_degree5, ← mass_base5_degree]
        exact lt_of_not_ge hc5
      have ht := MathFleetVegaDegree34.capacity_failure5_region p hp hs hf
      have hcap := deficit340025_capacity5_cap w hsum hd ht
      exact sparse_mask_of_cap_pair w hsum
        (MathFleetVegaCap.capacity_profile5_pair w (p 5) (p 14 - p 15) hw hsum (hple 5) hcap)
  · have hf : MathFleetVegaDegree34.newWeight p 10 + MathFleetVegaDegree34.newWeight p 13 <
        1 / 2 - MathFleetVegaDegree34.newDegree0 p := by
      dsimp only [p]
      rw [← MathFleetVegaDegree34.full_weight_10, ← MathFleetVegaDegree34.full_weight_13,
        deficit340025_weight10 w hsum, deficit340025_weight13 w hsum,
        deficit340025_degree0, ← mass_base0_degree]
      exact lt_of_not_ge hc0
    have ht := MathFleetVegaDegree34.capacity_failure0_region p hp hs hf
    have hcap := deficit340025_capacity0_cap w hsum hd ht
    exact sparse_mask_of_cap_pair w hsum
      (MathFleetVegaCap.capacity_profile0_pair w (p 0) (p 14 - p 15) hw hsum (hple 0) hcap)

end MathFleetVegaStructure


namespace MathFleetHeavyVertex

theorem heavy_vertex_fractional
    {W : Type*} [Fintype W] [DecidableEq W]
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z : W, w z) = 1)
    (hind : ∀ I : Finset W, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : W) (hv : 17 / 80 ≤ w v) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧
      25 * (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  have hloop : ∀ z, ¬ R z z := by
    intro z hz
    exact hTF z z z hz hz hz
  have hvhi : w v ≤ 2 / 5 := by
    have h := hind {v} (by
      intro x hx y hy
      have hxv : x = v := Finset.mem_singleton.mp hx
      have hyv : y = v := Finset.mem_singleton.mp hy
      subst x
      subst y
      exact hloop v)
    simpa using h
  let N : Finset W := Finset.univ.filter (R v)
  let S : Finset W := Finset.univ.filter (fun z => z ≠ v ∧ ¬ R v z)
  have hvS : v ∉ S := by simp [S]
  have hNind : ∀ x ∈ N, ∀ y ∈ N, ¬ R x y := by
    intro x hx y hy
    exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2)
      (Finset.mem_filter.mp hy).2
  have hNm : (∑ z ∈ N, w z) ≤ 2 / 5 := hind N hNind
  let M : ℝ := ∑ z ∈ S, w z
  let h : ℝ := 1 / 2 - w v
  have hpart : w v + (∑ z ∈ N, w z) + M = 1 := by
    have hs :
        (∑ z : W, w z) =
          ∑ z : W, ((if z = v then w v else 0) +
            (if R v z then w z else 0) +
            (if z ≠ v ∧ ¬ R v z then w z else 0)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = v
      · subst z
        simp [hloop v]
      · by_cases hr : R v z <;> simp [hz, hr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hs' : (∑ z : W, w z) = w v + (∑ z ∈ N, w z) + M := by
      simpa [N, S, M, Finset.sum_filter] using hs
    linarith only [hs', hsum]
  have hMlo : 3 / 5 - w v ≤ M := by linarith only [hpart, hNm]
  have hMpos : 0 < M := by linarith only [hMlo, hvhi]
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hvhi]
  have hhM : h ≤ M := by dsimp [h]; linarith only [hMlo]
  have hhhi : h ≤ 23 / 80 := by dsimp [h]; linarith only [hv]
  have hratio : 31 * (2 / 5 - w v) ≤ 15 * M := by
    linarith only [hMlo, hv]
  let dS : W → ℝ := fun u => ∑ y ∈ S, if R u y then w y else 0
  have hdS : ∀ u ∈ S, dS u ≤ 2 / 5 - w v := by
    intro u hu
    let T : Finset W := S.filter (R u)
    have hvT : v ∉ T := by simp only [T, Finset.mem_filter]; tauto
    have hTind : ∀ x ∈ insert v T, ∀ y ∈ insert v T, ¬ R x y := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxv | hxT
      · subst x
        rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          exact hloop v
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyT).1).2.2
      · rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          intro hxy
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxT).1).2.2
            (hSymm x v hxy)
        · exact hTF x u y (hSymm u x (Finset.mem_filter.mp hxT).2)
            (Finset.mem_filter.mp hyT).2
    have hbound := hind (insert v T) hTind
    have hmass : (∑ z ∈ insert v T, w z) = w v + dS u := by
      rw [Finset.sum_insert hvT]
      simp only [T, dS, Finset.sum_filter]
    rw [hmass] at hbound
    linarith only [hbound]
  let E : ℝ := ∑ u ∈ S, ∑ y ∈ S, if R u y then w u * w y else 0
  have hE : E ≤ M * (2 / 5 - w v) := by
    calc
      E = ∑ u ∈ S, w u * dS u := by
        apply Finset.sum_congr rfl
        intro u _
        dsimp [dS]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hr : R u y <;> simp [hr]
      _ ≤ ∑ u ∈ S, w u * (2 / 5 - w v) := by
        apply Finset.sum_le_sum
        intro u hu
        exact mul_le_mul_of_nonneg_left (hdS u hu) (hw u)
      _ = M * (2 / 5 - w v) := by rw [← Finset.sum_mul]
  let c : ℝ := h / M
  have hc0 : 0 ≤ c := div_nonneg hh0 (le_of_lt hMpos)
  have hc1 : c ≤ 1 := (div_le_one hMpos).mpr hhM
  have hcm : c * M = h := div_mul_cancel₀ _ (ne_of_gt hMpos)
  let s : W → ℝ := fun z => if z = v then w v else if z ∈ S then c * w z else 0
  have hsbound : ∀ z, 0 ≤ s z ∧ s z ≤ w z := by
    intro z
    by_cases hz : z = v
    · subst z
      simp only [s, if_pos rfl]
      exact ⟨hw v, le_refl _⟩
    · by_cases hzS : z ∈ S
      · simp only [s, if_neg hz, if_pos hzS]
        refine ⟨mul_nonneg hc0 (hw z), ?_⟩
        have hle := mul_le_mul_of_nonneg_right hc1 (hw z)
        simpa only [one_mul] using hle
      · simp only [s, if_neg hz, if_neg hzS]
        exact ⟨le_refl _, hw z⟩
  have hfilter : Finset.univ.filter (fun z : W => z ∈ S) = S := by
    ext z
    simp
  have hssum : (∑ z : W, s z) = 1 / 2 := by
    have heq : ∀ z, s z =
        (if z = v then w v else 0) + (if z ∈ S then c * w z else 0) := by
      intro z
      by_cases hz : z = v
      · subst z
        simp [s, hvS]
      · simp [s, hz]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    have hsingle : (∑ z : W, if z = v then w v else 0) = w v := by simp
    rw [hsingle, ← Finset.sum_filter, hfilter, ← Finset.mul_sum]
    change w v + c * M = 1 / 2
    rw [hcm]
    dsimp [h]
    ring
  have hQ : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) = c ^ 2 * E := by
    have hterm : ∀ x y : W,
        (if R x y then s x * s y else 0) =
        if x ∈ S then if y ∈ S then c ^ 2 * (if R x y then w x * w y else 0)
          else 0 else 0 := by
      intro x y
      by_cases hr : R x y
      · by_cases hx : x = v
        · subst x
          have hy : y ≠ v := by
            intro hy
            subst y
            exact hloop v hr
          have hyS : y ∉ S := by
            intro hyS
            exact (Finset.mem_filter.mp hyS).2.2 hr
          simp [s, hr, hy, hyS, hvS]
        · by_cases hy : y = v
          · subst y
            have hxS : x ∉ S := by
              intro hxS
              exact (Finset.mem_filter.mp hxS).2.2 (hSymm x v hr)
            simp [s, hr, hx, hxS, hvS]
          · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S <;>
              simp [s, hr, hx, hy, hxS, hyS] <;> ring
      · simp [hr]
    simp_rw [hterm]
    have hinner : ∀ x : W,
        (∑ y : W, if x ∈ S then if y ∈ S then
          c ^ 2 * (if R x y then w x * w y else 0) else 0 else 0) =
        if x ∈ S then c ^ 2 * (∑ y ∈ S, if R x y then w x * w y else 0) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [if_pos hx]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
      · simp [hx]
    simp_rw [hinner]
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  refine ⟨s, hsbound, hssum, ?_⟩
  set q : ℝ := ∑ x : W, ∑ y : W, if R x y then s x * s y else 0
  have hq : q ≤ c ^ 2 * (M * (2 / 5 - w v)) := by
    rw [show q = c ^ 2 * E from hQ]
    exact mul_le_mul_of_nonneg_left hE (sq_nonneg c)
  have hqM : q * M ≤ h ^ 2 * (2 / 5 - w v) := by
    have hm := mul_le_mul_of_nonneg_right hq (le_of_lt hMpos)
    have heq : (c ^ 2 * (M * (2 / 5 - w v))) * M =
        h ^ 2 * (2 / 5 - w v) := by
      calc
        _ = (c * M) ^ 2 * (2 / 5 - w v) := by ring
        _ = _ := by rw [hcm]
    simpa only [heq] using hm
  have hratio' := mul_le_mul_of_nonneg_left hratio (sq_nonneg h)
  have hq31M : (31 * q) * M ≤ (15 * h ^ 2) * M := by
    nlinarith only [hqM, hratio']
  have hq31 : 31 * q ≤ 15 * h ^ 2 := by
    by_contra hn
    have hpos := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hMpos
    nlinarith only [hq31M, hpos]
  have hhprod : 0 ≤ (23 / 80 - h) * (23 / 80 + h) :=
    mul_nonneg (sub_nonneg.mpr hhhi) (by linarith only [hh0])
  change 25 * q ≤ 1
  nlinarith only [hq31, hhprod]

end MathFleetHeavyVertex


/- The transfer lemma follows the public canonical reduction
reductions/Erdos128.erdos_128.R2.H2.R2.H2.R1.lean in
lefttosolve2/open-math-agents, blob c5c9fd124572d254e51a44405c02ad61b0c47f03.
The rounding induction adapts its unit-capacity argument to arbitrary
vertex capacities and stops when at most one coordinate is strictly between
zero and its capacity. -/

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def Q {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * f y else 0

lemma quad_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then f y else 0) ≤
      (∑ y : V, if G.Adj v y then f y else 0)) :
    (∑ x : V, ∑ y : V, if G.Adj x y then
        (if x = u then f u + t else if x = v then f v - t else f x) *
        (if y = u then f u + t else if y = v then f v - t else f y) else 0) ≤
      ∑ x : V, ∑ y : V, if G.Adj x y then f x * f y else 0 := by
  let δ : V → ℝ := fun x => if x = u then t else if x = v then -t else 0
  have hf' : ∀ x, (if x = u then f u + t else if x = v then f v - t else f x) =
      f x + δ x := by
    intro x
    by_cases h1 : x = u
    · subst h1
      simp only [δ, ite_true]
    · by_cases h2 : x = v
      · subst h2
        simp only [δ, if_neg h1, ite_true]
        ring
      · simp only [δ, if_neg h1, if_neg h2, add_zero]
  simp_rw [hf']
  have hexp : ∀ x y : V,
      (if G.Adj x y then (f x + δ x) * (f y + δ y) else 0) =
      (if G.Adj x y then f x * f y else 0) +
      (if G.Adj x y then δ x * f y else 0) +
      (if G.Adj x y then f x * δ y else 0) +
      (if G.Adj x y then δ x * δ y else 0) := by
    intro x y
    split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hterm1 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * f y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    have h1 : ∀ x : V, (∑ y : V, if G.Adj x y then δ x * f y else 0) =
        δ x * (∑ y : V, if G.Adj x y then f y else 0) := by
      intro x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    simp_rw [h1]
    have hsplit : ∑ x : V, δ x * (∑ y : V, if G.Adj x y then f y else 0) =
        ∑ x ∈ ({u, v} : Finset V), δ x *
          (∑ y : V, if G.Adj x y then f y else 0) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      simp only [δ, if_neg hx.1, if_neg hx.2, zero_mul]
    rw [hsplit, Finset.sum_pair huv]
    simp only [δ, ite_true, if_neg huv.symm]
    ring
  have hterm2 : (∑ x : V, ∑ y : V, if G.Adj x y then f x * δ y else 0) =
      t * ((∑ y : V, if G.Adj u y then f y else 0) -
        (∑ y : V, if G.Adj v y then f y else 0)) := by
    rw [Finset.sum_comm]
    have hcomm : ∀ y x : V, (if G.Adj x y then f x * δ y else 0) =
        (if G.Adj y x then δ y * f x else 0) := by
      intro y x
      by_cases h : G.Adj x y
      · rw [if_pos h, if_pos h.symm, mul_comm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    simp_rw [hcomm]
    exact hterm1
  have hterm3 : (∑ x : V, ∑ y : V, if G.Adj x y then δ x * δ y else 0) ≤ 0 := by
    have hsplit : ∑ x : V, ∑ y : V, (if G.Adj x y then δ x * δ y else 0) =
        ∑ x ∈ ({u, v} : Finset V), ∑ y ∈ ({u, v} : Finset V),
          (if G.Adj x y then δ x * δ y else 0) := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ u ∧ x ≠ v := by
          simpa [Finset.mem_sdiff, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => ?_
        simp only [δ, if_neg hx'.1, if_neg hx'.2, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        simp only [δ, if_neg hy.1, if_neg hy.2, mul_zero, ite_self]
    rw [hsplit, Finset.sum_pair huv, Finset.sum_pair huv, Finset.sum_pair huv]
    simp only [G.loopless.irrefl, ite_false, zero_add, add_zero, δ, ite_true, if_neg huv.symm]
    by_cases h : G.Adj u v
    · rw [if_pos h, if_pos h.symm]
      nlinarith
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      linarith
  nlinarith

theorem bounded_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ Q G g ≤ Q G f ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ Q G k ≤ Q G g ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then g y else 0) ≤
              (∑ y : V, if G.Adj v y then g y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then g y else 0)
          (∑ y : V, if G.Adj b y then g y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' ≤ Q G g := by
        simpa only [Q, g'] using quad_shift_le G g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem one_partial_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (w g : V → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ w x)
    (hsum : (∑ x, g x) = 1 / 2)
    (hcard : (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) = g := by
  classical
  let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
  obtain ⟨j, hjcover⟩ : ∃ j : V, ∀ z ∈ F, z = j := by
    by_cases hF : F.Nonempty
    · obtain ⟨j, hj⟩ := hF
      refine ⟨j, ?_⟩
      intro z hz
      by_contra hne
      have hbig : 1 < F.card := Finset.one_lt_card.mpr ⟨z, hz, j, hj, hne⟩
      dsimp only [F] at hbig
      omega
    · refine ⟨Classical.arbitrary V, ?_⟩
      intro z hz
      exact (hF ⟨z, hz⟩).elim
  let I := Finset.univ.filter (fun z : V => g z = w z ∧ z ≠ j)
  have hj : j ∉ I := by simp [I]
  have hIg : ∀ z ∈ I, g z = w z := by
    intro z hz
    exact (Finset.mem_filter.mp hz).2.1
  have hzero : ∀ z : V, z ∉ I → z ≠ j → g z = 0 := by
    intro z hz hzj
    have hne : g z ≠ w z := by
      intro he
      exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hzj⟩)
    by_cases hpos : 0 < g z
    · have hlt : g z < w z := by
        rcases lt_or_eq_of_le (hg z).2 with hlt | he
        · exact hlt
        · exact (hne he).elim
      exact (hzj (hjcover z (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hpos, hlt⟩))).elim
    · exact le_antisymm (le_of_not_gt hpos) (hg z).1
  have hsupport : (∑ z ∈ insert j I, g z) = (∑ z : V, g z) := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro z hzuniv hz
    have hz' : z ≠ j ∧ z ∉ I := by
      simpa only [Finset.mem_insert, not_or] using hz
    exact hzero z hz'.2 hz'.1
  have hsplit : (∑ z : V, g z) = g j + (∑ z ∈ I, w z) := by
    rw [← hsupport, Finset.sum_insert hj]
    congr 1
    exact Finset.sum_congr rfl hIg
  have hres : 1 / 2 - (∑ z ∈ I, w z) = g j := by
    linarith only [hsum, hsplit]
  have hmass : (∑ z ∈ I, w z) ≤ 1 / 2 := by
    linarith only [hsum, hsplit, (hg j).1]
  refine ⟨I, j, hj, hmass, ?_, ?_⟩
  · rw [hres]
    exact (hg j).2
  · funext z
    by_cases hz : z ∈ I
    · simp only [if_pos hz]
      exact (hIg z hz).symm
    · by_cases hzj : z = j
      · subst z
        simp only [if_neg hj, ite_true, hres]
      · simp only [if_neg hz, if_neg hzj]
        exact (hzero z hz hzj).symm

theorem half_to_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) ≤ Q G s := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq] using hgquad

end MathFleetFractionalRounding

namespace MathFleetHeavyVertex

theorem heavy_vertex_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : 17 / 80 ≤ w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := heavy_vertex_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v hv
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

end MathFleetHeavyVertex


/-! Five-cycle incidences used in the near-cycle weighted-half argument.
The only exhaustive checks range over subsets of five indices or ten oriented
full-pair / pivot assignments. Graph arguments are generic for finite
triangle-free symmetric relations with a labelled induced five-cycle. -/

namespace MathFleetC5Incidence

abbrev C := Fin 5
abbrev K := Fin 5 × Bool

def cycAdj (i j : C) : Prop := j = i + 1 ∨ i = j + 1

instance : DecidableRel cycAdj := fun i j => by
  unfold cycAdj
  infer_instance

def pat (i : C) : Finset C := Finset.univ.filter (cycAdj i)

def full (k : K) : Finset C := {k.1, k.1 + 2}

def pivot (k : K) : C := if k.2 then k.1 + 4 else k.1 + 3

def selected (T : Finset C) (k : K) : Prop := Disjoint T (full k)

instance (T : Finset C) (k : K) : Decidable (selected T k) := by
  unfold selected
  infer_instance

theorem pat_injective : ∀ i j : C, pat i = pat j → i = j := by decide

theorem pat_card : ∀ i : C, (pat i).card = 2 := by decide

theorem pat_common_self : ∀ i : C, i + 1 ∈ pat i := by decide

theorem pat_common_plus_two : ∀ i : C, i + 1 ∈ pat (i + 2) := by decide

theorem full_independent :
    ∀ k : K, ∀ i ∈ full k, ∀ j ∈ full k, ¬ cycAdj i j := by decide

theorem pivot_outside_full : ∀ k : K, pivot k ∉ full k := by decide

theorem pivot_one_full_neighbor :
    ∀ k : K, ((full k).filter (cycAdj (pivot k))).card = 1 := by decide

theorem independent_pattern_cases :
    ∀ T : Finset C, (∀ i ∈ T, ∀ j ∈ T, ¬ cycAdj i j) →
      (∃ i : C, T = pat i) ∨ T.card ≤ 1 := by decide

theorem empty_pattern_selected_ten :
    (Finset.univ.filter (selected (∅ : Finset C))).card = 10 := by decide

theorem singleton_pattern_selected_six :
    ∀ i : C, (Finset.univ.filter (selected ({i} : Finset C))).card = 6 := by decide

theorem all_assignment_count : Fintype.card K = 10 := by decide

theorem literal_full_count :
    ∀ i : C, (Finset.univ.filter (fun k : K => i ∈ full k)).card = 4 := by decide

theorem literal_pivot_count :
    ∀ i : C, (Finset.univ.filter (fun k : K => pivot k = i)).card = 2 := by decide

theorem small_pattern_selected_six :
    ∀ T : Finset C, T.card ≤ 1 →
      6 ≤ (Finset.univ.filter (selected T)).card := by decide

theorem small_pattern_selected_pivot_two :
    ∀ T : Finset C, T.card ≤ 1 →
      (Finset.univ.filter (fun k : K => selected T k ∧ pivot k ∈ T)).card ≤ 2 := by decide

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def pattern (v : W) : Finset C := Finset.univ.filter (fun i => R v (c i))

def twin (i : C) : Finset W := Finset.univ.filter (fun v => pattern R c v = pat i)

def bad : Finset W := Finset.univ.filter (fun v => ∀ i : C, pattern R c v ≠ pat i)

theorem pattern_mem {v : W} {i : C} :
    i ∈ pattern R c v ↔ R v (c i) := by
  simp [pattern]

theorem twin_mem {v : W} {i : C} :
    v ∈ twin R c i ↔ pattern R c v = pat i := by
  simp [twin]

theorem bad_mem {v : W} :
    v ∈ bad R c ↔ ∀ i : C, pattern R c v ≠ pat i := by
  simp [bad]

theorem pattern_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (v : W) : ∀ i ∈ pattern R c v, ∀ j ∈ pattern R c v, ¬ cycAdj i j := by
  intro i hi j hj hij
  exact hTF (c i) v (c j)
    (hSymm v (c i) ((pattern_mem R c).mp hi))
    ((pattern_mem R c).mp hj) ((hcycle i j).mpr hij)

theorem literal_mem_twin
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (i : C) : c i ∈ twin R c i := by
  apply (twin_mem R c).mpr
  ext j
  simpa only [pattern_mem, pat, Finset.mem_filter, Finset.mem_univ, true_and]
    using hcycle i j

theorem literal_not_bad
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (i : C) : c i ∉ bad R c := by
  intro hb
  exact (bad_mem R c).mp hb i
    ((twin_mem R c).mp (literal_mem_twin R c hcycle i))

theorem twin_classes_disjoint {i j : C} (hij : i ≠ j) :
    Disjoint (twin R c i) (twin R c j) := by
  apply Finset.disjoint_left.mpr
  intro v hi hj
  exact hij (pat_injective i j (((twin_mem R c).mp hi).symm.trans ((twin_mem R c).mp hj)))

theorem bad_disjoint_twin (i : C) : Disjoint (bad R c) (twin R c i) := by
  apply Finset.disjoint_left.mpr
  intro v hb ht
  exact (bad_mem R c).mp hb i ((twin_mem R c).mp ht)

theorem twin_adj_of_pat {i j : C} {v : W} (hv : v ∈ twin R c i) (hj : j ∈ pat i) :
    R v (c j) := by
  apply (pattern_mem R c).mp
  rw [(twin_mem R c).mp hv]
  exact hj

theorem twin_union_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (i : C) : ∀ x ∈ twin R c i ∪ twin R c (i + 2),
      ∀ y ∈ twin R c i ∪ twin R c (i + 2), ¬ R x y := by
  have hneighbor : ∀ v ∈ twin R c i ∪ twin R c (i + 2), R v (c (i + 1)) := by
    intro v hv
    rcases Finset.mem_union.mp hv with h | h
    · exact twin_adj_of_pat R c h (pat_common_self i)
    · exact twin_adj_of_pat R c h (pat_common_plus_two i)
  intro x hx y hy
  exact hTF x (c (i + 1)) y (hneighbor x hx)
    (hSymm y (c (i + 1)) (hneighbor y hy))

theorem twin_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (i : C) : ∀ x ∈ twin R c i, ∀ y ∈ twin R c i, ¬ R x y := by
  intro x hx y hy
  exact twin_union_independent R c hSymm hTF i x (Finset.mem_union_left _ hx)
    y (Finset.mem_union_left _ hy)

theorem bad_pattern_card
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) : (pattern R c v).card ≤ 1 := by
  rcases independent_pattern_cases (pattern R c v)
      (pattern_independent R c hSymm hTF hcycle v) with h | h
  · obtain ⟨i, hi⟩ := h
    exact False.elim ((bad_mem R c).mp hv i hi)
  · exact h

theorem bad_selected_six
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) :
    6 ≤ (Finset.univ.filter (selected (pattern R c v))).card :=
  small_pattern_selected_six _ (bad_pattern_card R c hSymm hTF hcycle hv)

theorem bad_selected_pivot_two
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {v : W} (hv : v ∈ bad R c) :
    (Finset.univ.filter (fun k : K =>
      selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)).card ≤ 2 :=
  small_pattern_selected_pivot_two _ (bad_pattern_card R c hSymm hTF hcycle hv)

theorem selected_no_full_neighbor {v : W} {k : K}
    (h : selected (pattern R c v) k) {i : C} (hi : i ∈ full k) : ¬ R v (c i) := by
  intro hr
  exact Finset.disjoint_left.mp h ((pattern_mem R c).mpr hr) hi

end MathFleetC5Incidence

/- Double-count the selected bad mass over the ten assignments. -/
namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

theorem bool_sum_false_true (f : Bool → ℝ) :
    (∑ b : Bool, f b) = f false + f true := by
  have hu : (Finset.univ : Finset Bool) = {false, true} := by decide
  rw [hu]
  simp

theorem assignment_sum_as_ten (f : K → ℝ) :
    (∑ k : K, f k) = ∑ i : C, (f (i, false) + f (i, true)) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  exact bool_sum_false_true (fun b => f (i, b))

theorem weighted_assignment_count
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)] :
    (∑ k : K, ∑ v ∈ B, if P v k then w v else 0) =
      ∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

theorem weighted_assignment_six
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)]
    (hcount : ∀ v ∈ B, 6 ≤ (Finset.univ.filter (P v)).card) :
    3 * (∑ v ∈ B, w v) / 5 ≤
      (∑ i : C, ((∑ v ∈ B, if P v (i, false) then w v else 0) +
                 (∑ v ∈ B, if P v (i, true) then w v else 0))) / 10 := by
  classical
  have h :
      6 * (∑ v ∈ B, w v) ≤ ∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hn : (6 : ℝ) ≤ ((Finset.univ.filter (P v)).card : ℝ) := by
      exact_mod_cast hcount v hv
    exact mul_le_mul_of_nonneg_right hn (hw v)
  rw [← weighted_assignment_count B w P] at h
  rw [assignment_sum_as_ten] at h
  linarith only [h]

theorem weighted_assignment_two
    {W : Type*} [Fintype W] [DecidableEq W]
    (B : Finset W) (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    (P : W → K → Prop) [∀ v, DecidablePred (P v)]
    (hcount : ∀ v ∈ B, (Finset.univ.filter (P v)).card ≤ 2) :
    (∑ i : C, ((∑ v ∈ B, if P v (i, false) then w v else 0) +
                (∑ v ∈ B, if P v (i, true) then w v else 0))) / 10 ≤
      (∑ v ∈ B, w v) / 5 := by
  classical
  have h :
      (∑ v ∈ B, ((Finset.univ.filter (P v)).card : ℝ) * w v) ≤
        2 * (∑ v ∈ B, w v) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    have hn : ((Finset.univ.filter (P v)).card : ℝ) ≤ 2 := by
      exact_mod_cast hcount v hv
    exact mul_le_mul_of_nonneg_right hn (hw v)
  rw [← weighted_assignment_count B w P] at h
  rw [assignment_sum_as_ten] at h
  linarith only [h]

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def badChosen (k : K) : Finset W :=
  (bad R c).filter (fun v => selected (pattern R c v) k)

def badChosenPivot (k : K) : Finset W :=
  (bad R c).filter (fun v =>
    selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)

theorem bad_chosen_mass_mean
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) :
    3 * (∑ v ∈ bad R c, w v) / 5 ≤
      (∑ i : C, ((∑ v ∈ badChosen R c (i, false), w v) +
                 (∑ v ∈ badChosen R c (i, true), w v))) / 10 := by
  classical
  have h := weighted_assignment_six (bad R c) w hw
    (fun v k => selected (pattern R c v) k)
    (fun v hv => bad_selected_six R c hSymm hTF hcycle hv)
  simpa only [badChosen, Finset.sum_filter] using h

theorem bad_chosen_pivot_mass_mean
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) :
    (∑ i : C, ((∑ v ∈ badChosenPivot R c (i, false), w v) +
                (∑ v ∈ badChosenPivot R c (i, true), w v))) / 10 ≤
      (∑ v ∈ bad R c, w v) / 5 := by
  classical
  have h := weighted_assignment_two (bad R c) w hw
    (fun v k => selected (pattern R c v) k ∧ pivot k ∈ pattern R c v)
    (fun v hv => bad_selected_pivot_two R c hSymm hTF hcycle hv)
  simpa only [badChosenPivot, Finset.sum_filter] using h

end
end MathFleetC5Incidence

namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def fullClass (k : K) : Finset W := twin R c k.1 ∪ twin R c (k.1 + 2)

def literalSet : Finset W := Finset.univ.image c

def extraTwins : Finset W := Finset.univ.filter (fun v =>
  (∃ i : C, v ∈ twin R c i) ∧ v ∉ literalSet c)

def endpoint (k : K) : C := if k.2 then k.1 else k.1 + 2

theorem plus_two_ne : ∀ i : C, i ≠ i + 2 := by decide

theorem pivot_not_index_full :
    ∀ k : K, pivot k ≠ k.1 ∧ pivot k ≠ k.1 + 2 := by decide

theorem pivot_cross_endpoint :
    ∀ k : K, ∀ i ∈ full k, pivot k ∈ pat i → i = endpoint k := by decide

theorem fullClass_index {k : K} {v : W} (hv : v ∈ fullClass R c k) :
    ∃ i ∈ full k, v ∈ twin R c i := by
  rcases Finset.mem_union.mp hv with h | h
  · exact ⟨k.1, by simp [full], h⟩
  · exact ⟨k.1 + 2, by simp [full], h⟩

theorem full_mass (w : W → ℝ) (k : K) :
    (∑ v ∈ fullClass R c k, w v) =
      (∑ v ∈ twin R c k.1, w v) + (∑ v ∈ twin R c (k.1 + 2), w v) := by
  exact Finset.sum_union (twin_classes_disjoint R c (plus_two_ne k.1))

theorem fullClass_independent
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (k : K) : ∀ x ∈ fullClass R c k, ∀ y ∈ fullClass R c k, ¬ R x y :=
  twin_union_independent R c hSymm hTF k.1

theorem full_chosen_disjoint (k : K) :
    Disjoint (fullClass R c k) (badChosen R c k) := by
  apply Finset.disjoint_left.mpr
  intro v hv hb
  obtain ⟨i, _, hi⟩ := fullClass_index R c hv
  exact Finset.disjoint_left.mp (bad_disjoint_twin R c i)
    (Finset.mem_filter.mp hb).1 hi

theorem pivot_not_fullClass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (k : K) : c (pivot k) ∉ fullClass R c k := by
  intro hv
  have hp := literal_mem_twin R c hcycle (pivot k)
  rcases Finset.mem_union.mp hv with h | h
  · exact Finset.disjoint_left.mp
      (twin_classes_disjoint R c (pivot_not_index_full k).1) hp h
  · exact Finset.disjoint_left.mp
      (twin_classes_disjoint R c (pivot_not_index_full k).2) hp h

theorem pivot_not_badChosen
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (k : K) : c (pivot k) ∉ badChosen R c k := by
  intro hb
  exact literal_not_bad R c hcycle (pivot k) (Finset.mem_filter.mp hb).1

theorem bad_to_full_subset_extra
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (fullClass R c k).filter (R b) ⊆ extraTwins R c := by
  intro v hv
  obtain ⟨hvF, hbv⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hiFull, hiTwin⟩ := fullClass_index R c hvF
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ⟨⟨i, hiTwin⟩, ?_⟩⟩
  intro hvLit
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvLit
  subst v
  have heq : j = i := by
    apply pat_injective
    exact ((twin_mem R c).mp (literal_mem_twin R c hcycle j)).symm.trans
      ((twin_mem R c).mp hiTwin)
  subst j
  exact selected_no_full_neighbor R c (Finset.mem_filter.mp hb).2 hiFull hbv

theorem bad_to_full_mass_le
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (∑ x ∈ fullClass R c k, if R b x then w x else 0) ≤
      ∑ x ∈ extraTwins R c, w x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (bad_to_full_subset_extra R c hcycle hb) (fun v _ _ => hw v)

theorem pivot_to_full_subset_endpoint
    (hSymm : ∀ x y, R x y → R y x)
    (k : K) :
    (fullClass R c k).filter (R (c (pivot k))) ⊆ twin R c (endpoint k) := by
  intro v hv
  obtain ⟨hvF, hpv⟩ := Finset.mem_filter.mp hv
  obtain ⟨i, hiFull, hiTwin⟩ := fullClass_index R c hvF
  have hpi : pivot k ∈ pat i := by
    rw [← (twin_mem R c).mp hiTwin]
    exact (pattern_mem R c).mpr (hSymm _ _ hpv)
  have heq := pivot_cross_endpoint k i hiFull hpi
  simpa only [heq] using hiTwin

theorem pivot_to_full_mass_le
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (k : K) :
    (∑ x ∈ fullClass R c k, if R (c (pivot k)) x then w x else 0) ≤
      ∑ x ∈ twin R c (endpoint k), w x := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (pivot_to_full_subset_endpoint R c hSymm k) (fun v _ _ => hw v)

theorem pivot_to_bad_mass_eq
    (hSymm : ∀ x y, R x y → R y x)
    (w : W → ℝ) (k : K) :
    (∑ b ∈ badChosen R c k, if R (c (pivot k)) b then w b else 0) =
      ∑ b ∈ badChosenPivot R c k, w b := by
  rw [← Finset.sum_filter]
  have heq : (badChosen R c k).filter (R (c (pivot k))) = badChosenPivot R c k := by
    ext v
    simp only [badChosen, badChosenPivot, Finset.mem_filter, pattern_mem]
    constructor
    · rintro ⟨⟨hb, hs⟩, hr⟩
      exact ⟨hb, hs, hSymm _ _ hr⟩
    · rintro ⟨hb, hs, hr⟩
      exact ⟨⟨hb, hs⟩, hSymm _ _ hr⟩
  rw [heq]

end
end MathFleetC5Incidence


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators

variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

theorem class_partition_mass (w : W → ℝ) (hsum : (∑ v, w v) = 1) :
    (∑ i : C, ∑ v ∈ twin R c i, w v) = 1 - ∑ v ∈ bad R c, w v := by
  classical
  have hrow (i : C) : (∑ v ∈ twin R c i, w v) =
      ∑ v : W, if pattern R c v = pat i then w v else 0 := by
    unfold twin
    rw [Finset.sum_filter]
  have hfilt : (Finset.univ.filter (fun v : W => v ∉ bad R c)) = (bad R c)ᶜ := by
    ext v
    simp
  have hsumc : (∑ i : C, ∑ v ∈ twin R c i, w v) =
      ∑ v ∈ (bad R c)ᶜ, w v := by
    simp_rw [hrow]
    rw [Finset.sum_comm, ← hfilt, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hb : v ∈ bad R c
    · have hn := (bad_mem R c).mp hb
      simp [hn, hb]
    · obtain ⟨j, hj⟩ : ∃ j : C, pattern R c v = pat j := by
        by_contra hn
        push_neg at hn
        exact hb ((bad_mem R c).mpr hn)
      have heq (i : C) : (pattern R c v = pat i) ↔ i = j := by
        constructor
        · intro hi
          exact pat_injective i j (hi.symm.trans hj)
        · intro hi
          subst i
          exact hj
      simp [heq, hb]
  have htot := Finset.sum_compl_add_sum (bad R c) w
  rw [hsum] at htot
  linarith only [hsumc, htot]

end
end MathFleetC5Incidence


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

theorem pivot_literal_mass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (j : C) :
    (∑ v ∈ twin R c j, w v) - (∑ v ∈ extraTwins R c, w v) ≤ w (c j) := by
  classical
  have hmem := literal_mem_twin R c hcycle j
  have hsub : (twin R c j).erase (c j) ⊆ extraTwins R c := by
    intro v hv
    have hvne := (Finset.mem_erase.mp hv).1
    have hvt := (Finset.mem_erase.mp hv).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨⟨j, hvt⟩, ?_⟩⟩
    intro hlit
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hlit
    have hkt : v ∈ twin R c k := hk ▸ literal_mem_twin R c hcycle k
    have heq : k = j := pat_injective k j
      (((twin_mem R c).mp hkt).symm.trans ((twin_mem R c).mp hvt))
    exact hvne (hk.symm.trans (congrArg c heq))
  have he := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
  have hs := Finset.sum_erase_add (twin R c j) w hmem
  linarith only [he, hs]

end
end MathFleetC5Incidence


namespace MathFleetC5Clip

abbrev V := Fin 5

theorem sum_fin5 (f : V → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset V) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

noncomputable def pairSlack (y : V → ℝ) (i : V) : ℝ :=
  2 / 5 - y i - y (i + 2)

theorem pair_slack_nonneg (y : V → ℝ)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    0 ≤ pairSlack y i := by
  unfold pairSlack
  linarith only [hind i]

theorem pair_slack_sum (y : V → ℝ) (e : ℝ) (hsum : (∑ i, y i) = 1 - e) :
    (∑ i, pairSlack y i) = 2 * e := by
  rw [sum_fin5] at hsum ⊢
  change (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) +
    (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) +
    (2 / 5 - y 4 - y 1) = 2 * e
  linarith only [hsum]

theorem class_mass_shift (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (i : V) :
    y i - 1 / 5 = pairSlack y (i + 1) + pairSlack y (i + 2) - e := by
  rw [sum_fin5] at hsum
  fin_cases i
  · change y 0 - 1 / 5 = (2 / 5 - y 1 - y 3) + (2 / 5 - y 2 - y 4) - e
    linarith only [hsum]
  · change y 1 - 1 / 5 = (2 / 5 - y 2 - y 4) + (2 / 5 - y 3 - y 0) - e
    linarith only [hsum]
  · change y 2 - 1 / 5 = (2 / 5 - y 3 - y 0) + (2 / 5 - y 4 - y 1) - e
    linarith only [hsum]
  · change y 3 - 1 / 5 = (2 / 5 - y 4 - y 1) + (2 / 5 - y 0 - y 2) - e
    linarith only [hsum]
  · change y 4 - 1 / 5 = (2 / 5 - y 0 - y 2) + (2 / 5 - y 1 - y 3) - e
    linarith only [hsum]

theorem class_mass_clip (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i : V) :
    |y i - 1 / 5| ≤ e := by
  have h0 : y 0 + y 2 ≤ 2 / 5 := hind 0
  have h1 : y 1 + y 3 ≤ 2 / 5 := hind 1
  have h2 : y 2 + y 4 ≤ 2 / 5 := hind 2
  have h3 : y 3 + y 0 ≤ 2 / 5 := hind 3
  have h4 : y 4 + y 1 ≤ 2 / 5 := hind 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change |y 0 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 1 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 2 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 3 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]
  · change |y 4 - 1 / 5| ≤ e
    apply abs_le.mpr
    constructor <;> linarith only [h0, h1, h2, h3, h4, hsum]

theorem product_remainder (x y a b u v : ℝ)
    (hx : |x - a| ≤ u) (hy : |y - b| ≤ v) :
    |x * y - a * b - a * (y - b) - b * (x - a)| ≤ u * v := by
  have h : x * y - a * b - a * (y - b) - b * (x - a) = (x - a) * (y - b) := by ring
  rw [h, abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) (le_trans (abs_nonneg _) hx)

theorem class_pair_remainder (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (i j : V) :
    |y i * y j - 1 / 25 - ((y i - 1 / 5) + (y j - 1 / 5)) / 5| ≤ e ^ 2 := by
  have hb := product_remainder (y i) (y j) (1 / 5) (1 / 5) e e
    (class_mass_clip y e hsum hind i) (class_mass_clip y e hsum hind j)
  convert hb using 1 <;> ring_nf

theorem bad_class_remainder (y : V → ℝ) (e b : ℝ)
    (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (hb : 0 ≤ b) (i : V) :
    |b * y i - b / 5| ≤ b * e := by
  have h : b * y i - b / 5 = b * (y i - 1 / 5) := by ring
  rw [h, abs_mul, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (class_mass_clip y e hsum hind i) hb

theorem sum_bad_class_remainder {ι : Type*} [Fintype ι]
    (b : ι → ℝ) (hb : ∀ j, 0 ≤ b j) (e : ℝ) (hsumBad : (∑ j, b j) = e)
    (y : V → ℝ) (hsum : (∑ i, y i) = 1 - e)
    (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5) (f : ι → V) :
    (∑ j, |b j * y (f j) - b j / 5|) ≤ e ^ 2 := by
  calc
    _ ≤ ∑ j, b j * e :=
      Finset.sum_le_sum (fun j _ => bad_class_remainder y e (b j) hsum hind (hb j) (f j))
    _ = e ^ 2 := by rw [← Finset.sum_mul, hsumBad]; ring

end MathFleetC5Clip


namespace MathFleetC5Clip

noncomputable def pairMass (y : V → ℝ) (i : V) : ℝ := y i + y (i + 2)

noncomputable def endpointMass (y : V → ℝ) (i : V) (b : Bool) : ℝ :=
  match b with
  | false => y (i + 2)
  | true => y i

noncomputable def mean10 (f : V → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

theorem mean10_mono (f g : V → Bool → ℝ) (hle : ∀ i b, f i b ≤ g i b) :
    mean10 f ≤ mean10 g := by
  unfold mean10
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum (fun i _ => add_le_add (hle i false) (hle i true))

theorem mean10_affine (base z zp : V → Bool → ℝ) (a b c : ℝ) :
    mean10 (fun i k => base i k - a * z i k + b * zp i k + c) =
      mean10 base - a * mean10 z + b * mean10 zp + c := by
  unfold mean10
  simp only [sum_fin5]
  ring

theorem ten_base_mean (y : V → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1 - e) :
    mean10 (fun i b => 2 * (1 / 2 - pairMass y i) * endpointMass y i b) =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 := by
  have hsl := pair_slack_sum y e hsum
  have hterm (i : V) :
      2 * (1 / 2 - pairMass y i) * endpointMass y i false +
        2 * (1 / 2 - pairMass y i) * endpointMass y i true =
          2 * (1 / 25 + (3 / 10) * pairSlack y i - (pairSlack y i) ^ 2) := by
    unfold pairMass endpointMass pairSlack
    ring
  unfold mean10
  simp only [hterm, sum_fin5] at hsl ⊢
  nlinarith only [hsl]

theorem ten_witness_feasible (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hemax : e ≤ 1 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (3 * e + 2 * tau - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 2 * e) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + (2 * tau * e + e ^ 2) := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have htz := mul_nonneg htau (sub_nonneg.mpr (hze i b))
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (add_nonneg he (hz0 i b))
    dsimp [base]
    nlinarith only [hcost i b, hzy, htz, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have ha : 0 ≤ (2 : ℝ) / 5 - 2 * e := by linarith only [hemax]
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ ha
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem exists_ten_cost_le (cost : V → Bool → ℝ) (t : ℝ)
    (hmean : mean10 cost ≤ t) : ∃ i b, cost i b ≤ t := by
  by_contra h
  push_neg at h
  unfold mean10 at hmean
  rw [sum_fin5] at hmean
  linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
    h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]

theorem ten_witness_sparse (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 3 * e + 2 * tau ≤ 2 / 25)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hemax : e ≤ 1 / 5 := by linarith only [hsmall, htau]
  have h := ten_cost_mean_upper y e tau hsum hind he htau hemax
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hprod := mul_nonpos_of_nonneg_of_nonpos he (sub_nonpos.mpr hsmall)
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip


namespace MathFleetC5Clip

theorem ten_witness_feasible_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (i j : V) (z pivot : ℝ) (hz0 : 0 ≤ z) (hze : z ≤ e)
    (hpivot : y j - tau ≤ pivot) :
    0 ≤ 1 / 2 - pairMass y i - z ∧ 1 / 2 - pairMass y i - z ≤ pivot := by
  have hi := (abs_le.mp (class_mass_clip y e hsum hind i)).1
  have h2 := (abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1
  have hj := (abs_le.mp (class_mass_clip y e hsum hind j)).1
  unfold pairMass
  constructor
  · linarith only [hind i, hze, he, htau, hsmall]
  · linarith only [hi, h2, hj, hpivot, hz0, he, htau, hsmall]

theorem ten_cost_mean_upper_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    mean10 cost ≤ 1 / 25 + e * (13 * e / 5 + 6 * tau / 5 - 2 / 25) := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpoint (i : V) (b : Bool) : cost i b ≤
      base i b - (2 / 5 - 3 * e - 2 * tau) * z i b +
        (2 * (1 / 10 + 2 * e)) * zp i b + 0 := by
    have hlo : 1 / 5 - e ≤ endpointMass y i b := by
      cases b with
      | false =>
        change 1 / 5 - e ≤ y (i + 2)
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind (i + 2))).1]
      | true =>
        change 1 / 5 - e ≤ y i
        linarith only [(abs_le.mp (class_mass_clip y e hsum hind i)).1]
    have hzy := mul_nonneg (hz0 i b) (sub_nonneg.mpr hlo)
    have hsquare := mul_nonneg (sub_nonneg.mpr (hze i b)) (hz0 i b)
    dsimp [base]
    nlinarith only [hcost i b, hzy, hsquare]
  have havg := mean10_mono cost _ hpoint
  rw [mean10_affine] at havg
  have hbase : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hbase] at havg
  have hslack : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hb : 0 ≤ 2 * ((1 : ℝ) / 10 + 2 * e) := by linarith only [he]
  have hmz := mul_le_mul_of_nonneg_left hmeanZ hprice
  have hmp := mul_le_mul_of_nonneg_left hmeanP hb
  nlinarith only [havg, hslack, hmz, hmp]

theorem ten_witness_sparse_sharp (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (hind : ∀ i, y i + y (i + 2) ≤ 2 / 5)
    (he : 0 ≤ e) (htau : 0 ≤ tau) (hsmall : 13 * e + 6 * tau ≤ 2 / 5)
    (z zp cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hze : ∀ i b, z i b ≤ e)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
        2 * z i b * endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  have hprice : 0 ≤ (2 : ℝ) / 5 - 3 * e - 2 * tau := by linarith only [hsmall, he, htau]
  have h := ten_cost_mean_upper_sharp y e tau hsum hind he hprice
    z zp cost hz0 hze hmeanZ hmeanP hcost
  have hsmall' : 13 * e / 5 + 6 * tau / 5 - 2 / 25 ≤ 0 := by linarith only [hsmall]
  have hprod := mul_nonpos_of_nonneg_of_nonpos he hsmall'
  apply exists_ten_cost_le cost
  nlinarith only [h, hprod]

end MathFleetC5Clip


namespace MathFleetC5Energy

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def cross {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, if G.Adj x y then f x * g y else 0

noncomputable def onSet {V : Type} [DecidableEq V]
    (w : V → ℝ) (S : Finset V) : V → ℝ :=
  fun x => if x ∈ S then w x else 0

theorem cross_add_left {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G (fun x => f x + g x) h = cross G f h + cross G g h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then (f x + g x) * h y else 0) =
      (if G.Adj x y then f x * h y else 0) +
        (if G.Adj x y then g x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_add_right {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g h : V → ℝ) :
    cross G f (fun x => g x + h x) = cross G f g + cross G f h := by
  have ht : ∀ x y : V,
      (if G.Adj x y then f x * (g y + h y) else 0) =
      (if G.Adj x y then f x * g y else 0) +
        (if G.Adj x y then f x * h y else 0) := by
    intro x y
    split_ifs <;> ring
  simp only [cross, ht, Finset.sum_add_distrib]

theorem cross_swap {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f g : V → ℝ) : cross G f g = cross G g f := by
  unfold cross
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hxy : G.Adj x y
  · rw [if_pos hxy, if_pos hxy.symm, mul_comm]
  · rw [if_neg hxy, if_neg (fun h => hxy h.symm)]

theorem cross_onSet {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f g : V → ℝ) (S T : Finset V) :
    cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, f x * (∑ y ∈ T, if G.Adj x y then g y else 0) := by
  classical
  have hout : cross G (onSet f S) (onSet g T) =
      ∑ x ∈ S, ∑ y : V,
        if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro x hx hxs
    apply Finset.sum_eq_zero
    intro y hy
    simp only [onSet, if_neg hxs, zero_mul, ite_self]
  rw [hout]
  apply Finset.sum_congr rfl
  intro x hx
  have hin : (∑ y : V, if G.Adj x y then onSet f S x * onSet g T y else 0) =
      ∑ y ∈ T, if G.Adj x y then onSet f S x * onSet g T y else 0 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro y hy hyt
    simp only [onSet, if_neg hyt, mul_zero, ite_self]
  rw [hin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases hxy : G.Adj x y <;> simp [onSet, hx, hy, hxy]

theorem restricted_energy_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) (F B : Finset V) (p : V) (r y τ z z_p : ℝ)
    (hw : ∀ x, 0 ≤ w x) (hr : 0 ≤ r)
    (hdis : ∀ x ∈ F, x ∉ B) (hpF : p ∉ F) (hpB : p ∉ B)
    (hind : ∀ x ∈ F, ∀ u ∈ F, ¬ G.Adj x u)
    (hmB : (∑ b ∈ B, w b) = z)
    (hBF : ∀ b ∈ B, (∑ x ∈ F, if G.Adj b x then w x else 0) ≤ τ)
    (hpFrow : (∑ x ∈ F, if G.Adj p x then w x else 0) ≤ y)
    (hpBrow : (∑ b ∈ B, if G.Adj p b then w b else 0) ≤ z_p) :
    (∑ x : V, ∑ u : V, if G.Adj x u then
      (if x ∈ F ∪ B then w x else if x = p then r else 0) *
      (if u ∈ F ∪ B then w u else if u = p then r else 0) else 0) ≤
      2 * r * y + 2 * τ * z + 2 * r * z_p + z ^ 2 := by
  classical
  let f := onSet w F
  let b := onSet w B
  let c := onSet (fun _ : V => r) ({p} : Finset V)
  have hsplit : (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) =
      (fun x => (f x + b x) + c x) := by
    funext x
    by_cases hxF : x ∈ F
    · have hxB := hdis x hxF
      have hxp : x ≠ p := fun he => hpF (he ▸ hxF)
      simp [f, b, c, onSet, hxF, hxB, hxp]
    · by_cases hxB : x ∈ B
      · have hxp : x ≠ p := fun he => hpB (he ▸ hxB)
        simp [f, b, c, onSet, hxF, hxB, hxp]
      · by_cases hxp : x = p
        · subst x
          simp [f, b, c, onSet, hpF, hpB]
        · simp [f, b, c, onSet, hxF, hxB, hxp]
  have hff : cross G f f = 0 := by
    have he := cross_onSet G w w F F
    change cross G f f = _ at he
    rw [he]
    apply Finset.sum_eq_zero
    intro x hx
    have hi : (∑ u ∈ F, if G.Adj x u then w u else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      simp only [if_neg (hind x hx u hu)]
    rw [hi, mul_zero]
  have hbf : cross G b f ≤ z * τ := by
    have he := cross_onSet G w w B F
    change cross G b f = _ at he
    rw [he]
    calc
      _ ≤ ∑ i ∈ B, w i * τ := Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_left (hBF i hi) (hw i))
      _ = z * τ := by rw [← Finset.sum_mul, hmB]
  have hbb : cross G b b ≤ z ^ 2 := by
    have he := cross_onSet G w w B B
    change cross G b b = _ at he
    rw [he]
    have hrow : ∀ i : V, (∑ u ∈ B, if G.Adj i u then w u else 0) ≤ z := by
      intro i
      rw [← hmB]
      apply Finset.sum_le_sum
      intro u hu
      by_cases h : G.Adj i u
      · simp [h]
      · simp [h, hw u]
    calc
      _ ≤ ∑ i ∈ B, w i * z := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (hw i))
      _ = z ^ 2 := by rw [← Finset.sum_mul, hmB]; ring
  have hcf : cross G c f ≤ r * y := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) F
    change cross G c f = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpFrow hr
  have hcb : cross G c b ≤ r * z_p := by
    have he := cross_onSet G (fun _ : V => r) w ({p} : Finset V) B
    change cross G c b = _ at he
    rw [he, Finset.sum_singleton]
    exact mul_le_mul_of_nonneg_left hpBrow hr
  have hcc : cross G c c = 0 := by
    have he := cross_onSet G (fun _ : V => r) (fun _ : V => r)
      ({p} : Finset V) ({p} : Finset V)
    change cross G c c = _ at he
    rw [he]
    simp [G.loopless.irrefl]
  have hfb := cross_swap G f b
  have hfc := cross_swap G f c
  have hbc := cross_swap G b c
  change cross G
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0)
    (fun x => if x ∈ F ∪ B then w x else if x = p then r else 0) ≤ _
  rw [hsplit]
  simp only [cross_add_left, cross_add_right]
  nlinarith only [hff, hbf, hbb, hcf, hcb, hcc, hfb, hfc, hbc]

end MathFleetC5Energy


namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators

theorem near_cycle_sparse_mask {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : C → W)
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hcycle : ∀ i j : C, G.Adj (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : (∑ v, w v) = 1)
    (hind : ∀ T : Finset W, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ v ∈ T, w v) ≤ 2 / 5)
    (hregion : 13 * (∑ v ∈ bad G.Adj c, w v) +
      6 * (∑ v ∈ extraTwins G.Adj c, w v) ≤ 2 / 5) :
    ∃ (I : Finset W) (j : W), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
      let f := fun v => if v ∈ I then w v else if v = j then
        1 / 2 - (∑ u ∈ I, w u) else 0
      25 * (∑ x : W, ∑ u : W, if G.Adj x u then f x * f u else 0) ≤ 1 := by
  let y : C → ℝ := fun i => ∑ v ∈ twin G.Adj c i, w v
  let e : ℝ := ∑ v ∈ bad G.Adj c, w v
  let tau : ℝ := ∑ v ∈ extraTwins G.Adj c, w v
  let F : K → Finset W := fullClass G.Adj c
  let B : K → Finset W := badChosen G.Adj c
  let Mask : K → Finset W := fun k => F k ∪ B k
  let p : K → W := fun k => c (pivot k)
  let z : C → Bool → ℝ := fun i b => ∑ v ∈ B (i,b), w v
  let zp : C → Bool → ℝ := fun i b => ∑ v ∈ badChosenPivot G.Adj c (i,b), w v
  let r : C → Bool → ℝ := fun i b => 1 / 2 - MathFleetC5Clip.pairMass y i - z i b
  let f : C → Bool → W → ℝ := fun i b v =>
    if v ∈ Mask (i,b) then w v else if v = p (i,b) then r i b else 0
  let cost : C → Bool → ℝ := fun i b =>
    ∑ x : W, ∑ v : W, if G.Adj x v then f i b x * f i b v else 0
  have hsym : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have he : 0 ≤ e := Finset.sum_nonneg (fun v _ => hw v)
  have ht : 0 ≤ tau := Finset.sum_nonneg (fun v _ => hw v)
  have hy : (∑ i, y i) = 1 - e := class_partition_mass G.Adj c w hsum
  have hpair : ∀ i : C, y i + y (i + 2) ≤ 2 / 5 := by
    intro i
    have h := hind (F (i,false)) (fullClass_independent G.Adj c hsym hTF (i,false))
    change (∑ v ∈ fullClass G.Adj c (i,false), w v) ≤ 2 / 5 at h
    rw [full_mass] at h
    exact h
  have hdis (k : K) : Disjoint (F k) (B k) := full_chosen_disjoint G.Adj c k
  have hm (i : C) (b : Bool) :
      (∑ v ∈ Mask (i,b), w v) = MathFleetC5Clip.pairMass y i + z i b := by
    change (∑ v ∈ F (i,b) ∪ B (i,b), w v) = _
    rw [Finset.sum_union (hdis (i,b))]
    change (∑ v ∈ fullClass G.Adj c (i,b), w v) + z i b = _
    rw [full_mass] <;> rfl
  have hz0 (i : C) (b : Bool) : 0 ≤ z i b := Finset.sum_nonneg (fun v _ => hw v)
  have hzle (i : C) (b : Bool) : z i b ≤ e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hw v)
  have hzp0 (i : C) (b : Bool) : 0 ≤ zp i b := Finset.sum_nonneg (fun v _ => hw v)
  have hfeas (i : C) (b : Bool) : 0 ≤ r i b ∧ r i b ≤ w (p (i,b)) :=
    MathFleetC5Clip.ten_witness_feasible_sharp y e tau hy hpair he ht hregion i
      (pivot (i,b)) (z i b) (w (p (i,b))) (hz0 i b) (hzle i b)
      (pivot_literal_mass G.Adj c hcycle w hw (pivot (i,b)))
  have hmeanZ : 3 * e / 5 ≤ MathFleetC5Clip.mean10 z :=
    bad_chosen_mass_mean G.Adj c hsym hTF hcycle w hw
  have hmeanP : MathFleetC5Clip.mean10 zp ≤ e / 5 :=
    bad_chosen_pivot_mass_mean G.Adj c hsym hTF hcycle w hw
  have hcost (i : C) (b : Bool) : cost i b ≤
      2 * (1 / 2 - MathFleetC5Clip.pairMass y i) * MathFleetC5Clip.endpointMass y i b -
        2 * z i b * MathFleetC5Clip.endpointMass y i b + 2 * tau * z i b +
        2 * (1 / 10 + 2 * e) * zp i b + (z i b) ^ 2 := by
    have hyend : y (endpoint (i,b)) = MathFleetC5Clip.endpointMass y i b := by
      cases b <;> rfl
    have hE := MathFleetC5Energy.restricted_energy_bound G w (F (i,b)) (B (i,b))
      (p (i,b)) (r i b) (y (endpoint (i,b))) tau (z i b) (zp i b)
      hw (hfeas i b).1 (fun _ hx => Finset.disjoint_left.mp (hdis (i,b)) hx)
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
      (fullClass_independent G.Adj c hsym hTF (i,b)) rfl
      (fun _ hb => bad_to_full_mass_le G.Adj c hcycle w hw hb)
      (pivot_to_full_mass_le G.Adj c hsym w hw (i,b))
      (le_of_eq (pivot_to_bad_mass_eq G.Adj c hsym w (i,b)))
    change cost i b ≤ 2 * r i b * y (endpoint (i,b)) +
      2 * tau * z i b + 2 * r i b * zp i b + (z i b)^2 at hE
    rw [hyend] at hE
    have hrmax : r i b ≤ 1 / 10 + 2 * e := by
      have h1 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair i)).1
      have h2 := (abs_le.mp (MathFleetC5Clip.class_mass_clip y e hy hpair (i+2))).1
      dsimp only [r, MathFleetC5Clip.pairMass]
      linarith only [h1, h2, hz0 i b]
    have hbnd := mul_le_mul_of_nonneg_right hrmax (hzp0 i b)
    dsimp only [r] at hE hbnd
    nlinarith only [hE, hbnd]
  obtain ⟨i,b,hcost'⟩ := MathFleetC5Clip.ten_witness_sparse_sharp y e tau hy hpair he ht
    hregion z zp cost hz0 hzle hmeanZ hmeanP hcost
  have hnot : p (i,b) ∉ Mask (i,b) := by
    exact fun hx => (Finset.mem_union.mp hx).elim
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
  have hrid : 1 / 2 - (∑ v ∈ Mask (i,b), w v) = r i b := by
    rw [hm]
    dsimp only [r]
    ring
  refine ⟨Mask (i,b), p (i,b), hnot, ?_, ?_, ?_⟩
  · have hn := (hfeas i b).1
    linarith only [hrid, hn]
  · rw [hrid]
    exact (hfeas i b).2
  · dsimp only
    rw [hrid]
    change 25 * cost i b ≤ 1
    linarith only [hcost']

end
end MathFleetC5Incidence


namespace MathFleetCanonicalVega

open scoped Classical

def graph : SimpleGraph MathFleetVegaStructure.V where
  Adj := MathFleetVegaStructure.adj
  symm := ⟨fun x y h => (MathFleetVegaStructure.adj_symmetric x y).mp h⟩
  loopless := ⟨fun x h => MathFleetVegaStructure.adj_triangle_free x x x h h h⟩

instance : DecidableRel graph.Adj := by
  change DecidableRel MathFleetVegaStructure.adj
  infer_instance

def H1 : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

def Residual : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 17 / 80) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem shift_mask_energy (w : MathFleetVegaStructure.V → ℝ) (I : Finset MathFleetVegaStructure.V)
    (j : MathFleetVegaStructure.V) :
    MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) = MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) := by
  have hc : MathFleetVegaCap.choose w I j = MathFleetVegaStructure.choose w I j := by
    funext z
    by_cases hz : z ∈ I
    · simp [MathFleetVegaCap.choose, MathFleetVegaCap.fill, MathFleetVegaStructure.choose,
        MathFleetVegaStructure.mass, hz]
    · by_cases hj : z = j <;>
        simp [MathFleetVegaCap.choose, MathFleetVegaCap.fill, MathFleetVegaStructure.choose,
          MathFleetVegaStructure.mass, hz, hj]
  rw [hc, MathFleetVegaCap.Q_expansion, MathFleetVegaStructure.Q_expansion]

theorem H1_of_residual (hr : Residual) : H1 := by
  unfold H1
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore
  have from_mask :
      (∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        MathFleetVegaStructure.mass w I ≤ 1 / 2 ∧ 1 / 2 - MathFleetVegaStructure.mass w I ≤ w j ∧
        25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1) →
      ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
        25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1 := by
    rintro ⟨I,j,hj,hm,hc,hq⟩
    exact ⟨I,j,hj,hm,hc, by rwa [shift_mask_energy]⟩
  by_cases hdeg : ∀ v : MathFleetVegaStructure.V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000
  · exact from_mask (MathFleetVegaStructure.degree340025_sparse_mask w hw hs hdeg)
  have htf : ∀ x y z, graph.Adj x y → graph.Adj y z → ¬ graph.Adj x z :=
    MathFleetVegaStructure.adj_triangle_free
  have hi : ∀ I : Finset MathFleetVegaStructure.V, (∀ x ∈ I, ∀ y ∈ I, ¬ graph.Adj x y) →
      (∑ v ∈ I, w v) ≤ 2 / 5 := fun I hI => le_of_lt (hind I hI)
  by_cases heavy : ∃ v : MathFleetVegaStructure.V, 17 / 80 ≤ w v
  · obtain ⟨v, hv⟩ := heavy
    exact from_mask (MathFleetHeavyVertex.heavy_vertex_mask graph htf w hw hs hi v hv)
  have light : ∀ v : MathFleetVegaStructure.V, w v < 17 / 80 := by
    intro v
    exact lt_of_not_ge (fun h => heavy ⟨v,h⟩)
  by_cases cyl : ∃ c : Fin 5 → MathFleetVegaStructure.V,
      (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v) ≤ 2 / 5
  · obtain ⟨c,hc,hm⟩ := cyl
    exact from_mask (MathFleetC5Incidence.near_cycle_sparse_mask graph c htf hc w hw hs hi hm)
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg light
      (fun c hc => lt_of_not_ge (fun hm => cyl ⟨c,hc,hm⟩))

end MathFleetCanonicalVega

namespace MathFleetC5Clip

theorem mean10_four_terms (a b c d : V → Bool → ℝ) (x y z : ℝ) :
    mean10 (fun i k => a i k - x * b i k + y * c i k + z * d i k) =
      mean10 a - x * mean10 b + y * mean10 c + z * mean10 d := by
  unfold mean10
  simp only [sum_fin5]
  ring

theorem literal_ten_sparse (y : V → ℝ) (e tau : ℝ)
    (hsum : (∑ i, y i) = 1 - e) (he : 0 ≤ e) (ht : 0 ≤ tau)
    (hregion : e + tau ≤ 1 / 20) (hymin : ∀ i, 9 / 50 ≤ y i)
    (z zp t cost : V → Bool → ℝ)
    (hz0 : ∀ i b, 0 ≤ z i b) (hzle : ∀ i b, z i b ≤ e)
    (ht0 : ∀ i b, 0 ≤ t i b)
    (hmeanZ : 3 * e / 5 ≤ mean10 z) (hmeanP : mean10 zp ≤ e / 5)
    (hmeanT : mean10 t = 2 * tau / 5)
    (hcost : ∀ i b, cost i b ≤
      2 * (1 / 2 - pairMass y i) * endpointMass y i b -
      2 * z i b * endpointMass y i b + 2 * t i b * z i b +
      (7 / 25) * zp i b + (z i b) ^ 2) :
    ∃ i b, cost i b ≤ 1 / 25 := by
  let base : V → Bool → ℝ := fun i b =>
    2 * (1 / 2 - pairMass y i) * endpointMass y i b
  have hpnt (i : V) (b : Bool) : cost i b ≤
      base i b - (9 / 25 - e) * z i b +
        (7 / 25) * zp i b + (2 * e) * t i b := by
    have hmin : 9 / 50 ≤ endpointMass y i b := by
      cases b
      · exact hymin (i + 2)
      · exact hymin i
    have h1 := mul_le_mul_of_nonneg_left hmin (hz0 i b)
    have h2 := mul_le_mul_of_nonneg_left (hzle i b) (ht0 i b)
    have h3 := mul_le_mul_of_nonneg_left (hzle i b) (hz0 i b)
    dsimp only [base]
    nlinarith only [hcost i b, h1, h2, h3]
  have hm := mean10_mono cost _ hpnt
  rw [mean10_four_terms, hmeanT] at hm
  have hb : mean10 base =
      1 / 25 + 3 * e / 25 - (∑ i, (pairSlack y i) ^ 2) / 5 :=
    ten_base_mean y e hsum
  rw [hb] at hm
  have hss : 0 ≤ ∑ i, (pairSlack y i) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hc : 0 ≤ (9 : ℝ) / 25 - e := by linarith only [ht, hregion]
  have hz := mul_le_mul_of_nonneg_left hmeanZ hc
  have hreg := mul_le_mul_of_nonneg_left hregion he
  apply exists_ten_cost_le cost
  nlinarith only [hm, hz, hmeanP, hreg, hss, sq_nonneg e]

end MathFleetC5Clip

namespace MathFleetC5Incidence

noncomputable section
open scoped BigOperators
variable {W : Type*} [Fintype W] [DecidableEq W]
variable (R : W → W → Prop) [DecidableRel R] (c : C → W)

def fullExtra (k : K) : Finset W :=
  (extraTwins R c).filter (fun v => v ∈ fullClass R c k)

theorem full_extra_count {v : W} (hv : v ∈ extraTwins R c) :
    (Finset.univ.filter (fun k : K => v ∈ fullClass R c k)).card = 4 := by
  obtain ⟨j,hj⟩ := (Finset.mem_filter.mp hv).2.1
  have heq : Finset.univ.filter (fun k : K => v ∈ fullClass R c k) =
      Finset.univ.filter (fun k : K => j ∈ full k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      obtain ⟨i, hi, hvi⟩ := fullClass_index R c h
      have hij : i = j := pat_injective i j
        (((twin_mem R c).mp hvi).symm.trans ((twin_mem R c).mp hj))
      exact hij ▸ hi
    · intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact Finset.mem_union_left _ (h ▸ hj)
      · have hj' : j = k.1 + 2 := Finset.mem_singleton.mp h
        exact Finset.mem_union_right _ (hj' ▸ hj)
  rw [heq, literal_full_count]

theorem full_extra_mean (w : W → ℝ) :
    MathFleetC5Clip.mean10 (fun i b => ∑ v ∈ fullExtra R c (i,b), w v) =
      2 * (∑ v ∈ extraTwins R c, w v) / 5 := by
  classical
  have h := weighted_assignment_count (extraTwins R c) w
    (fun v k => v ∈ fullClass R c k)
  have heq : (∑ v ∈ extraTwins R c,
      ((Finset.univ.filter (fun k : K => v ∈ fullClass R c k)).card : ℝ) * w v) =
      4 * ∑ v ∈ extraTwins R c, w v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    rw [full_extra_count R c hv]
    norm_num
  rw [heq, assignment_sum_as_ten] at h
  unfold MathFleetC5Clip.mean10 fullExtra
  simp only [Finset.sum_filter]
  linarith only [h]

theorem bad_to_full_extra_mass
    (hcycle : ∀ i j : C, R (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v)
    {k : K} {b : W} (hb : b ∈ badChosen R c k) :
    (∑ x ∈ fullClass R c k, if R b x then w x else 0) ≤
      ∑ x ∈ fullExtra R c k, w x := by
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => hw v)
  intro v hv
  exact Finset.mem_filter.mpr
    ⟨bad_to_full_subset_extra R c hcycle hb hv, (Finset.mem_filter.mp hv).1⟩

end
end MathFleetC5Incidence

namespace MathFleetC5Incidence
noncomputable section
open scoped BigOperators

theorem literal_cycle_sparse_mask {W : Type} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (c : C → W)
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hcycle : ∀ i j : C, G.Adj (c i) (c j) ↔ cycAdj i j)
    (w : W → ℝ) (hw : ∀ v, 0 ≤ w v) (hsum : (∑ v, w v) = 1)
    (hind : ∀ T : Finset W, (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (∑ v ∈ T, w v) ≤ 2 / 5)
    (hliteral : ∀ i, 9 / 50 ≤ w (c i))
    (houtside : (∑ v ∈ (literalSet c)ᶜ, w v) ≤ 1 / 20) :
    ∃ (I : Finset W) (j : W), j ∉ I ∧
      (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
      let f := fun v => if v ∈ I then w v else if v = j then
        1 / 2 - (∑ u ∈ I, w u) else 0
      25 * (∑ x : W, ∑ u : W, if G.Adj x u then f x * f u else 0) ≤ 1 := by
  let y : C → ℝ := fun i => ∑ v ∈ twin G.Adj c i, w v
  let e : ℝ := ∑ v ∈ bad G.Adj c, w v
  let tau : ℝ := ∑ v ∈ extraTwins G.Adj c, w v
  let t : C → Bool → ℝ := fun i b => ∑ v ∈ fullExtra G.Adj c (i,b), w v
  let F : K → Finset W := fullClass G.Adj c
  let B : K → Finset W := badChosen G.Adj c
  let Mask : K → Finset W := fun k => F k ∪ B k
  let p : K → W := fun k => c (pivot k)
  let z : C → Bool → ℝ := fun i b => ∑ v ∈ B (i,b), w v
  let zp : C → Bool → ℝ := fun i b => ∑ v ∈ badChosenPivot G.Adj c (i,b), w v
  let r : C → Bool → ℝ := fun i b => 1 / 2 - MathFleetC5Clip.pairMass y i - z i b
  let f : C → Bool → W → ℝ := fun i b v =>
    if v ∈ Mask (i,b) then w v else if v = p (i,b) then r i b else 0
  let cost : C → Bool → ℝ := fun i b =>
    ∑ x : W, ∑ v : W, if G.Adj x v then f i b x * f i b v else 0
  have hsym : ∀ x y, G.Adj x y → G.Adj y x := fun _ _ h => h.symm
  have he : 0 ≤ e := Finset.sum_nonneg (fun v _ => hw v)
  have ht : 0 ≤ tau := Finset.sum_nonneg (fun v _ => hw v)
  have hregion : e + tau ≤ 1 / 20 := by
    have hd : Disjoint (bad G.Adj c) (extraTwins G.Adj c) := by
      apply Finset.disjoint_left.mpr
      intro v hb ht'
      obtain ⟨i,hi⟩ := (Finset.mem_filter.mp ht').2.1
      exact (bad_mem G.Adj c).mp hb i ((twin_mem G.Adj c).mp hi)
    have hsub : bad G.Adj c ∪ extraTwins G.Adj c ⊆ (literalSet c)ᶜ := by
      intro v hv
      apply Finset.mem_compl.mpr
      rcases Finset.mem_union.mp hv with hb | htw
      · intro h
        obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h
        subst v
        exact (bad_mem G.Adj c).mp hb i
          ((twin_mem G.Adj c).mp (literal_mem_twin G.Adj c hcycle i))
      · exact (Finset.mem_filter.mp htw).2.2
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hsub (fun v _ _ => hw v)
    rw [Finset.sum_union hd] at hh
    exact le_trans hh houtside
  have hymin (i : C) : 9 / 50 ≤ y i := by
    have h := Finset.single_le_sum (fun x _ => hw x) (literal_mem_twin G.Adj c hcycle i)
    exact le_trans (hliteral i) h
  have ht0 (i : C) (b : Bool) : 0 ≤ t i b := Finset.sum_nonneg (fun v _ => hw v)
  have hmeanT : MathFleetC5Clip.mean10 t = 2 * tau / 5 := full_extra_mean G.Adj c w
  have hy : (∑ i, y i) = 1 - e := class_partition_mass G.Adj c w hsum
  have hpair : ∀ i : C, y i + y (i + 2) ≤ 2 / 5 := by
    intro i
    have h := hind (F (i,false)) (fullClass_independent G.Adj c hsym hTF (i,false))
    change (∑ v ∈ fullClass G.Adj c (i,false), w v) ≤ 2 / 5 at h
    rw [full_mass] at h
    exact h
  have hdis (k : K) : Disjoint (F k) (B k) := full_chosen_disjoint G.Adj c k
  have hm (i : C) (b : Bool) :
      (∑ v ∈ Mask (i,b), w v) = MathFleetC5Clip.pairMass y i + z i b := by
    change (∑ v ∈ F (i,b) ∪ B (i,b), w v) = _
    rw [Finset.sum_union (hdis (i,b))]
    change (∑ v ∈ fullClass G.Adj c (i,b), w v) + z i b = _
    rw [full_mass] <;> rfl
  have hz0 (i : C) (b : Bool) : 0 ≤ z i b := Finset.sum_nonneg (fun v _ => hw v)
  have hzle (i : C) (b : Bool) : z i b ≤ e := by
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun v _ _ => hw v)
  have hzp0 (i : C) (b : Bool) : 0 ≤ zp i b := Finset.sum_nonneg (fun v _ => hw v)
  have hrmax (i : C) (b : Bool) : r i b ≤ 7 / 50 := by
    dsimp only [r, MathFleetC5Clip.pairMass]
    linarith only [hymin i, hymin (i + 2), hz0 i b]
  have hfeas (i : C) (b : Bool) : 0 ≤ r i b ∧ r i b ≤ w (p (i,b)) := by
    constructor
    · dsimp only [r, MathFleetC5Clip.pairMass]
      linarith only [hpair i, hzle i b, hregion, ht]
    · change r i b ≤ w (c (pivot (i,b)))
      linarith only [hrmax i b, hliteral (pivot (i,b))]
  have hmeanZ : 3 * e / 5 ≤ MathFleetC5Clip.mean10 z :=
    bad_chosen_mass_mean G.Adj c hsym hTF hcycle w hw
  have hmeanP : MathFleetC5Clip.mean10 zp ≤ e / 5 :=
    bad_chosen_pivot_mass_mean G.Adj c hsym hTF hcycle w hw
  have hcost (i : C) (b : Bool) : cost i b ≤
      2 * (1 / 2 - MathFleetC5Clip.pairMass y i) * MathFleetC5Clip.endpointMass y i b -
        2 * z i b * MathFleetC5Clip.endpointMass y i b + 2 * t i b * z i b +
        (7 / 25) * zp i b + (z i b) ^ 2 := by
    have hyend : y (endpoint (i,b)) = MathFleetC5Clip.endpointMass y i b := by
      cases b <;> rfl
    have hE := MathFleetC5Energy.restricted_energy_bound G w (F (i,b)) (B (i,b))
      (p (i,b)) (r i b) (y (endpoint (i,b))) (t i b) (z i b) (zp i b)
      hw (hfeas i b).1 (fun _ hx => Finset.disjoint_left.mp (hdis (i,b)) hx)
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
      (fullClass_independent G.Adj c hsym hTF (i,b)) rfl
      (fun _ hb => bad_to_full_extra_mass G.Adj c hcycle w hw hb)
      (pivot_to_full_mass_le G.Adj c hsym w hw (i,b))
      (le_of_eq (pivot_to_bad_mass_eq G.Adj c hsym w (i,b)))
    change cost i b ≤ 2 * r i b * y (endpoint (i,b)) +
      2 * t i b * z i b + 2 * r i b * zp i b + (z i b)^2 at hE
    rw [hyend] at hE
    have hbnd := mul_le_mul_of_nonneg_right (hrmax i b) (hzp0 i b)
    dsimp only [r] at hE hbnd
    nlinarith only [hE, hbnd]
  obtain ⟨i,b,hcost'⟩ := MathFleetC5Clip.literal_ten_sparse y e tau hy he ht
    hregion hymin z zp t cost hz0 hzle ht0 hmeanZ hmeanP hmeanT hcost
  have hnot : p (i,b) ∉ Mask (i,b) := by
    exact fun hx => (Finset.mem_union.mp hx).elim
      (pivot_not_fullClass G.Adj c hcycle (i,b)) (pivot_not_badChosen G.Adj c hcycle (i,b))
  have hrid : 1 / 2 - (∑ v ∈ Mask (i,b), w v) = r i b := by
    rw [hm]
    dsimp only [r]
    ring
  refine ⟨Mask (i,b), p (i,b), hnot, ?_, ?_, ?_⟩
  · have hn := (hfeas i b).1
    linarith only [hrid, hn]
  · rw [hrid]
    exact (hfeas i b).2
  · dsimp only
    rw [hrid]
    change 25 * cost i b ≤ 1
    linarith only [hcost']

end
end MathFleetC5Incidence

namespace MathFleetVegaLift

open MathFleetVegaStructure
open scoped BigOperators

noncomputable def lower (v : V) : ℝ :=
  match v with
  | Sum.inl j => match j.val with
    | 0 => 0
    | 1 => 5
    | 2 => 5
    | 3 => 5
    | 4 => 5
    | 5 => 129
    | 6 => 5
    | _ => 5
  | Sum.inr j => match j.val with
    | 0 => 161
    | 1 => 161
    | 2 => 21
    | 3 => 27
    | 4 => 161
    | 5 => 155
    | 6 => 0
    | _ => 0

noncomputable def upper (v : V) : ℝ :=
  match v with
  | Sum.inl j => match j.val with
    | 0 => 16
    | 1 => 26
    | 2 => 26
    | 3 => 26
    | 4 => 26
    | 5 => 150
    | 6 => 26
    | _ => 26
  | Sum.inr j => match j.val with
    | 0 => 182
    | 1 => 182
    | 2 => 42
    | 3 => 48
    | 4 => 182
    | 5 => 176
    | 6 => 16
    | _ => 16

def mask0 : Finset V := {L 3, L 4, L 5, R 2, R 3, R 5, R 6}

noncomputable def energy0 (u : V → ℝ) (t : ℝ) : ℝ :=
  let residual := 500 * t - u (L 3) - u (L 4) - u (L 5) - u (R 2) - u (R 3) - u (R 5) - u (R 6)
  2 * (residual * u (R 5) + residual * u (R 6) + u (R 2) * u (R 3) + u (R 2) * u (R 6))

theorem mass0 (w : V → ℝ) : mass w mask0 = w (L 3) + w (L 4) + w (L 5) + w (R 2) + w (R 3) + w (R 5) + w (R 6) := by
  norm_num [mass, mask0, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem graph_energy0 (w : V → ℝ) :
    energy0 (fun v => 1000 * w v) 1 = 1000000 * Q (choose w mask0 (R 0)) := by
  rw [Q_expansion]
  simp only [choose, mass0]
  norm_num [energy0, mask0, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem feasible0 (w : V → ℝ)
    (hb : ∀ v, lower v ≤ 1000 * w v ∧ 1000 * w v ≤ upper v) :
    (R 0) ∉ mask0 ∧ mass w mask0 ≤ 1 / 2 ∧
      1 / 2 - mass w mask0 ≤ w (R 0) := by
  have h3 := hb (L 3)
  have h4 := hb (L 4)
  have h5 := hb (L 5)
  have h10 := hb (R 2)
  have h11 := hb (R 3)
  have h13 := hb (R 5)
  have h14 := hb (R 6)
  have h8 := hb (R 0)
  norm_num [lower, upper, L, R] at h3 h4 h5 h10 h11 h13 h14 h8
  rw [mass0]
  refine ⟨by decide, ?_, ?_⟩ <;> linarith only [h3.1, h3.2, h4.1, h4.2, h5.1, h5.2, h10.1, h10.2, h11.1, h11.2, h13.1, h13.2, h14.1, h14.2, h8.1, h8.2]

def mask1 : Finset V := {L 5, L 6, L 7, R 0, R 2, R 3, R 7}

noncomputable def energy1 (u : V → ℝ) (t : ℝ) : ℝ :=
  let residual := 500 * t - u (L 5) - u (L 6) - u (L 7) - u (R 0) - u (R 2) - u (R 3) - u (R 7)
  2 * (u (L 5) * residual + u (L 6) * u (R 2) + u (L 7) * u (R 2) + u (R 2) * u (R 3) + u (R 3) * residual + u (R 3) * u (R 7))

theorem mass1 (w : V → ℝ) : mass w mask1 = w (L 5) + w (L 6) + w (L 7) + w (R 0) + w (R 2) + w (R 3) + w (R 7) := by
  norm_num [mass, mask1, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem graph_energy1 (w : V → ℝ) :
    energy1 (fun v => 1000 * w v) 1 = 1000000 * Q (choose w mask1 (R 4)) := by
  rw [Q_expansion]
  simp only [choose, mass1]
  norm_num [energy1, mask1, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem feasible1 (w : V → ℝ)
    (hb : ∀ v, lower v ≤ 1000 * w v ∧ 1000 * w v ≤ upper v) :
    (R 4) ∉ mask1 ∧ mass w mask1 ≤ 1 / 2 ∧
      1 / 2 - mass w mask1 ≤ w (R 4) := by
  have h5 := hb (L 5)
  have h6 := hb (L 6)
  have h7 := hb (L 7)
  have h8 := hb (R 0)
  have h10 := hb (R 2)
  have h11 := hb (R 3)
  have h15 := hb (R 7)
  have h12 := hb (R 4)
  norm_num [lower, upper, L, R] at h5 h6 h7 h8 h10 h11 h15 h12
  rw [mass1]
  refine ⟨by decide, ?_, ?_⟩ <;> linarith only [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h8.1, h8.2, h10.1, h10.2, h11.1, h11.2, h15.1, h15.2, h12.1, h12.2]

def mask2 : Finset V := {L 0, L 1, L 2, R 1, R 3, R 5, R 6}

noncomputable def energy2 (u : V → ℝ) (t : ℝ) : ℝ :=
  let residual := 500 * t - u (L 0) - u (L 1) - u (L 2) - u (R 1) - u (R 3) - u (R 5) - u (R 6)
  2 * (u (L 0) * u (R 3) + u (L 1) * u (R 3) + u (L 2) * u (R 3) + u (R 3) * residual + residual * u (R 5) + residual * u (R 6))

theorem mass2 (w : V → ℝ) : mass w mask2 = w (L 0) + w (L 1) + w (L 2) + w (R 1) + w (R 3) + w (R 5) + w (R 6) := by
  norm_num [mass, mask2, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem graph_energy2 (w : V → ℝ) :
    energy2 (fun v => 1000 * w v) 1 = 1000000 * Q (choose w mask2 (R 4)) := by
  rw [Q_expansion]
  simp only [choose, mass2]
  norm_num [energy2, mask2, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem feasible2 (w : V → ℝ)
    (hb : ∀ v, lower v ≤ 1000 * w v ∧ 1000 * w v ≤ upper v) :
    (R 4) ∉ mask2 ∧ mass w mask2 ≤ 1 / 2 ∧
      1 / 2 - mass w mask2 ≤ w (R 4) := by
  have h0 := hb (L 0)
  have h1 := hb (L 1)
  have h2 := hb (L 2)
  have h9 := hb (R 1)
  have h11 := hb (R 3)
  have h13 := hb (R 5)
  have h14 := hb (R 6)
  have h12 := hb (R 4)
  norm_num [lower, upper, L, R] at h0 h1 h2 h9 h11 h13 h14 h12
  rw [mass2]
  refine ⟨by decide, ?_, ?_⟩ <;> linarith only [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h9.1, h9.2, h11.1, h11.2, h13.1, h13.2, h14.1, h14.2, h12.1, h12.2]

noncomputable def row (p : V → ℝ) (t : ℝ) (v : V) : ℝ :=
  lower v * t + 155 * p v

noncomputable def combined (p : V → ℝ) (t : ℝ) : ℝ :=
  28 * (40000 * t ^ 2 - energy0 (row p t) t) +
  43 * (40000 * t ^ 2 - energy1 (row p t) t) +
  28 * (40000 * t ^ 2 - energy2 (row p t) t) +
  8718 * t * (155 * p (R 4) - 21 * t) +
  2496 * (155 * p (R 2) - 21 * t) * p (L 6) +
  2496 * (155 * p (R 2) - 21 * t) * p (L 7) +
  7260 * (155 * p (R 4) - 21 * t) * p (R 5) +
  8830 * (155 * p (R 4) - 21 * t) * p (R 6) +
  6360 * (155 * p (R 5) - 21 * t) * p (L 6) +
  6360 * (155 * p (R 5) - 21 * t) * p (L 7) +
  3540 * (155 * p (R 5) - 21 * t) * p (R 0) +
  7932 * (155 * p (R 6) - 16 * t) * p (L 6) +
  7932 * (155 * p (R 6) - 16 * t) * p (L 7) +
  5110 * (155 * p (R 6) - 16 * t) * p (R 0) +
  4860 * (155 * p (R 7) - 16 * t) * p (R 5) +
  6430 * (155 * p (R 7) - 16 * t) * p (R 6)

noncomputable def remainder (p : V → ℝ) : ℝ :=
  p (L 0) * (96415 * p (L 0) + 192830 * p (L 1) + 192830 * p (L 2) + 192830 * p (L 3) + 192830 * p (L 4) + 246150 * p (L 5) + 334092 * p (L 6) + 334092 * p (L 7) + 770810 * p (R 0) + 427190 * p (R 1) + 1544740 * p (R 2) + 940 * p (R 3) + 198720 * p (R 4) + 240370 * p (R 5) + 567000 * p (R 7)) +
  p (L 1) * (96415 * p (L 1) + 192830 * p (L 2) + 192830 * p (L 3) + 192830 * p (L 4) + 246150 * p (L 5) + 334092 * p (L 6) + 334092 * p (L 7) + 770810 * p (R 0) + 427190 * p (R 1) + 1544740 * p (R 2) + 940 * p (R 3) + 198720 * p (R 4) + 240370 * p (R 5) + 567000 * p (R 7)) +
  p (L 2) * (96415 * p (L 2) + 192830 * p (L 3) + 192830 * p (L 4) + 246150 * p (L 5) + 334092 * p (L 6) + 334092 * p (L 7) + 770810 * p (R 0) + 427190 * p (R 1) + 1544740 * p (R 2) + 940 * p (R 3) + 198720 * p (R 4) + 240370 * p (R 5) + 567000 * p (R 7)) +
  p (L 3) * (96415 * p (L 3) + 192830 * p (L 4) + 246150 * p (L 5) + 334092 * p (L 6) + 334092 * p (L 7) + 770810 * p (R 0) + 427190 * p (R 1) + 1544740 * p (R 2) + 940 * p (R 3) + 198720 * p (R 4) + 240370 * p (R 5) + 567000 * p (R 7)) +
  p (L 4) * (96415 * p (L 4) + 246150 * p (L 5) + 334092 * p (L 6) + 334092 * p (L 7) + 770810 * p (R 0) + 427190 * p (R 1) + 1544740 * p (R 2) + 940 * p (R 3) + 198720 * p (R 4) + 240370 * p (R 5) + 567000 * p (R 7)) +
  p (L 5) * (2215885 * p (L 5) + 2453562 * p (L 6) + 2453562 * p (L 7) + 2890280 * p (R 0) + 480510 * p (R 1) + 3664210 * p (R 2) + 4186560 * p (R 3) + 252040 * p (R 4) + 293690 * p (R 5) + 53320 * p (R 6) + 2686470 * p (R 7)) +
  p (L 6) * (237677 * p (L 6) + 475354 * p (L 7) + 912072 * p (R 0) + 568452 * p (R 1) + 6732 * p (R 2) + 2208352 * p (R 3) + 339982 * p (R 4) + 22032 * p (R 5) + 25322 * p (R 6) + 708262 * p (R 7)) +
  p (L 7) * (237677 * p (L 7) + 912072 * p (R 0) + 568452 * p (R 1) + 6732 * p (R 2) + 2208352 * p (R 3) + 339982 * p (R 4) + 22032 * p (R 5) + 25322 * p (R 6) + 708262 * p (R 7)) +
  p (R 0) * (674395 * p (R 0) + 1005170 * p (R 1) + 2122720 * p (R 2) + 2645070 * p (R 3) + 776700 * p (R 4) + 21650 * p (R 5) + 24630 * p (R 6) + 1144980 * p (R 7)) +
  p (R 1) * (330775 * p (R 1) + 1779100 * p (R 2) + 1580700 * p (R 3) + 433080 * p (R 4) + 474730 * p (R 5) + 234360 * p (R 6) + 801360 * p (R 7)) +
  p (R 2) * (1448325 * p (R 2) + 7450 * p (R 3) + 1550630 * p (R 4) + 1592280 * p (R 5) + 6510 * p (R 6) + 1918910 * p (R 7)) +
  p (R 3) * (3316075 * p (R 3) + 6830 * p (R 4) + 2739280 * p (R 5) + 2498910 * p (R 6) + 375110 * p (R 7)) +
  p (R 4) * (102305 * p (R 4) + 26160 * p (R 5) + 29140 * p (R 6) + 572890 * p (R 7)) +
  p (R 5) * (1489355 * p (R 5) + 2738340 * p (R 6) + 22440 * p (R 7)) +
  p (R 6) * (1248985 * p (R 6) + 25420 * p (R 7)) +
  p (R 7) * (470585 * p (R 7))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
theorem remainder_nonnegative (p : V → ℝ) (hp : ∀ v, 0 ≤ p v) :
    0 ≤ remainder p := by
  have h0 := hp (L 0)
  have h1 := hp (L 1)
  have h2 := hp (L 2)
  have h3 := hp (L 3)
  have h4 := hp (L 4)
  have h5 := hp (L 5)
  have h6 := hp (L 6)
  have h7 := hp (L 7)
  have h8 := hp (R 0)
  have h9 := hp (R 1)
  have h10 := hp (R 2)
  have h11 := hp (R 3)
  have h12 := hp (R 4)
  have h13 := hp (R 5)
  have h14 := hp (R 6)
  have h15 := hp (R 7)
  unfold remainder
  positivity

set_option maxRecDepth 30000 in
set_option maxHeartbeats 16000000 in
theorem moment_identity (p : V → ℝ) :
    combined p (∑ v, p v) = 3317 * (∑ v, p v) ^ 2 + remainder p := by
  simp only [sum_V, combined, row, energy0, energy1, energy2, remainder]
  norm_num [lower, L, R] <;> ring

theorem one_small_energy (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hs : (∑ v, p v) = 1)
    (hu : ∀ v, 155 * p v ≤ upper v - lower v) :
    energy0 (row p 1) 1 < 40000 ∨
      energy1 (row p 1) 1 < 40000 ∨ energy2 (row p 1) 1 < 40000 := by
  by_contra! hh
  obtain ⟨h0, h1, h2⟩ := hh
  have hc := moment_identity p
  rw [hs] at hc
  have hr := remainder_nonnegative p hp
  have hb : (3317 : ℝ) ≤ combined p 1 := by nlinarith only [hc, hr]
  have hmarg : 155 * p (R 4) - 21 ≤ 0 := by
    have h := hu (R 4)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt0 : (155 * p (R 2) - 21) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    have h := hu (R 2)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt1 : (155 * p (R 2) - 21) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    have h := hu (R 2)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt2 : (155 * p (R 4) - 21) * p (R 5) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 5))
    have h := hu (R 4)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt3 : (155 * p (R 4) - 21) * p (R 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 6))
    have h := hu (R 4)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt4 : (155 * p (R 5) - 21) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    have h := hu (R 5)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt5 : (155 * p (R 5) - 21) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    have h := hu (R 5)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt6 : (155 * p (R 5) - 21) * p (R 0) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 0))
    have h := hu (R 5)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt7 : (155 * p (R 6) - 16) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    have h := hu (R 6)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt8 : (155 * p (R 6) - 16) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    have h := hu (R 6)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt9 : (155 * p (R 6) - 16) * p (R 0) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 0))
    have h := hu (R 6)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt10 : (155 * p (R 7) - 16) * p (R 5) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 5))
    have h := hu (R 7)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  have rlt11 : (155 * p (R 7) - 16) * p (R 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 6))
    have h := hu (R 7)
    norm_num [upper, lower, L, R] at h
    linarith only [h]
  unfold combined at hb
  nlinarith only [hb, h0, h1, h2, hmarg, rlt0, rlt1, rlt2, rlt3, rlt4, rlt5, rlt6, rlt7, rlt8, rlt9, rlt10, rlt11]

theorem three_mask_sparse (w : V → ℝ) (hsum : (∑ v, w v) = 1)
    (hb : ∀ v, lower v ≤ 1000 * w v ∧ 1000 * w v ≤ upper v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ mass w I ≤ 1 / 2 ∧
      1 / 2 - mass w I ≤ w j ∧ 25 * Q (choose w I j) < 1 := by
  let p : V → ℝ := fun v => (1000 * w v - lower v) / 155
  have hp (v : V) : 0 ≤ p v := div_nonneg (sub_nonneg.mpr (hb v).1) (by norm_num)
  have hu (v : V) : 155 * p v ≤ upper v - lower v := by
    dsimp only [p]
    linarith only [(hb v).2]
  have hs : (∑ v, p v) = 1 := by
    rw [sum_V] at hsum ⊢
    dsimp only [p]
    norm_num [lower, L, R]
    linarith only [hsum]
  have heq : row p 1 = fun v => 1000 * w v := by
    funext v
    dsimp only [row, p]
    ring
  have hh := one_small_energy p hp hs hu
  rw [heq] at hh
  rcases hh with h | h | h
  · obtain ⟨hj, hm, hr⟩ := feasible0 w hb
    refine ⟨mask0, (R 0), hj, hm, hr, ?_⟩
    rw [graph_energy0] at h
    linarith only [h]
  · obtain ⟨hj, hm, hr⟩ := feasible1 w hb
    refine ⟨mask1, (R 4), hj, hm, hr, ?_⟩
    rw [graph_energy1] at h
    linarith only [h]
  · obtain ⟨hj, hm, hr⟩ := feasible2 w hb
    refine ⟨mask2, (R 4), hj, hm, hr, ?_⟩
    rw [graph_energy2] at h
    linarith only [h]

end MathFleetVegaLift

namespace MathFleetVegaLift

open MathFleetVegaStructure
open scoped BigOperators

def trimmed1 : Finset V := {L 6, L 7, R 0, R 2, R 3, R 7}

theorem trimmed_mass1 (w : V → ℝ) :
    mass w trimmed1 = w (L 6) + w (L 7) + w (R 0) + w (R 2) + w (R 3) + w (R 7) := by
  norm_num [mass, trimmed1, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem trimmed_energy1 (w : V → ℝ) :
    Q (choose w trimmed1 (L 5)) =
      2 * (w (L 6) * w (R 2) + w (L 7) * w (R 2) + w (R 2) * w (R 3) + w (R 3) * w (R 7)) := by
  rw [Q_expansion]
  simp only [choose, trimmed_mass1]
  norm_num [trimmed1, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

def trimmed2 : Finset V := {L 0, L 1, L 2, R 3, R 5, R 6}

theorem trimmed_mass2 (w : V → ℝ) :
    mass w trimmed2 = w (L 0) + w (L 1) + w (L 2) + w (R 3) + w (R 5) + w (R 6) := by
  norm_num [mass, trimmed2, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem trimmed_energy2 (w : V → ℝ) :
    Q (choose w trimmed2 (R 1)) =
      2 * (w (L 0) * w (R 3) + w (L 1) * w (R 3) + w (L 2) * w (R 3)) := by
  rw [Q_expansion]
  simp only [choose, trimmed_mass2]
  norm_num [trimmed2, L, R, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem five_cap_linear (w : V → ℝ) (hsum : (∑ v, w v) = 1)
    (hf : ∀ v, lower v ≤ 1000 * w v) :
    mass w mask0 ≤ 1/2 ∧ 1/2 - mass w mask0 ≤ w (R 0) ∧
    1/2 - mass w mask1 ≤ w (R 4) ∧ 1/2 - mass w mask2 ≤ w (R 4) ∧
    mass w trimmed1 ≤ 1/2 ∧ mass w trimmed2 ≤ 1/2 ∧
    (w (L 6) + w (L 7) + w (R 3)) + (w (R 2) + w (R 7)) ≤ 1/4 ∧
    (w (L 0) + w (L 1) + w (L 2)) + w (R 3) ≤ 1/4 := by
  have h0 := hf (L 0)
  have h1 := hf (L 1)
  have h2 := hf (L 2)
  have h3 := hf (L 3)
  have h4 := hf (L 4)
  have h5 := hf (L 5)
  have h6 := hf (L 6)
  have h7 := hf (L 7)
  have h8 := hf (R 0)
  have h9 := hf (R 1)
  have h10 := hf (R 2)
  have h11 := hf (R 3)
  have h12 := hf (R 4)
  have h13 := hf (R 5)
  have h14 := hf (R 6)
  have h15 := hf (R 7)
  rw [sum_V] at hsum
  norm_num [lower, L, R] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
  rw [mass0, mass1, mass2, trimmed_mass1, trimmed_mass2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith only [hsum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

theorem bipartite_quarter_budget {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1/4) (hq : q ≤ 2*a*b) : 25*q < 1 := by
  have hpos : 0 ≤ 1/4 + (a + b) := by positivity
  nlinarith only [hq, sq_nonneg (a-b), mul_nonneg (sub_nonneg.mpr hab) hpos]

theorem trimmed_sparse1 (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h : (w (L 6) + w (L 7) + w (R 3)) + (w (R 2) + w (R 7)) ≤ 1/4) :
    25 * Q (choose w trimmed1 (L 5)) < 1 := by
  refine bipartite_quarter_budget ?_ ?_ h ?_
  · exact add_nonneg (add_nonneg (hw _) (hw _)) (hw _)
  · exact add_nonneg (hw _) (hw _)
  · rw [trimmed_energy1]
    nlinarith only [mul_nonneg (hw (L 6)) (hw (R 7)), mul_nonneg (hw (L 7)) (hw (R 7))]

theorem trimmed_sparse2 (w : V → ℝ) (hw : ∀ v, 0 ≤ w v)
    (h : (w (L 0) + w (L 1) + w (L 2)) + w (R 3) ≤ 1/4) :
    25 * Q (choose w trimmed2 (R 1)) < 1 := by
  refine bipartite_quarter_budget ?_ ?_ h ?_
  · exact add_nonneg (add_nonneg (hw _) (hw _)) (hw _)
  · exact hw _
  · rw [trimmed_energy2]
    nlinarith only []

theorem one_small_energy_five (p : V → ℝ) (hp : ∀ v, 0 ≤ p v)
    (hs : (∑ v, p v) = 1)
    (u10 : 155 * p (R 2) ≤ 21)
    (u12 : 155 * p (R 4) ≤ 21)
    (u13 : 155 * p (R 5) ≤ 21)
    (u14 : 155 * p (R 6) ≤ 16)
    (u15 : 155 * p (R 7) ≤ 16) :
    energy0 (row p 1) 1 < 40000 ∨
      energy1 (row p 1) 1 < 40000 ∨ energy2 (row p 1) 1 < 40000 := by
  by_contra! hh
  obtain ⟨h0, h1, h2⟩ := hh
  have hc := moment_identity p
  rw [hs] at hc
  have hr := remainder_nonnegative p hp
  have hb : (3317 : ℝ) ≤ combined p 1 := by nlinarith only [hc, hr]
  have hmarg : 155 * p (R 4) - 21 ≤ 0 := by
    linarith only [u12]
  have rlt0 : (155 * p (R 2) - 21) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    linarith only [u10]
  have rlt1 : (155 * p (R 2) - 21) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    linarith only [u10]
  have rlt2 : (155 * p (R 4) - 21) * p (R 5) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 5))
    linarith only [u12]
  have rlt3 : (155 * p (R 4) - 21) * p (R 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 6))
    linarith only [u12]
  have rlt4 : (155 * p (R 5) - 21) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    linarith only [u13]
  have rlt5 : (155 * p (R 5) - 21) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    linarith only [u13]
  have rlt6 : (155 * p (R 5) - 21) * p (R 0) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 0))
    linarith only [u13]
  have rlt7 : (155 * p (R 6) - 16) * p (L 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 6))
    linarith only [u14]
  have rlt8 : (155 * p (R 6) - 16) * p (L 7) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (L 7))
    linarith only [u14]
  have rlt9 : (155 * p (R 6) - 16) * p (R 0) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 0))
    linarith only [u14]
  have rlt10 : (155 * p (R 7) - 16) * p (R 5) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 5))
    linarith only [u15]
  have rlt11 : (155 * p (R 7) - 16) * p (R 6) ≤ 0 := by
    apply mul_nonpos_of_nonpos_of_nonneg _ (hp (R 6))
    linarith only [u15]
  unfold combined at hb
  nlinarith only [hb, h0, h1, h2, hmarg, rlt0, rlt1, rlt2, rlt3, rlt4, rlt5, rlt6, rlt7, rlt8, rlt9, rlt10, rlt11]

theorem five_cap_sparse (w : V → ℝ) (hsum : (∑ v, w v) = 1)
    (hf : ∀ v, lower v ≤ 1000 * w v)
    (h10 : 1000 * w (R 2) ≤ 42)
    (h12 : 1000 * w (R 4) ≤ 182)
    (h13 : 1000 * w (R 5) ≤ 176)
    (h14 : 1000 * w (R 6) ≤ 16)
    (h15 : 1000 * w (R 7) ≤ 16) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ mass w I ≤ 1/2 ∧
      1/2 - mass w I ≤ w j ∧ 25 * Q (choose w I j) < 1 := by
  obtain ⟨hm0, hr0, hr1, hr2, htrim1, htrim2, hsub1, hsub2⟩ :=
    five_cap_linear w hsum hf
  have hw (v : V) : 0 ≤ w v := by
    have hl : 0 ≤ lower v := by
      rcases v with i | i <;> fin_cases i <;> norm_num [lower]
    linarith only [hl, hf v]
  by_cases hm1 : mass w mask1 ≤ 1/2
  · by_cases hm2 : mass w mask2 ≤ 1/2
    · let p : V → ℝ := fun v => (1000 * w v - lower v) / 155
      have hp (v : V) : 0 ≤ p v := div_nonneg (sub_nonneg.mpr (hf v)) (by norm_num)
      have hs : (∑ v, p v) = 1 := by
        rw [sum_V] at hsum ⊢
        dsimp only [p]
        norm_num [lower, L, R]
        linarith only [hsum]
      have u10 : 155 * p (R 2) ≤ 21 := by
        norm_num [p, lower, L, R]
        linarith only [h10]
      have u12 : 155 * p (R 4) ≤ 21 := by
        norm_num [p, lower, L, R]
        linarith only [h12]
      have u13 : 155 * p (R 5) ≤ 21 := by
        norm_num [p, lower, L, R]
        linarith only [h13]
      have u14 : 155 * p (R 6) ≤ 16 := by
        norm_num [p, lower, L, R]
        linarith only [h14]
      have u15 : 155 * p (R 7) ≤ 16 := by
        norm_num [p, lower, L, R]
        linarith only [h15]
      have eqrow : row p 1 = fun v => 1000 * w v := by
        funext v
        dsimp only [row, p]
        ring
      have hh := one_small_energy_five p hp hs u10 u12 u13 u14 u15
      rw [eqrow] at hh
      rcases hh with h | h | h
      · refine ⟨mask0, R 0, by decide, hm0, hr0, ?_⟩
        rw [graph_energy0] at h
        linarith only [h]
      · refine ⟨mask1, R 4, by decide, hm1, hr1, ?_⟩
        rw [graph_energy1] at h
        linarith only [h]
      · refine ⟨mask2, R 4, by decide, hm2, hr2, ?_⟩
        rw [graph_energy2] at h
        linarith only [h]
    · refine ⟨trimmed2, R 1, by decide, htrim2, ?_, trimmed_sparse2 w hw hsub2⟩
      rw [trimmed_mass2]
      rw [mass2] at hm2
      linarith only [hm2]
  · refine ⟨trimmed1, L 5, by decide, htrim1, ?_, trimmed_sparse1 w hw hsub1⟩
    rw [trimmed_mass1]
    rw [mass1] at hm1
    linarith only [hm1]

end MathFleetVegaLift

namespace MathFleetCanonicalVega

open scoped Classical

def FiveCapRegion (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  (∀ v, MathFleetVegaLift.lower v ≤ 1000 * w v) ∧
  1000 * w (MathFleetVegaStructure.R 2) ≤ 42 ∧
  1000 * w (MathFleetVegaStructure.R 4) ≤ 182 ∧
  1000 * w (MathFleetVegaStructure.R 5) ≤ 176 ∧
  1000 * w (MathFleetVegaStructure.R 6) ≤ 16 ∧
  1000 * w (MathFleetVegaStructure.R 7) ≤ 16

def RemainingFiveCap : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 17 / 80) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    (¬ ∃ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20) →
    (¬ FiveCapRegion w) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem H1_of_remaining_five_cap (hr : RemainingFiveCap) : H1 := by
  apply H1_of_residual
  unfold Residual
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight hfar
  have from_mask :
      (∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        MathFleetVegaStructure.mass w I ≤ 1 / 2 ∧ 1 / 2 - MathFleetVegaStructure.mass w I ≤ w j ∧
        25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1) →
      ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
        25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1 := by
    rintro ⟨I,j,hj,hm,hc,hq⟩
    exact ⟨I,j,hj,hm,hc, by rwa [shift_mask_energy]⟩
  by_cases lit : ∃ c : Fin 5 → MathFleetVegaStructure.V,
      (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20
  · obtain ⟨c, hc, hwc, hout⟩ := lit
    have hi : ∀ I : Finset MathFleetVegaStructure.V, (∀ x ∈ I, ∀ y ∈ I, ¬ graph.Adj x y) →
        (∑ v ∈ I, w v) ≤ 2 / 5 := fun I hI => le_of_lt (hind I hI)
    exact from_mask (MathFleetC5Incidence.literal_cycle_sparse_mask graph c
      MathFleetVegaStructure.adj_triangle_free hc w hw hs hi hwc hout)
  by_cases hbox : FiveCapRegion w
  · obtain ⟨hf,h10,h12,h13,h14,h15⟩ := hbox
    obtain ⟨I,j,hj,hm,he,hq⟩ := MathFleetVegaLift.five_cap_sparse w hs hf h10 h12 h13 h14 h15
    exact from_mask ⟨I,j,hj,hm,he,le_of_lt hq⟩
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight hfar lit hbox

end MathFleetCanonicalVega

namespace MathFleetHeavyVertex

/- A vertex and a maximum-degree neighborhood inside its nonneighbors. -/
theorem degree_weight_fractional
    {W : Type*} [Fintype W] [DecidableEq W]
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z : W, w z) = 1)
    (hind : ∀ I : Finset W, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : W) (hv : (1 / 25 : ℝ) ≤
      (1 - w v - (∑ z : W, if R v z then w z else 0)) * (w v - 1 / 10) ∨
      1 / 5 ≤ w v) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧
      25 * (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  have hloop : ∀ z, ¬ R z z := by
    intro z hz
    exact hTF z z z hz hz hz
  have hvhi : w v ≤ 2 / 5 := by
    have h := hind {v} (by
      intro x hx y hy
      have hxv : x = v := Finset.mem_singleton.mp hx
      have hyv : y = v := Finset.mem_singleton.mp hy
      subst x
      subst y
      exact hloop v)
    simpa using h
  let N : Finset W := Finset.univ.filter (R v)
  let S : Finset W := Finset.univ.filter (fun z => z ≠ v ∧ ¬ R v z)
  have hvS : v ∉ S := by simp [S]
  have hNind : ∀ x ∈ N, ∀ y ∈ N, ¬ R x y := by
    intro x hx y hy
    exact hTF x v y (hSymm v x (Finset.mem_filter.mp hx).2)
      (Finset.mem_filter.mp hy).2
  have hNm : (∑ z ∈ N, w z) ≤ 2 / 5 := hind N hNind
  let M : ℝ := ∑ z ∈ S, w z
  let h : ℝ := 1 / 2 - w v
  have hpart : w v + (∑ z ∈ N, w z) + M = 1 := by
    have hs :
        (∑ z : W, w z) =
          ∑ z : W, ((if z = v then w v else 0) +
            (if R v z then w z else 0) +
            (if z ≠ v ∧ ¬ R v z then w z else 0)) := by
      apply Finset.sum_congr rfl
      intro z _
      by_cases hz : z = v
      · subst z
        simp [hloop v]
      · by_cases hr : R v z <;> simp [hz, hr]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
    have hs' : (∑ z : W, w z) = w v + (∑ z ∈ N, w z) + M := by
      simpa [N, S, M, Finset.sum_filter] using hs
    linarith only [hs', hsum]
  have hMlo : 3 / 5 - w v ≤ M := by linarith only [hpart, hNm]
  have hMpos : 0 < M := by linarith only [hMlo, hvhi]
  have hh0 : 0 ≤ h := by dsimp [h]; linarith only [hvhi]
  have hhM : h ≤ M := by dsimp [h]; linarith only [hMlo]
  have hcrit : (1 / 25 : ℝ) ≤ M * (w v - 1 / 10) := by
    rcases hv with hc | hc
    · have hNsum : (∑ z ∈ N, w z) = ∑ z : W, if R v z then w z else 0 := by
        simp only [N, Finset.sum_filter]
      rw [hNsum] at hpart
      have hMeq : M = 1 - w v - (∑ z : W, if R v z then w z else 0) := by
        linarith only [hpart]
      rw [hMeq]
      exact hc
    · have hsq := mul_nonneg (sub_nonneg.mpr hc)
          (show 0 ≤ 1 / 2 - w v by linarith only [hvhi])
      have hmul := mul_le_mul_of_nonneg_right hMlo
          (show 0 ≤ w v - 1 / 10 by linarith only [hc])
      nlinarith only [hsq, hmul]
  let dS : W → ℝ := fun u => ∑ y ∈ S, if R u y then w y else 0
  have hdS : ∀ u ∈ S, dS u ≤ 2 / 5 - w v := by
    intro u hu
    let T : Finset W := S.filter (R u)
    have hvT : v ∉ T := by simp only [T, Finset.mem_filter]; tauto
    have hTind : ∀ x ∈ insert v T, ∀ y ∈ insert v T, ¬ R x y := by
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hxv | hxT
      · subst x
        rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          exact hloop v
        · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hyT).1).2.2
      · rcases Finset.mem_insert.mp hy with hyv | hyT
        · subst y
          intro hxy
          exact (Finset.mem_filter.mp (Finset.mem_filter.mp hxT).1).2.2
            (hSymm x v hxy)
        · exact hTF x u y (hSymm u x (Finset.mem_filter.mp hxT).2)
            (Finset.mem_filter.mp hyT).2
    have hbound := hind (insert v T) hTind
    have hmass : (∑ z ∈ insert v T, w z) = w v + dS u := by
      rw [Finset.sum_insert hvT]
      simp only [T, dS, Finset.sum_filter]
    rw [hmass] at hbound
    linarith only [hbound]
  have hSne : S.Nonempty := by
    by_cases he : S = ∅
    · have hzero : M = 0 := by simp [M, he]
      exact False.elim ((ne_of_gt hMpos) hzero)
    · exact Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S dS hSne
  let m : ℝ := dS u
  let K : Finset W := S.filter (R u)
  have hmK : (∑ z ∈ K, w z) = m := by simp only [K, m, dS, Finset.sum_filter]
  have hm0 : 0 ≤ m := by
    rw [← hmK]
    exact Finset.sum_nonneg (fun z _ => hw z)
  have hmhi : m ≤ 2 / 5 - w v := hdS u huS
  have hden : 0 < M - m := by linarith only [hMlo, hmhi]
  have hnum : 0 ≤ h - m := by dsimp only [h]; linarith only [hmhi]
  let c : ℝ := (h - m) / (M - m)
  have hc0 : 0 ≤ c := div_nonneg hnum (le_of_lt hden)
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by linarith only [hhM])
  have hcm : c * (M - m) = h - m := div_mul_cancel₀ _ (ne_of_gt hden)
  let E : ℝ := ∑ x ∈ S, ∑ y ∈ S, if R x y then w x * w y else 0
  have hE : E ≤ M * m := by
    calc
      E = ∑ x ∈ S, w x * dS x := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [dS]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hr : R x y <;> simp [hr]
      _ ≤ ∑ x ∈ S, w x * m := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (hmax x hx) (hw x)
      _ = M * m := by rw [← Finset.sum_mul]
  let f : W → ℝ := fun z => if z ∈ K then w z else c * w z
  have hfbound : ∀ z, 0 ≤ f z ∧ f z ≤ w z := by
    intro z
    by_cases hz : z ∈ K
    · simp only [f, if_pos hz]
      exact ⟨hw z, le_rfl⟩
    · simp only [f, if_neg hz]
      exact ⟨mul_nonneg hc0 (hw z), by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (hw z)⟩
  have hKfilter : S.filter (fun z => z ∈ K) = K := by
    ext z
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hz⟩
  have hfsum : (∑ z ∈ S, f z) = h := by
    have heq : ∀ z, f z = c * w z + (if z ∈ K then (1 - c) * w z else 0) := by
      intro z
      by_cases hz : z ∈ K <;> simp [f, hz] <;> ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      hKfilter, ← Finset.mul_sum, hmK]
    change c * M + (1 - c) * m = h
    nlinarith only [hcm]
  let s : W → ℝ := fun z => if z = v then w v else if z ∈ S then f z else 0
  have hsbound : ∀ z, 0 ≤ s z ∧ s z ≤ w z := by
    intro z
    by_cases hz : z = v
    · subst z
      simp only [s, if_pos rfl]
      exact ⟨hw v, le_rfl⟩
    · by_cases hzS : z ∈ S
      · simpa only [s, if_neg hz, if_pos hzS] using hfbound z
      · simp only [s, if_neg hz, if_neg hzS]
        exact ⟨le_rfl, hw z⟩
  have hfilter : Finset.univ.filter (fun z : W => z ∈ S) = S := by ext z; simp
  have hssum : (∑ z : W, s z) = 1 / 2 := by
    have heq : ∀ z, s z = (if z = v then w v else 0) + (if z ∈ S then f z else 0) := by
      intro z
      by_cases hz : z = v
      · subst z; simp [s, hvS]
      · simp [s, hz]
    simp_rw [heq]
    rw [Finset.sum_add_distrib]
    have hsingle : (∑ z : W, if z = v then w v else 0) = w v := by simp
    rw [hsingle, ← Finset.sum_filter, hfilter, hfsum]
    dsimp only [h]
    ring
  have hKInd : ∀ x ∈ K, ∀ y ∈ K, ¬ R x y := by
    intro x hx y hy
    exact hTF x u y (hSymm u x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2
  have htermS : ∀ x y : W, R x y → f x * f y ≤ c * (w x * w y) := by
    intro x y hxy
    by_cases hx : x ∈ K
    · have hy : y ∉ K := fun hy => hKInd x hx y hy hxy
      simp only [f, if_pos hx, if_neg hy]
      exact le_of_eq (by ring)
    · calc
        f x * f y = c * w x * f y := by simp only [f, if_neg hx]
        _ ≤ c * w x * w y := mul_le_mul_of_nonneg_left (hfbound y).2 (mul_nonneg hc0 (hw x))
        _ = c * (w x * w y) := by ring
  have hQ : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ c * E := by
    have hterm : ∀ x y : W,
        (if R x y then s x * s y else 0) ≤
        if x ∈ S then if y ∈ S then c * (if R x y then w x * w y else 0)
          else 0 else 0 := by
      intro x y
      by_cases hr : R x y
      · by_cases hx : x = v
        · subst x
          have hy : y ≠ v := by intro hy; subst y; exact hloop v hr
          have hyS : y ∉ S := fun hyS => (Finset.mem_filter.mp hyS).2.2 hr
          simp [s, hr, hy, hyS, hvS]
        · by_cases hy : y = v
          · subst y
            have hxS : x ∉ S := fun hxS =>
              (Finset.mem_filter.mp hxS).2.2 (hSymm x v hr)
            simp [s, hr, hx, hxS, hvS]
          · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
            · simpa only [s, if_pos hr, if_neg hx, if_neg hy, if_pos hxS, if_pos hyS]
                using htermS x y hr
            all_goals simp [s, hr, hx, hy, hxS, hyS]
      · simp [hr]
    have hinner : ∀ x : W,
        (∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0) =
        if x ∈ S then c * (∑ y ∈ S, if R x y then w x * w y else 0) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [if_pos hx]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
      · simp [hx]
    calc
      _ ≤ ∑ x : W, ∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0 :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
      _ = c * E := by
        simp_rw [hinner]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  have hsquare : 0 ≤ M * (m - 1 / 5) ^ 2 :=
    mul_nonneg (le_of_lt hMpos) (sq_nonneg _)
  have hmargin : 0 ≤ m * (M * (w v - 1 / 10) - 1 / 25) :=
    mul_nonneg hm0 (sub_nonneg.mpr hcrit)
  have hfrac : 25 * m * M * (h - m) ≤ M - m := by
    dsimp only [h]
    nlinarith only [hsquare, hmargin]
  have hfinal : 25 * (c * (M * m)) ≤ 1 := by
    by_contra hn
    have hbad := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hden
    have heq : (25 * (c * (M * m))) * (M - m) = 25 * m * M * (h - m) := by
      calc
        _ = 25 * m * M * (c * (M - m)) := by ring
        _ = _ := by rw [hcm]
    nlinarith only [hfrac, hbad, heq]
  refine ⟨s, hsbound, hssum, ?_⟩
  have hupper := hQ.trans (mul_le_mul_of_nonneg_left hE hc0)
  nlinarith only [hupper, hfinal]

theorem degree_weight_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : (1 / 25 : ℝ) ≤
      (1 - w v - (∑ z : V, if G.Adj v z then w z else 0)) * (w v - 1 / 10)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := degree_weight_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v (Or.inl hv)
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

theorem one_fifth_vertex_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hsum : (∑ z, w z) = 1)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (v : V) (hv : 1 / 5 ≤ w v) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := degree_weight_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hsum hind v (Or.inr hv)
  obtain ⟨I, j, hj, hI, hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI, hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

end MathFleetHeavyVertex

namespace MathFleetHeavyVertex

/- I is filled in full. S lies outside I, with no edges between I and S. -/
theorem independent_base_fractional
    {W : Type*} [Fintype W] [DecidableEq W]
    (R : W → W → Prop) [DecidableRel R]
    (hSymm : ∀ x y, R x y → R y x)
    (hTF : ∀ x y z, R x y → R y z → ¬ R x z)
    (w : W → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hind : ∀ I : Finset W, (∀ x ∈ I, ∀ y ∈ I, ¬ R x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (I S : Finset W)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y)
    (hIS : Disjoint I S)
    (hcross : ∀ x ∈ I, ∀ y ∈ S, ¬ R x y)
    (hcrit : (1 / 25 : ℝ) ≤ (∑ z ∈ S, w z) * ((∑ z ∈ I, w z) - 1 / 10)) :
    ∃ s : W → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧
      (∑ z : W, s z) = 1 / 2 ∧
      25 * (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ 1 := by
  classical
  let a : ℝ := ∑ z ∈ I, w z
  let M : ℝ := ∑ z ∈ S, w z
  let h : ℝ := 1 / 2 - a
  change (1 / 25 : ℝ) ≤ M * (a - 1 / 10) at hcrit
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun z _ => hw z)
  have hMpos : 0 < M := by
    by_contra hn
    have hz : M = 0 := le_antisymm (le_of_not_gt hn) hM0
    rw [hz, zero_mul] at hcrit
    norm_num at hcrit
  have haPos : 0 < a - 1 / 10 := by
    by_contra hn
    have hx := mul_nonpos_of_nonneg_of_nonpos hM0 (le_of_not_gt hn)
    linarith only [hcrit, hx]
  have hhM : h ≤ M := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) haPos
    dsimp only [h] at hp
    nlinarith only [hcrit, hp, sq_nonneg (a - 3 / 10)]
  let dS : W → ℝ := fun u => ∑ y ∈ S, if R u y then w y else 0
  have hSne : S.Nonempty := by
    by_cases he : S = ∅
    · have hzero : M = 0 := by simp [M, he]
      exact False.elim ((ne_of_gt hMpos) hzero)
    · exact Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨u, huS, hmax⟩ := Finset.exists_max_image S dS hSne
  let m : ℝ := dS u
  let K : Finset W := S.filter (R u)
  have hmK : (∑ z ∈ K, w z) = m := by simp only [K, m, dS, Finset.sum_filter]
  have hm0 : 0 ≤ m := by
    rw [← hmK]
    exact Finset.sum_nonneg (fun z _ => hw z)

  have hKS : K ⊆ S := fun _ hz => (Finset.mem_filter.mp hz).1
  have hIK : Disjoint I K := by
    rw [Finset.disjoint_left]
    intro z hzI hzK
    exact Finset.disjoint_left.mp hIS hzI (hKS hzK)
  have hKInd : ∀ x ∈ K, ∀ y ∈ K, ¬ R x y := by
    intro x hx y hy
    exact hTF x u y (hSymm u x (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hy).2
  have hUI : ∀ x ∈ I ∪ K, ∀ y ∈ I ∪ K, ¬ R x y := by
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact hI x hx y hy
    · exact hcross x hx y (hKS hy)
    · intro hxy
      exact hcross y hy x (hKS hx) (hSymm x y hxy)
    · exact hKInd x hx y hy
  have hUIbound := hind (I ∪ K) hUI
  rw [Finset.sum_union hIK, hmK] at hUIbound
  change a + m ≤ 2 / 5 at hUIbound
  have hmhi : m ≤ 2 / 5 - a := by linarith only [hUIbound]
  have hden : 0 < M - m := by dsimp only [h] at hhM; linarith only [hhM, hmhi]
  have hnum : 0 ≤ h - m := by dsimp only [h]; linarith only [hmhi]
  let c : ℝ := (h - m) / (M - m)
  have hc0 : 0 ≤ c := div_nonneg hnum (le_of_lt hden)
  have hc1 : c ≤ 1 := (div_le_one hden).mpr (by linarith only [hhM])
  have hcm : c * (M - m) = h - m := div_mul_cancel₀ _ (ne_of_gt hden)
  let E : ℝ := ∑ x ∈ S, ∑ y ∈ S, if R x y then w x * w y else 0
  have hE : E ≤ M * m := by
    calc
      E = ∑ x ∈ S, w x * dS x := by
        apply Finset.sum_congr rfl
        intro x _
        dsimp [dS]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases hr : R x y <;> simp [hr]
      _ ≤ ∑ x ∈ S, w x * m := by
        apply Finset.sum_le_sum
        intro x hx
        exact mul_le_mul_of_nonneg_left (hmax x hx) (hw x)
      _ = M * m := by rw [← Finset.sum_mul]
  let f : W → ℝ := fun z => if z ∈ K then w z else c * w z
  have hfbound : ∀ z, 0 ≤ f z ∧ f z ≤ w z := by
    intro z
    by_cases hz : z ∈ K
    · simp only [f, if_pos hz]
      exact ⟨hw z, le_rfl⟩
    · simp only [f, if_neg hz]
      exact ⟨mul_nonneg hc0 (hw z), by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hc1 (hw z)⟩
  have hKfilter : S.filter (fun z => z ∈ K) = K := by
    ext z
    constructor
    · intro hz
      exact (Finset.mem_filter.mp hz).2
    · intro hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hz⟩
  have hfsum : (∑ z ∈ S, f z) = h := by
    have heq : ∀ z, f z = c * w z + (if z ∈ K then (1 - c) * w z else 0) := by
      intro z
      by_cases hz : z ∈ K <;> simp [f, hz] <;> ring
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
      hKfilter, ← Finset.mul_sum, hmK]
    change c * M + (1 - c) * m = h
    nlinarith only [hcm]

  let s : W → ℝ := fun z => if z ∈ I then w z else if z ∈ S then f z else 0
  have hsbound : ∀ z, 0 ≤ s z ∧ s z ≤ w z := by
    intro z
    by_cases hz : z ∈ I
    · simp only [s, if_pos hz]
      exact ⟨hw z, le_rfl⟩
    · by_cases hzS : z ∈ S
      · simpa only [s, if_neg hz, if_pos hzS] using hfbound z
      · simp only [s, if_neg hz, if_neg hzS]
        exact ⟨le_rfl, hw z⟩
  have hfilter : Finset.univ.filter (fun z : W => z ∈ S) = S := by ext z; simp
  have hfilterI : Finset.univ.filter (fun z : W => z ∈ I) = I := by ext z; simp
  have hssum : (∑ z : W, s z) = 1 / 2 := by
    have heq : ∀ z, s z = (if z ∈ I then w z else 0) + (if z ∈ S then f z else 0) := by
      intro z
      by_cases hz : z ∈ I
      · have hzS : z ∉ S := fun hzS => Finset.disjoint_left.mp hIS hz hzS
        simp [s, hz, hzS]
      · simp [s, hz]
    simp_rw [heq]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilterI,
      ← Finset.sum_filter, hfilter, hfsum]
    change a + (1 / 2 - a) = 1 / 2
    ring
  have htermS : ∀ x y : W, R x y → f x * f y ≤ c * (w x * w y) := by
    intro x y hxy
    by_cases hx : x ∈ K
    · have hy : y ∉ K := fun hy => hKInd x hx y hy hxy
      simp only [f, if_pos hx, if_neg hy]
      exact le_of_eq (by ring)
    · calc
        f x * f y = c * w x * f y := by simp only [f, if_neg hx]
        _ ≤ c * w x * w y := mul_le_mul_of_nonneg_left (hfbound y).2 (mul_nonneg hc0 (hw x))
        _ = c * (w x * w y) := by ring
  have hQ : (∑ x : W, ∑ y : W, if R x y then s x * s y else 0) ≤ c * E := by
    have hterm : ∀ x y : W,
        (if R x y then s x * s y else 0) ≤
        if x ∈ S then if y ∈ S then c * (if R x y then w x * w y else 0)
          else 0 else 0 := by
      intro x y
      by_cases hr : R x y

      · by_cases hx : x ∈ I
        · have hy : y ∉ I := fun hy => hI x hx y hy hr
          have hyS : y ∉ S := fun hyS => hcross x hx y hyS hr
          have hxS : x ∉ S := fun hxS => Finset.disjoint_left.mp hIS hx hxS
          simp [s, hr, hx, hy, hyS, hxS]
        · by_cases hy : y ∈ I
          · have hxS : x ∉ S := fun hxS => hcross y hy x hxS (hSymm x y hr)
            simp [s, hr, hx, hy, hxS]
          · by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
            · simpa only [s, if_pos hr, if_neg hx, if_neg hy, if_pos hxS, if_pos hyS]
                using htermS x y hr
            all_goals simp [s, hr, hx, hy, hxS, hyS]
      · simp [hr]
    have hinner : ∀ x : W,
        (∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0) =
        if x ∈ S then c * (∑ y ∈ S, if R x y then w x * w y else 0) else 0 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [if_pos hx]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
      · simp [hx]
    calc
      _ ≤ ∑ x : W, ∑ y : W, if x ∈ S then if y ∈ S then
          c * (if R x y then w x * w y else 0) else 0 else 0 :=
        Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ => hterm x y))
      _ = c * E := by
        simp_rw [hinner]
        rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
  have hsquare : 0 ≤ M * (m - 1 / 5) ^ 2 :=
    mul_nonneg (le_of_lt hMpos) (sq_nonneg _)
  have hmargin : 0 ≤ m * (M * (a - 1 / 10) - 1 / 25) :=
    mul_nonneg hm0 (sub_nonneg.mpr hcrit)
  have hfrac : 25 * m * M * (h - m) ≤ M - m := by
    dsimp only [h]
    nlinarith only [hsquare, hmargin]
  have hfinal : 25 * (c * (M * m)) ≤ 1 := by
    by_contra hn
    have hbad := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hden
    have heq : (25 * (c * (M * m))) * (M - m) = 25 * m * M * (h - m) := by
      calc
        _ = 25 * m * M * (c * (M - m)) := by ring
        _ = _ := by rw [hcm]
    nlinarith only [hfrac, hbad, heq]
  refine ⟨s, hsbound, hssum, ?_⟩
  have hupper := hQ.trans (mul_le_mul_of_nonneg_left hE hc0)
  nlinarith only [hupper, hfinal]


theorem independent_base_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hind : ∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      (∑ z ∈ I, w z) ≤ 2 / 5)
    (A S : Finset V)
    (hI : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hIS : Disjoint A S)
    (hcross : ∀ x ∈ A, ∀ y ∈ S, ¬ G.Adj x y)
    (hcrit : (1 / 25 : ℝ) ≤ (∑ z ∈ S, w z) * ((∑ z ∈ A, w z) - 1 / 10)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) ≤ 1 := by
  classical
  obtain ⟨s, hs, hmass, hcost⟩ := independent_base_fractional G.Adj
    (fun _ _ h => h.symm) hTF w hw hind A S hI hIS hcross hcrit
  obtain ⟨I, j, hj, hI', hcap, hE⟩ :=
    MathFleetFractionalRounding.half_to_mask G w s hs hmass
  refine ⟨I, j, hj, hI', hcap, ?_⟩
  have hc : 25 * MathFleetFractionalRounding.Q G s ≤ 1 := hcost
  nlinarith only [hE, hc]

end MathFleetHeavyVertex

namespace MathFleetCanonicalVega

open scoped Classical

def HasAnticompleteFill (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  ∃ A S : Finset MathFleetVegaStructure.V,
    (∀ x ∈ A, ∀ y ∈ A, ¬ graph.Adj x y) ∧ Disjoint A S ∧
    (∀ x ∈ A, ∀ y ∈ S, ¬ graph.Adj x y) ∧
    (1 / 25 : ℝ) ≤ (∑ z ∈ S, w z) * ((∑ z ∈ A, w z) - 1 / 10)

def RemainingMixed : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 1 / 5) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    (¬ ∃ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20) →
    (¬ FiveCapRegion w) →
    (¬ HasAnticompleteFill w) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem H1_of_mixed (hr : RemainingMixed) : H1 := by
  apply H1_of_remaining_five_cap
  unfold RemainingFiveCap
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight hfar hlit hbox
  have from_mask :
      (∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        MathFleetVegaStructure.mass w I ≤ 1 / 2 ∧ 1 / 2 - MathFleetVegaStructure.mass w I ≤ w j ∧
        25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1) →
      ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        (∑ v ∈ I, w v) ≤ 1 / 2 ∧ 1 / 2 - (∑ v ∈ I, w v) ≤ w j ∧
        25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1 := by
    rintro ⟨I,j,hj,hm,hc,hq⟩
    exact ⟨I,j,hj,hm,hc, by rwa [shift_mask_energy]⟩
  have hi : ∀ I : Finset MathFleetVegaStructure.V, (∀ x ∈ I, ∀ y ∈ I, ¬ graph.Adj x y) →
      (∑ v ∈ I, w v) ≤ 2 / 5 := fun I hI => le_of_lt (hind I hI)
  by_cases heavy : ∃ v, 1 / 5 ≤ w v
  · obtain ⟨v,hv⟩ := heavy
    exact from_mask (MathFleetHeavyVertex.one_fifth_vertex_mask graph
      MathFleetVegaStructure.adj_triangle_free w hw hs hi v hv)
  have light : ∀ v, w v < 1 / 5 := fun v => lt_of_not_ge (fun h => heavy ⟨v,h⟩)
  by_cases general : HasAnticompleteFill w
  · obtain ⟨A,S,hA,hAS,hcross,hcrit⟩ := general
    exact from_mask (MathFleetHeavyVertex.independent_base_mask graph
      MathFleetVegaStructure.adj_triangle_free w hw hi A S hA hAS hcross hcrit)
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg light hfar hlit hbox general

end MathFleetCanonicalVega

namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem Q_pair_identity {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w g : V → ℝ) :
    Q G (fun x => 2 * g x - w x) + Q G w =
      2 * (Q G g + Q G (fun x => w x - g x)) := by
  have hterm : ∀ x y : V,
      (if G.Adj x y then (2 * g x - w x) * (2 * g y - w y) else 0) +
      (if G.Adj x y then w x * w y else 0) =
      2 * ((if G.Adj x y then g x * g y else 0) +
        (if G.Adj x y then (w x - g x) * (w y - g y) else 0)) := by
    intro x y
    split_ifs <;> ring
  calc
    Q G (fun x => 2 * g x - w x) + Q G w =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y then (2 * g x - w x) * (2 * g y - w y) else 0) +
          (if G.Adj x y then w x * w y else 0)) := by
      simp only [Q, Finset.sum_add_distrib]
    _ = ∑ x : V, ∑ y : V,
        2 * ((if G.Adj x y then g x * g y else 0) +
          (if G.Adj x y then (w x - g x) * (w y - g y) else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm x y
    _ = 2 * (Q G g + Q G (fun x => w x - g x)) := by
      simp only [Q, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem pair_shift_le {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w g : V → ℝ) (u v : V) (huv : u ≠ v) (t : ℝ) (ht : 0 ≤ t)
    (hdeg : (∑ y : V, if G.Adj u y then 2 * g y - w y else 0) ≤
      (∑ y : V, if G.Adj v y then 2 * g y - w y else 0)) :
    Q G (fun x => if x = u then g u + t else if x = v then g v - t else g x) +
      Q G (fun x => w x -
        (if x = u then g u + t else if x = v then g v - t else g x)) ≤
      Q G g + Q G (fun x => w x - g x) := by
  let g' : V → ℝ := fun x =>
    if x = u then g u + t else if x = v then g v - t else g x
  change Q G g' + Q G (fun x => w x - g' x) ≤
    Q G g + Q G (fun x => w x - g x)
  have hshift :
      (fun x => 2 * g' x - w x) =
      (fun x => if x = u then (2 * g u - w u) + 2 * t
        else if x = v then (2 * g v - w v) - 2 * t else 2 * g x - w x) := by
    funext x
    by_cases hx : x = u
    · subst x
      simp only [g', ite_true]
      ring
    · by_cases hxv : x = v
      · subst x
        simp only [g', if_neg hx, ite_true]
        ring
      · simp only [g', if_neg hx, if_neg hxv]
  have ht' : 0 ≤ 2 * t := mul_nonneg (by norm_num) ht
  have hq := quad_shift_le G (fun x => 2 * g x - w x) u v huv (2 * t) ht' hdeg
  change Q G
    (fun x => if x = u then (2 * g u - w u) + 2 * t
      else if x = v then (2 * g v - w v) - 2 * t else 2 * g x - w x) ≤
      Q G (fun x => 2 * g x - w x) at hq
  rw [← hshift] at hq
  have h0 := Q_pair_identity G w g
  have h1 := Q_pair_identity G w g'
  linarith only [hq, h0, h1]

theorem bounded_pair_round {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w f : V → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ w x) :
    ∃ g : V → ℝ, (∀ x, 0 ≤ g x ∧ g x ≤ w x) ∧
      (∑ x, g x) = (∑ x, f x) ∧ (Q G g + Q G (fun x => w x - g x)) ≤
        (Q G f + Q G (fun x => w x - f x)) ∧
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ 1 := by
  classical
  suffices h : ∀ m : ℕ, ∀ g : V → ℝ,
      (Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)).card ≤ m →
      (∀ x, 0 ≤ g x ∧ g x ≤ w x) →
      ∃ k : V → ℝ, (∀ x, 0 ≤ k x ∧ k x ≤ w x) ∧
        (∑ x, k x) = (∑ x, g x) ∧ (Q G k + Q G (fun x => w x - k x)) ≤
          (Q G g + Q G (fun x => w x - g x)) ∧
        (Finset.univ.filter (fun x : V => 0 < k x ∧ k x < w x)).card ≤ 1 by
    exact h _ f (le_refl _) hf
  intro m
  induction m with
  | zero =>
    intro g hcard hg
    exact ⟨g, hg, rfl, le_refl _, by omega⟩
  | succ m ih =>
    intro g hcard hg
    let F := Finset.univ.filter (fun x : V => 0 < g x ∧ g x < w x)
    by_cases hsmall : F.card ≤ 1
    · exact ⟨g, hg, rfl, le_refl _, hsmall⟩
    · have hF2 : 1 < F.card := by omega
      obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hF2
      obtain ⟨u, v, huF, hvF, huv, hdeg⟩ :
          ∃ u v : V, u ∈ F ∧ v ∈ F ∧ u ≠ v ∧
            (∑ y : V, if G.Adj u y then 2 * g y - w y else 0) ≤
              (∑ y : V, if G.Adj v y then 2 * g y - w y else 0) := by
        rcases le_total
          (∑ y : V, if G.Adj a y then 2 * g y - w y else 0)
          (∑ y : V, if G.Adj b y then 2 * g y - w y else 0) with hle | hle
        · exact ⟨a, b, haF, hbF, hab, hle⟩
        · exact ⟨b, a, hbF, haF, hab.symm, hle⟩
      have hu := (Finset.mem_filter.mp huF).2
      have hv := (Finset.mem_filter.mp hvF).2
      let t : ℝ := min (w u - g u) (g v)
      have ht_pos : 0 < t := lt_min (sub_pos.mpr hu.2) hv.1
      have ht : 0 ≤ t := le_of_lt ht_pos
      let g' : V → ℝ := fun x =>
        if x = u then g u + t else if x = v then g v - t else g x
      have hg' : ∀ x, 0 ≤ g' x ∧ g' x ≤ w x := by
        intro x
        by_cases h1 : x = u
        · subst x
          simp only [g', ite_true]
          have hle : t ≤ w u - g u := min_le_left _ _
          constructor <;> linarith [(hg u).1, (hg u).2]
        · by_cases h2 : x = v
          · subst x
            simp only [g', if_neg h1, ite_true]
            have hle : t ≤ g v := min_le_right _ _
            constructor <;> linarith [(hg v).1, (hg v).2]
          · simp only [g', if_neg h1, if_neg h2]
            exact hg x
      have hsum : (∑ x : V, g' x) = (∑ x : V, g x) := by
        have hdiff : ∑ x : V, (g' x - g x) = 0 := by
          have hsub : ∑ x : V, (g' x - g x) =
              ∑ x ∈ ({u, v} : Finset V), (g' x - g x) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp only [g', if_neg hx.1, if_neg hx.2, sub_self]
          rw [hsub, Finset.sum_pair huv]
          simp only [g', ite_true, if_neg huv.symm]
          ring
        rw [Finset.sum_sub_distrib] at hdiff
        linarith
      have hquad : Q G g' + Q G (fun x => w x - g' x) ≤
          Q G g + Q G (fun x => w x - g x) := by
        simpa only [g'] using pair_shift_le G w g u v huv t ht hdeg
      have hFsub : Finset.univ.filter (fun x : V => 0 < g' x ∧ g' x < w x) ⊂ F := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          have hx' := (Finset.mem_filter.mp hx).2
          by_cases h1 : x = u
          · subst x
            exact huF
          · by_cases h2 : x = v
            · subst x
              exact hvF
            · simp only [g', if_neg h1, if_neg h2] at hx'
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx'⟩
        · intro heq
          rcases min_cases (w u - g u) (g v) with ⟨ht1, _⟩ | ⟨ht2, _⟩
          · have hmem : u ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact huF
            have hlt := (Finset.mem_filter.mp hmem).2.2
            simp only [g', ite_true] at hlt
            dsimp only [t] at hlt
            linarith
          · have hmem : v ∈ Finset.univ.filter
                (fun x : V => 0 < g' x ∧ g' x < w x) := by
              rw [heq]
              exact hvF
            have hgt := (Finset.mem_filter.mp hmem).2.1
            simp only [g', if_neg huv.symm, ite_true] at hgt
            dsimp only [t] at hgt
            linarith
      have hcard_lt : (Finset.univ.filter
          (fun x : V => 0 < g' x ∧ g' x < w x)).card < F.card :=
        Finset.card_lt_card hFsub
      dsimp only [F] at hcard_lt
      obtain ⟨k, hk, hksum, hkquad, hkcard⟩ := ih g' (by omega) hg'
      exact ⟨k, hk, hksum.trans hsum, le_trans hkquad hquad, hkcard⟩

theorem half_to_mask_pair {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧
      Q G (fun z => if z ∈ I then w z else if z = j then
        1 / 2 - (∑ x ∈ I, w x) else 0) +
      Q G (fun z => w z -
        (if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0)) ≤
      Q G s + Q G (fun x => w x - s x) := by
  classical
  obtain ⟨g, hg, hgsum, hgquad, hgcard⟩ := bounded_pair_round G w s hs
  obtain ⟨I, j, hj, hI, hp, heq⟩ :=
    one_partial_to_mask w g hg (hgsum.trans hmass) hgcard
  have hc := congrArg (fun f : V → ℝ => fun z => w z - f z) heq
  refine ⟨I, j, hj, hI, hp, ?_⟩
  simpa only [heq, hc] using hgquad

theorem fractional_pair_obstruction
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (hobs : ∀ (I : Finset V) (j : V), j ∉ I →
      (∑ x ∈ I, w x) ≤ 1 / 2 →
      1 / 2 - (∑ x ∈ I, w x) ≤ w j →
      2 < 25 *
        (Q G (fun z => if z ∈ I then w z else if z = j then
          1 / 2 - (∑ x ∈ I, w x) else 0) +
        Q G (fun z => w z -
          (if z ∈ I then w z else if z = j then
            1 / 2 - (∑ x ∈ I, w x) else 0))))
    (s : V → ℝ) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ w x)
    (hmass : (∑ x, s x) = 1 / 2) :
    2 < 25 * (Q G s + Q G (fun x => w x - s x)) := by
  obtain ⟨I, j, hj, hI, hp, hpair⟩ := half_to_mask_pair G w s hs hmass
  have hbad := hobs I j hj hI hp
  linarith only [hbad, hpair]

end MathFleetFractionalRounding



namespace MathFleetFractionalRounding

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

noncomputable def P {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w f : V → ℝ) : ℝ :=
  Q G f + Q G (fun x => w x - f x)

theorem pair_line_identity {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (w u v : V → ℝ) (t : ℝ) :
    P G w (fun x => u x + t * v x) =
      (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
  have hterm : ∀ x y : V,
      (if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
      (if G.Adj x y then (w x - (u x + t * v x)) *
        (w y - (u y + t * v y)) else 0) =
      (1 - t) * ((if G.Adj x y then u x * u y else 0) +
        (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
      t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
        (if G.Adj x y then (w x - (u x + v x)) *
          (w y - (u y + v y)) else 0)) +
      2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0) := by
    intro x y
    split_ifs <;> ring
  calc
    P G w (fun x => u x + t * v x) =
        ∑ x : V, ∑ y : V,
          ((if G.Adj x y then (u x + t * v x) * (u y + t * v y) else 0) +
          (if G.Adj x y then (w x - (u x + t * v x)) *
            (w y - (u y + t * v y)) else 0)) := by
      simp only [P, Q, Finset.sum_add_distrib]
    _ = ∑ x : V, ∑ y : V,
        ((1 - t) * ((if G.Adj x y then u x * u y else 0) +
          (if G.Adj x y then (w x - u x) * (w y - u y) else 0)) +
        t * ((if G.Adj x y then (u x + v x) * (u y + v y) else 0) +
          (if G.Adj x y then (w x - (u x + v x)) *
            (w y - (u y + v y)) else 0)) +
        2 * (t ^ 2 - t) * (if G.Adj x y then v x * v y else 0)) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro y hy
      exact hterm x y
    _ = (1 - t) * P G w u + t * P G w (fun x => u x + v x) +
        2 * (t ^ 2 - t) * Q G v := by
      simp only [P, Q, mul_add, Finset.mul_sum, Finset.sum_add_distrib]

theorem zero_energy_direction_obstruction
    {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ)
    (hobs : ∀ f : V → ℝ,
      (∀ x, 0 ≤ f x ∧ f x ≤ w x) →
      (∑ x, f x) = 1 / 2 → 2 < 25 * P G w f)
    (u v : V → ℝ) (hu : ∀ x, 0 ≤ u x) (hv : ∀ x, 0 ≤ v x)
    (huv : ∀ x, u x + v x ≤ w x)
    (hzero : Q G v = 0)
    (r m : ℝ) (hr : 0 ≤ r) (hm : 0 < m) (hrm : r ≤ m)
    (hsumu : (∑ x, u x) + r = 1 / 2)
    (hsumv : (∑ x, v x) = m) :
    0 < (m - r) * (25 * P G w u - 2) +
      r * (25 * P G w (fun x => u x + v x) - 2) := by
  let t : ℝ := r / m
  have htm : t * m = r := by
    dsimp [t]
    field_simp [ne_of_gt hm]
  have ht0 : 0 ≤ t := div_nonneg hr (le_of_lt hm)
  have ht1 : t ≤ 1 := by
    by_contra hn
    have hp := mul_pos (sub_pos.mpr (lt_of_not_ge hn)) hm
    nlinarith only [htm, hrm, hp]
  have hbound : ∀ x, 0 ≤ u x + t * v x ∧ u x + t * v x ≤ w x := by
    intro x
    constructor
    · exact add_nonneg (hu x) (mul_nonneg ht0 (hv x))
    · have htv := mul_le_mul_of_nonneg_right ht1 (hv x)
      linarith only [huv x, htv]
  have hsum : (∑ x, (u x + t * v x)) = 1 / 2 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hsumv, htm]
    exact hsumu
  have hbad := hobs (fun x => u x + t * v x) hbound hsum
  rw [pair_line_identity, hzero] at hbad
  have hp := mul_pos (sub_pos.mpr hbad) hm
  have hmul0 : t * m * P G w u = r * P G w u :=
    congrArg (fun z : ℝ => z * P G w u) htm
  have hmul1 : t * m * P G w (fun x => u x + v x) =
      r * P G w (fun x => u x + v x) :=
    congrArg (fun z : ℝ => z * P G w (fun x => u x + v x)) htm
  nlinarith only [hp, htm, hmul0, hmul1]

end MathFleetFractionalRounding

namespace MathFleetWeightedMantel

open MathFleetFractionalRounding
open scoped BigOperators

/-- Ordered edge energy of a nonnegative weighting of a finite triangle-free graph. -/
theorem weighted_mantel {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (f : V → ℝ) (hf : ∀ x, 0 ≤ f x) :
    Q G f ≤ (∑ x, f x)^2 / 2 := by
  classical
  by_cases hU : (Finset.univ : Finset V).Nonempty
  · let d : V → ℝ := fun x => ∑ y, if G.Adj x y then f y else 0
    obtain ⟨v, _, hv⟩ := Finset.exists_max_image (Finset.univ : Finset V) d hU
    let g : V → ℝ := fun x => if G.Adj v x then 0 else f x
    let e : V → V → ℝ := fun x y => if G.Adj x y then g x * f y else 0
    have hg (x : V) : 0 ≤ g x := by
      by_cases h : G.Adj v x <;> simp [g, h, hf]
    have hterm (x y : V) : (if G.Adj x y then f x * f y else 0) ≤ e x y + e y x := by
      by_cases hxy : G.Adj x y
      · by_cases hx : G.Adj v x
        · have hy : ¬ G.Adj v y := hTF v x y hx hxy
          simp [e, g, hxy, hxy.symm, hx, hy, mul_comm]
        · by_cases hy : G.Adj v y
          · simp [e, g, hxy, hxy.symm, hx, hy, mul_comm]
          · simp only [e, g, if_pos hxy, if_pos hxy.symm, if_neg hx, if_neg hy]
            nlinarith only [mul_nonneg (hf x) (hf y)]
      · have hyx : ¬ G.Adj y x := fun h => hxy h.symm
        simp [hxy, hyx, e]
    have hcov : Q G f ≤ (∑ x, ∑ y, e x y) + (∑ x, ∑ y, e y x) := by
      calc
        Q G f ≤ ∑ x, ∑ y, (e x y + e y x) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hterm x y
        _ = _ := by simp only [Finset.sum_add_distrib]
    have hflip : (∑ x : V, ∑ y : V, e y x) = ∑ x : V, ∑ y : V, e x y :=
      Finset.sum_comm
    rw [hflip] at hcov
    have hrow (x : V) : (∑ y : V, e x y) = g x * d x := by
      dsimp only [e, d]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : G.Adj x y <;> simp [h]
    simp_rw [hrow] at hcov
    have hupper : (∑ x, g x * d x) ≤ (∑ x, g x) * d v := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun x hx =>
        mul_le_mul_of_nonneg_left (hv x hx) (hg x)
    have hpart : (∑ x, g x) + d v = ∑ x, f x := by
      dsimp only [d]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : G.Adj v x <;> simp [g, h]
    rw [show (∑ x, g x) = (∑ x, f x) - d v by linarith only [hpart]] at hupper
    nlinarith only [hcov, hupper, sq_nonneg ((∑ x, f x) - 2*d v)]
  · have he : (Finset.univ : Finset V) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hU
    simp [Q, he]

/-- Fill an independent set and take the remaining mass from an anticomplete set. -/
theorem anticomplete_fractional {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (A T : Finset V)
    (hdis : Disjoint A T)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hAT : ∀ x ∈ A, ∀ y ∈ T, ¬ G.Adj x y)
    (hlo : 5429/25000 ≤ ∑ x ∈ A, w x) (hhi : (∑ x ∈ A, w x) ≤ 1/2)
    (hcap : 1/2 ≤ (∑ x ∈ A, w x) + ∑ x ∈ T, w x) :
    ∃ s : V → ℝ, (∀ x, 0 ≤ s x ∧ s x ≤ w x) ∧
      (∑ x, s x) = 1/2 ∧ Q G s ≤ 49999041/1250000000 := by
  classical
  let r : ℝ := 1/2 - ∑ x ∈ A, w x
  let b : ℝ := ∑ x ∈ T, w x
  have hr : 0 ≤ r := sub_nonneg.mpr hhi
  have hrb : r ≤ b := by dsimp only [r,b]; linarith only [hcap]
  have hsmall : r ≤ 7071/25000 := by dsimp only [r]; linarith only [hlo]
  have hscale : ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ c*b = r := by
    by_cases hb : b = 0
    · refine ⟨0, le_refl _, by norm_num, ?_⟩
      rw [zero_mul]
      linarith only [hb, hr, hrb]
    · have hbpos : 0 < b := lt_of_le_of_ne (le_trans hr hrb) (Ne.symm hb)
      exact ⟨r/b, div_nonneg hr hbpos.le, (div_le_one hbpos).mpr hrb,
        div_mul_cancel₀ _ hb⟩
  obtain ⟨c, hc0, hc1, hcb⟩ := hscale
  let f : V → ℝ := fun x => if x ∈ T then c*w x else 0
  let s : V → ℝ := fun x => if x ∈ A then w x else f x
  have hf (x : V) : 0 ≤ f x := by
    by_cases hx : x ∈ T
    · simpa only [f, if_pos hx] using mul_nonneg hc0 (hw x)
    · simp [f, hx]
  have hf_le (x : V) : f x ≤ w x := by
    by_cases hx : x ∈ T
    · simpa only [f, if_pos hx, one_mul] using mul_le_mul_of_nonneg_right hc1 (hw x)
    · simpa only [f, if_neg hx] using hw x
  have hs (x : V) : 0 ≤ s x ∧ s x ≤ w x := by
    by_cases hx : x ∈ A
    · simpa only [s, if_pos hx] using And.intro (hw x) (le_refl (w x))
    · simpa only [s, if_neg hx] using And.intro (hf x) (hf_le x)
  have hfilter (U : Finset V) : Finset.univ.filter (fun x : V => x ∈ U) = U := by
    ext x
    simp
  have hfm : (∑ x, f x) = r := by
    dsimp only [f]
    rw [← Finset.sum_filter, hfilter, ← Finset.mul_sum]
    exact hcb
  have hpoint (x : V) : s x = (if x ∈ A then w x else 0) + f x := by
    by_cases hx : x ∈ A
    · have ht : x ∉ T := Finset.disjoint_left.mp hdis hx
      simp [s, hx, f, ht]
    · simp [s, hx]
  have hsm : (∑ x, s x) = 1/2 := by
    simp_rw [hpoint]
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, hfilter, hfm]
    dsimp only [r]
    ring
  have hQ : Q G s = Q G f := by
    unfold Q
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : G.Adj x y
    · by_cases hx : x ∈ A
      · have hy : y ∉ A := fun hy => hA x hx y hy he
        have ht : y ∉ T := fun ht => hAT x hx y ht he
        simp [s, f, he, hy, ht]
      · by_cases hy : y ∈ A
        · have ht : x ∉ T := fun ht => hAT y hy x ht he.symm
          simp [s, f, he, hx, ht]
        · simp [s, he, hx, hy]
    · simp [he]
  have hM := weighted_mantel G hTF f hf
  rw [hfm] at hM
  refine ⟨s, hs, hsm, ?_⟩
  rw [hQ]
  have hplus : 0 ≤ 7071/25000+r := by linarith only [hr]
  nlinarith only [hM, mul_nonneg (sub_nonneg.mpr hsmall) hplus]

theorem anticomplete_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (A T : Finset V)
    (hdis : Disjoint A T)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hAT : ∀ x ∈ A, ∀ y ∈ T, ¬ G.Adj x y)
    (hlo : 5429/25000 ≤ ∑ x ∈ A, w x) (hhi : (∑ x ∈ A, w x) ≤ 1/2)
    (hcap : 1/2 ≤ (∑ x ∈ A, w x) + ∑ x ∈ T, w x) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1/2 ∧
      1/2 - (∑ x ∈ I, w x) ≤ w j ∧ Q G
        (fun x => if x ∈ I then w x else if x = j then 1/2 - (∑ v ∈ I, w v) else 0) ≤ 49999041/1250000000 := by
  classical
  obtain ⟨s, hs, hm, hQ⟩ := anticomplete_fractional G hTF w hw A T hdis hA hAT hlo hhi hcap
  obtain ⟨I, j, hj, hI, hcap', hE⟩ := half_to_mask G w s hs hm
  exact ⟨I, j, hj, hI, hcap', le_trans hE hQ⟩

end MathFleetWeightedMantel

namespace MathFleetFractionalRounding
open scoped BigOperators

/-- On any coordinatewise increasing segment of bounded allocations, the paired energy
at the intermediate half is at most the larger endpoint energy. -/
theorem nested_half {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w u v : V → ℝ) (K : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hcap : ∀ i, u i + v i ≤ w i)
    (hl : (∑ i, u i) ≤ 1 / 2) (hh : 1 / 2 ≤ (∑ i, u i) + ∑ i, v i)
    (h0 : P G w u ≤ K) (h1 : P G w (fun i => u i + v i) ≤ K) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧ P G w s ≤ K := by
  classical
  let m := ∑ i, v i
  have hm0 : 0 ≤ m := Finset.sum_nonneg (fun i _ => hv i)
  by_cases hm : m = 0
  · have hu_eq : (∑ i, u i) = 1 / 2 := by
      change 1 / 2 ≤ (∑ i, u i) + m at hh
      linarith
    exact ⟨u, fun i => ⟨hu i, by linarith only [hcap i, hv i]⟩, hu_eq, h0⟩
  have hmp : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
  let t : ℝ := (1 / 2 - ∑ i, u i) / m
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hl) hm0
  have ht1 : t ≤ 1 := by
    apply (div_le_iff₀ hmp).mpr
    change 1 / 2 ≤ (∑ i, u i) + m at hh
    linarith
  have htm : t * m = 1 / 2 - ∑ i, u i := by
    dsimp only [t]
    field_simp [ne_of_gt hmp]
  have hvq : 0 ≤ Q G v := by
    unfold Q
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    by_cases he : G.Adj i j
    · simpa [he] using mul_nonneg (hv i) (hv j)
    · simp [he]
  refine ⟨fun i => u i + t*v i, ?_, ?_, ?_⟩
  · intro i
    have h := mul_le_mul_of_nonneg_right ht1 (hv i)
    exact ⟨add_nonneg (hu i) (mul_nonneg ht0 (hv i)), by linarith only [hcap i, h]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (∑ i, u i) + t*m = 1/2
    linarith only [htm]
  · rw [pair_line_identity]
    have hc : t^2-t ≤ 0 := by nlinarith only [mul_nonneg ht0 (sub_nonneg.mpr ht1)]
    have he := mul_nonpos_of_nonpos_of_nonneg hc hvq
    have hL := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
    have hR := mul_le_mul_of_nonneg_left h1 ht0
    linarith only [he, hL, hR]

/-- Two disjoint light shores of cheap cuts contradict the balanced-cut obstruction.
Their complement overlap supplies exactly the missing half mass. -/
theorem disjoint_light_shores {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : (∑ i, w i) = 1) (A B : Finset V) (hAB : Disjoint A B)
    (hA : (∑ i ∈ A, w i) ≤ 1/2) (hB : (∑ i ∈ B, w i) ≤ 1/2)
    (K : ℝ) (hpA : P G w (fun i => if i ∈ A then w i else 0) ≤ K)
    (hpB : P G w (fun i => if i ∈ B then w i else 0) ≤ K) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ i ∈ I, w i) ≤ 1/2 ∧
      1/2 - (∑ i ∈ I, w i) ≤ w j ∧
      P G w (fun z => if z ∈ I then w z else if z = j then 1/2 - ∑ i ∈ I, w i else 0) ≤ K := by
  classical
  let u : V → ℝ := fun i => if i ∈ A then w i else 0
  let v : V → ℝ := fun i => if i ∈ A ∨ i ∈ B then 0 else w i
  let b : V → ℝ := fun i => if i ∈ B then w i else 0
  have hfin (S : Finset V) : Finset.univ.filter (fun x : V => x ∈ S) = S := by ext x; simp
  have hum : (∑ i, u i) = ∑ i ∈ A, w i := by
    dsimp only [u]; rw [← Finset.sum_filter, hfin]
  have hbm : (∑ i, b i) = ∑ i ∈ B, w i := by
    dsimp only [b]; rw [← Finset.sum_filter, hfin]
  have huv (i) : u i + v i = w i - b i := by
    by_cases ha : i ∈ A
    · have hb := Finset.disjoint_left.mp hAB ha
      simp [u,v,b,ha,hb]
    · by_cases hb : i ∈ B <;> simp [u,v,b,ha,hb]
  have hcap (i) : u i + v i ≤ w i := by
    rw [huv]; have hb : 0 ≤ b i := by dsimp [b]; split <;> simp [hw]
    linarith
  have hu (i) : 0 ≤ u i := by dsimp [u]; split <;> simp [hw]
  have hv (i) : 0 ≤ v i := by dsimp [v]; split <;> simp [hw]
  have hsum : 1/2 ≤ (∑ i, u i) + ∑ i, v i := by
    rw [← Finset.sum_add_distrib]
    simp_rw [huv]
    rw [Finset.sum_sub_distrib, hs, hbm]
    linarith only [hB]
  have hP : P G w (fun i => u i+v i) ≤ K := by
    simp_rw [huv]
    change Q G (fun i => w i-b i) + Q G (fun i => w i-(w i-b i)) ≤ K
    simpa only [sub_sub_cancel, add_comm] using (show Q G b + Q G (fun i => w i-b i) ≤ K from hpB)
  obtain ⟨s, hsw, hsm, hcost⟩ := nested_half G w u v K hu hv hcap (hum.trans_le hA) hsum hpA hP
  obtain ⟨I, j, hj, hi, hh, he⟩ := half_to_mask_pair G w s hsw hsm
  exact ⟨I, j, hj, hi, hh, le_trans he hcost⟩

end MathFleetFractionalRounding
namespace MathFleetCanonicalVega
open scoped Classical

def HasMantelFill (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  ∃ A T : Finset MathFleetVegaStructure.V, Disjoint A T ∧
    (∀ x ∈ A, ∀ y ∈ A, ¬ graph.Adj x y) ∧
    (∀ x ∈ A, ∀ y ∈ T, ¬ graph.Adj x y) ∧
    5429/25000 ≤ (∑ x ∈ A, w x) ∧ (∑ x ∈ A, w x) ≤ 1/2 ∧
    1/2 ≤ (∑ x ∈ A, w x) + ∑ x ∈ T, w x

def HasCheapShorePair (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  ∃ A B : Finset MathFleetVegaStructure.V, Disjoint A B ∧
    (∑ i ∈ A, w i) ≤ 1/2 ∧ (∑ i ∈ B, w i) ≤ 1/2 ∧
    MathFleetFractionalRounding.P graph w (fun i => if i ∈ A then w i else 0) ≤ 2/25 ∧
    MathFleetFractionalRounding.P graph w (fun i => if i ∈ B then w i else 0) ≤ 2/25

def RemainingCutInterior : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 1 / 5) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    (¬ ∃ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20) →
    (¬ FiveCapRegion w) →
    (¬ HasAnticompleteFill w) →
    (¬ HasMantelFill w) → (¬ HasCheapShorePair w) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1

theorem H1_of_cut_interior (hr : RemainingCutInterior) : H1 := by
  apply H1_of_mixed
  unfold RemainingMixed
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight hfar hlit hbox hanti
  have from_mask :
      (∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        MathFleetVegaStructure.mass w I ≤ 1 / 2 ∧ 1 / 2 - MathFleetVegaStructure.mass w I ≤ w j ∧
        25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1) →
      ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
        (∑ i ∈ I, w i) ≤ 1 / 2 ∧ 1 / 2 - (∑ i ∈ I, w i) ≤ w j ∧
        25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1 := by
    rintro ⟨I,j,hj,hm,hc,hq⟩
    exact ⟨I,j,hj,hm,hc, by rwa [shift_mask_energy]⟩
  by_cases hm : HasMantelFill w
  · obtain ⟨A,T,hd,ha,hat,hl,hh,hc⟩ := hm
    obtain ⟨I,j,hj,hi,hp,he⟩ := MathFleetWeightedMantel.anticomplete_mask graph
      MathFleetVegaStructure.adj_triangle_free w hw A T hd ha hat hl hh hc
    apply from_mask
    refine ⟨I,j,hj,hi,hp,?_⟩
    change MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 49999041/1250000000 at he
    linarith only [he]
  by_cases hp : HasCheapShorePair w
  · obtain ⟨A,B,hd,ha,hb,hpa,hpb⟩ := hp
    obtain ⟨I,j,hj,hi,hc,he⟩ := MathFleetFractionalRounding.disjoint_light_shores
      graph w hw hs A B hd ha hb (2/25) hpa hpb
    have he' : 25 * MathFleetFractionalRounding.P graph w (MathFleetVegaMasks.choose w I j) ≤ 2 := by
      change MathFleetFractionalRounding.P graph w (MathFleetVegaMasks.choose w I j) ≤ 2/25 at he
      linarith only [he]
    exact from_mask (MathFleetVegaMasks.sparse_mask_of_pair w hs (MathFleetFractionalRounding.Q graph)
      I j hj hi hc he')
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight hfar hlit hbox hanti hm hp

end MathFleetCanonicalVega


set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

namespace MathFleetC5Deletion
noncomputable section
open scoped BigOperators

abbrev C := Fin 5

private theorem cadd_0_1 : (0 : C) + 1 = 1 := rfl
private theorem cadd_0_2 : (0 : C) + 2 = 2 := rfl
private theorem cadd_0_3 : (0 : C) + 3 = 3 := rfl
private theorem cadd_0_4 : (0 : C) + 4 = 4 := rfl
private theorem cadd_1_1 : (1 : C) + 1 = 2 := rfl
private theorem cadd_1_2 : (1 : C) + 2 = 3 := rfl
private theorem cadd_1_3 : (1 : C) + 3 = 4 := rfl
private theorem cadd_1_4 : (1 : C) + 4 = 0 := rfl
private theorem cadd_2_1 : (2 : C) + 1 = 3 := rfl
private theorem cadd_2_2 : (2 : C) + 2 = 4 := rfl
private theorem cadd_2_3 : (2 : C) + 3 = 0 := rfl
private theorem cadd_2_4 : (2 : C) + 4 = 1 := rfl
private theorem cadd_3_1 : (3 : C) + 1 = 4 := rfl
private theorem cadd_3_2 : (3 : C) + 2 = 0 := rfl
private theorem cadd_3_3 : (3 : C) + 3 = 1 := rfl
private theorem cadd_3_4 : (3 : C) + 4 = 2 := rfl
private theorem cadd_4_1 : (4 : C) + 1 = 0 := rfl
private theorem cadd_4_2 : (4 : C) + 2 = 1 := rfl
private theorem cadd_4_3 : (4 : C) + 3 = 2 := rfl
private theorem cadd_4_4 : (4 : C) + 4 = 3 := rfl

def cycAdj (i j : C) : Prop := j = i + 1 ∨ i = j + 1
instance : DecidableRel cycAdj := fun i j => by unfold cycAdj; infer_instance

theorem sum_fin5 (f : C → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 + f 3 + f 4 := by
  have hu : (Finset.univ : Finset C) = {0, 1, 2, 3, 4} := by decide
  norm_num [hu, Fin.ext_iff] <;> ring

def pivot (i : C) (b : Bool) : C := if b then i + 4 else i + 3

def coeff (lam : C → Bool → ℝ) (i : C) (b : Bool) (j : C) : ℝ :=
  if j = i ∨ j = i + 2 then 1 else if j = pivot i b then lam i b else 0

def mean10 (f : C → Bool → ℝ) : ℝ :=
  (∑ i, (f i false + f i true)) / 10

def pairMean (lam : C → Bool → ℝ) (x y : C) : ℝ :=
  mean10 (fun i b => coeff lam i b x * coeff lam i b y)

def residual (X : C → ℝ) (i : C) : ℝ := 1/2 - X i - X (i+2)

def fraction (X : C → ℝ) (i : C) (b : Bool) : ℝ :=
  residual X i / X (pivot i b)

def classCost (lam : C → Bool → ℝ) (E : C → C → ℝ) (i : C) (b : Bool) : ℝ :=
  ∑ x, ∑ y, coeff lam i b x * coeff lam i b y * E x y

def template (X : C → ℝ) (x y : C) : ℝ :=
  if cycAdj x y then X x * X y else 0

def missing (X : C → ℝ) (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then X x * X y - E x y else 0

def illegal (E : C → C → ℝ) : ℝ :=
  ∑ x, ∑ y, if cycAdj x y then 0 else E x y

theorem coeff_bounds (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5) (i j : C) (b : Bool) :
    0 ≤ coeff lam i b j ∧ coeff lam i b j ≤ 1 := by
  have h := hlam i b
  unfold coeff
  split_ifs <;> constructor <;> linarith

theorem pairMean_legal (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (x y : C) (h : cycAdj x y) : 1/15 ≤ pairMean lam x y := by
  have h0f := hlam 0 false
  have h0t := hlam 0 true
  have h1f := hlam 1 false
  have h1t := hlam 1 true
  have h2f := hlam 2 false
  have h2t := hlam 2 true
  have h3f := hlam 3 false
  have h3t := hlam 3 true
  have h4f := hlam 4 false
  have h4t := hlam 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] at h <;>
    norm_num [pairMean, mean10, sum_fin5, coeff, pivot, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] <;>
    linarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem pairMean_illegal (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (x y : C) (h : ¬ cycAdj x y) : pairMean lam x y ≤ 3/5 := by
  have h0f := hlam 0 false
  have h0t := hlam 0 true
  have h1f := hlam 1 false
  have h1t := hlam 1 true
  have h2f := hlam 2 false
  have h2t := hlam 2 true
  have h3f := hlam 3 false
  have h3t := hlam 3 true
  have h4f := hlam 4 false
  have h4t := hlam 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] at h <;>
    norm_num [pairMean, mean10, sum_fin5, coeff, pivot, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] <;>
    nlinarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t]

theorem mean10_sum {T : Type*} [Fintype T] (f : T → C → Bool → ℝ) :
    mean10 (fun i b => ∑ t, f t i b) = ∑ t, mean10 (f t) := by
  simp only [mean10, Finset.sum_add_distrib, add_div, Finset.sum_div]
  apply congrArg₂ (fun x y : ℝ => x+y) <;> exact Finset.sum_comm

theorem mean10_mul (f : C → Bool → ℝ) (a : ℝ) :
    mean10 (fun i b => f i b * a) = mean10 f * a := by
  simp only [mean10, ← add_mul, ← Finset.sum_mul]
  ring

theorem mean_classCost (lam : C → Bool → ℝ) (E : C → C → ℝ) :
    mean10 (classCost lam E) = ∑ x, ∑ y, pairMean lam x y * E x y := by
  unfold classCost
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [mean10_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact mean10_mul (fun i b => coeff lam i b x * coeff lam i b y) (E x y)

theorem fraction_bounds (X : C → ℝ)
    (hX : ∀ j, 9/50 ≤ X j ∧ X j ≤ 6/25)
    (hpair : ∀ i, 9/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50)
    (i : C) (b : Bool) :
    1/3 ≤ fraction X i b ∧ fraction X i b ≤ 4/5 := by
  have hx := hX (pivot i b)
  have hp := hpair i
  have hpos : 0 < X (pivot i b) := by linarith only [hx.1]
  unfold fraction residual
  constructor
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hx.2, hp.2]
  · apply (div_le_iff₀ hpos).mpr
    linarith only [hx.1, hp.1]

theorem half_mass (X : C → ℝ) (hpos : ∀ j, 0 < X j)
    (i : C) (b : Bool) :
    (∑ j, coeff (fraction X) i b j * X j) = 1/2 := by
  have h0 := ne_of_gt (hpos 0)
  have h1 := ne_of_gt (hpos 1)
  have h2 := ne_of_gt (hpos 2)
  have h3 := ne_of_gt (hpos 3)
  have h4 := ne_of_gt (hpos 4)
  rw [sum_fin5]
  fin_cases i <;> cases b
  · change (1 * X 0 + 0 * X 1 + 1 * X 2 + ((1/2 - X 0 - X 2) / X 3) * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + 0 * X 1 + 1 * X 2 + 0 * X 3 + ((1/2 - X 0 - X 2) / X 4) * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + 0 * X 2 + 1 * X 3 + ((1/2 - X 1 - X 3) / X 4) * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (((1/2 - X 1 - X 3) / X 0) * X 0 + 1 * X 1 + 0 * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (((1/2 - X 2 - X 4) / X 0) * X 0 + 0 * X 1 + 1 * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + ((1/2 - X 2 - X 4) / X 1) * X 1 + 1 * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + ((1/2 - X 3 - X 0) / X 1) * X 1 + 0 * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (1 * X 0 + 0 * X 1 + ((1/2 - X 3 - X 0) / X 2) * X 2 + 1 * X 3 + 0 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + ((1/2 - X 4 - X 1) / X 2) * X 2 + 0 * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change (0 * X 0 + 1 * X 1 + 0 * X 2 + ((1/2 - X 4 - X 1) / X 3) * X 3 + 1 * X 4) = 1/2
    field_simp [h0,h1,h2,h3,h4] <;> ring

theorem template_cost (X : C → ℝ) (hpos : ∀ j, 0 < X j)
    (i : C) (b : Bool) :
    classCost (fraction X) (template X) i b =
      2 * residual X i * (if b then X i else X (i+2)) := by
  have h0 := ne_of_gt (hpos 0)
  have h1 := ne_of_gt (hpos 1)
  have h2 := ne_of_gt (hpos 2)
  have h3 := ne_of_gt (hpos 3)
  have h4 := ne_of_gt (hpos 4)
  simp only [classCost, sum_fin5]
  fin_cases i <;> cases b
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * 1 * 0 + 1 * ((1/2 - X 0 - X 2) / X 3) * 0 + 1 * 0 * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * ((1/2 - X 0 - X 2) / X 3) * 0 + 0 * 0 * 0) +
      (1 * 1 * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * ((1/2 - X 0 - X 2) / X 3) * (X 2 * X 3) + 1 * 0 * 0) +
      (((1/2 - X 0 - X 2) / X 3) * 1 * 0 + ((1/2 - X 0 - X 2) / X 3) * 0 * 0 + ((1/2 - X 0 - X 2) / X 3) * 1 * (X 3 * X 2) + ((1/2 - X 0 - X 2) / X 3) * ((1/2 - X 0 - X 2) / X 3) * 0 + ((1/2 - X 0 - X 2) / X 3) * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 0 - X 2) / X 3) * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 0 - X 2) * X 2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 0 - X 2) / X 4) * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * 0 * 0 + 0 * ((1/2 - X 0 - X 2) / X 4) * 0) +
      (1 * 1 * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * ((1/2 - X 0 - X 2) / X 4) * 0) +
      (0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * ((1/2 - X 0 - X 2) / X 4) * (X 3 * X 4)) +
      (((1/2 - X 0 - X 2) / X 4) * 1 * (X 4 * X 0) + ((1/2 - X 0 - X 2) / X 4) * 0 * 0 + ((1/2 - X 0 - X 2) / X 4) * 1 * 0 + ((1/2 - X 0 - X 2) / X 4) * 0 * (X 4 * X 3) + ((1/2 - X 0 - X 2) / X 4) * ((1/2 - X 0 - X 2) / X 4) * 0)) = 2 * (1/2 - X 0 - X 2) * X 0
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 1 - X 3) / X 4) * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * 1 * 0 + 1 * ((1/2 - X 1 - X 3) / X 4) * 0) +
      (0 * 0 * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * ((1/2 - X 1 - X 3) / X 4) * 0) +
      (1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * ((1/2 - X 1 - X 3) / X 4) * (X 3 * X 4)) +
      (((1/2 - X 1 - X 3) / X 4) * 0 * (X 4 * X 0) + ((1/2 - X 1 - X 3) / X 4) * 1 * 0 + ((1/2 - X 1 - X 3) / X 4) * 0 * 0 + ((1/2 - X 1 - X 3) / X 4) * 1 * (X 4 * X 3) + ((1/2 - X 1 - X 3) / X 4) * ((1/2 - X 1 - X 3) / X 4) * 0)) = 2 * (1/2 - X 1 - X 3) * X 3
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((((1/2 - X 1 - X 3) / X 0) * ((1/2 - X 1 - X 3) / X 0) * 0 + ((1/2 - X 1 - X 3) / X 0) * 1 * (X 0 * X 1) + ((1/2 - X 1 - X 3) / X 0) * 0 * 0 + ((1/2 - X 1 - X 3) / X 0) * 1 * 0 + ((1/2 - X 1 - X 3) / X 0) * 0 * (X 0 * X 4)) +
      (1 * ((1/2 - X 1 - X 3) / X 0) * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * 1 * 0 + 1 * 0 * 0) +
      (0 * ((1/2 - X 1 - X 3) / X 0) * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * 0 * 0) +
      (1 * ((1/2 - X 1 - X 3) / X 0) * 0 + 1 * 1 * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * ((1/2 - X 1 - X 3) / X 0) * (X 4 * X 0) + 0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 1 - X 3) * X 1
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((((1/2 - X 2 - X 4) / X 0) * ((1/2 - X 2 - X 4) / X 0) * 0 + ((1/2 - X 2 - X 4) / X 0) * 0 * (X 0 * X 1) + ((1/2 - X 2 - X 4) / X 0) * 1 * 0 + ((1/2 - X 2 - X 4) / X 0) * 0 * 0 + ((1/2 - X 2 - X 4) / X 0) * 1 * (X 0 * X 4)) +
      (0 * ((1/2 - X 2 - X 4) / X 0) * (X 1 * X 0) + 0 * 0 * 0 + 0 * 1 * (X 1 * X 2) + 0 * 0 * 0 + 0 * 1 * 0) +
      (1 * ((1/2 - X 2 - X 4) / X 0) * 0 + 1 * 0 * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * 1 * 0) +
      (0 * ((1/2 - X 2 - X 4) / X 0) * 0 + 0 * 0 * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * ((1/2 - X 2 - X 4) / X 0) * (X 4 * X 0) + 1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 2 - X 4) * X 4
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * ((1/2 - X 2 - X 4) / X 1) * (X 0 * X 1) + 0 * 1 * 0 + 0 * 0 * 0 + 0 * 1 * (X 0 * X 4)) +
      (((1/2 - X 2 - X 4) / X 1) * 0 * (X 1 * X 0) + ((1/2 - X 2 - X 4) / X 1) * ((1/2 - X 2 - X 4) / X 1) * 0 + ((1/2 - X 2 - X 4) / X 1) * 1 * (X 1 * X 2) + ((1/2 - X 2 - X 4) / X 1) * 0 * 0 + ((1/2 - X 2 - X 4) / X 1) * 1 * 0) +
      (1 * 0 * 0 + 1 * ((1/2 - X 2 - X 4) / X 1) * (X 2 * X 1) + 1 * 1 * 0 + 1 * 0 * (X 2 * X 3) + 1 * 1 * 0) +
      (0 * 0 * 0 + 0 * ((1/2 - X 2 - X 4) / X 1) * 0 + 0 * 1 * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * ((1/2 - X 2 - X 4) / X 1) * 0 + 1 * 1 * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 2 - X 4) * X 2
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * ((1/2 - X 3 - X 0) / X 1) * (X 0 * X 1) + 1 * 0 * 0 + 1 * 1 * 0 + 1 * 0 * (X 0 * X 4)) +
      (((1/2 - X 3 - X 0) / X 1) * 1 * (X 1 * X 0) + ((1/2 - X 3 - X 0) / X 1) * ((1/2 - X 3 - X 0) / X 1) * 0 + ((1/2 - X 3 - X 0) / X 1) * 0 * (X 1 * X 2) + ((1/2 - X 3 - X 0) / X 1) * 1 * 0 + ((1/2 - X 3 - X 0) / X 1) * 0 * 0) +
      (0 * 1 * 0 + 0 * ((1/2 - X 3 - X 0) / X 1) * (X 2 * X 1) + 0 * 0 * 0 + 0 * 1 * (X 2 * X 3) + 0 * 0 * 0) +
      (1 * 1 * 0 + 1 * ((1/2 - X 3 - X 0) / X 1) * 0 + 1 * 0 * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * ((1/2 - X 3 - X 0) / X 1) * 0 + 0 * 0 * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 3 - X 0) * X 0
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((1 * 1 * 0 + 1 * 0 * (X 0 * X 1) + 1 * ((1/2 - X 3 - X 0) / X 2) * 0 + 1 * 1 * 0 + 1 * 0 * (X 0 * X 4)) +
      (0 * 1 * (X 1 * X 0) + 0 * 0 * 0 + 0 * ((1/2 - X 3 - X 0) / X 2) * (X 1 * X 2) + 0 * 1 * 0 + 0 * 0 * 0) +
      (((1/2 - X 3 - X 0) / X 2) * 1 * 0 + ((1/2 - X 3 - X 0) / X 2) * 0 * (X 2 * X 1) + ((1/2 - X 3 - X 0) / X 2) * ((1/2 - X 3 - X 0) / X 2) * 0 + ((1/2 - X 3 - X 0) / X 2) * 1 * (X 2 * X 3) + ((1/2 - X 3 - X 0) / X 2) * 0 * 0) +
      (1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 3 - X 0) / X 2) * (X 3 * X 2) + 1 * 1 * 0 + 1 * 0 * (X 3 * X 4)) +
      (0 * 1 * (X 4 * X 0) + 0 * 0 * 0 + 0 * ((1/2 - X 3 - X 0) / X 2) * 0 + 0 * 1 * (X 4 * X 3) + 0 * 0 * 0)) = 2 * (1/2 - X 3 - X 0) * X 3
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * ((1/2 - X 4 - X 1) / X 2) * 0 + 0 * 0 * 0 + 0 * 1 * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * ((1/2 - X 4 - X 1) / X 2) * (X 1 * X 2) + 1 * 0 * 0 + 1 * 1 * 0) +
      (((1/2 - X 4 - X 1) / X 2) * 0 * 0 + ((1/2 - X 4 - X 1) / X 2) * 1 * (X 2 * X 1) + ((1/2 - X 4 - X 1) / X 2) * ((1/2 - X 4 - X 1) / X 2) * 0 + ((1/2 - X 4 - X 1) / X 2) * 0 * (X 2 * X 3) + ((1/2 - X 4 - X 1) / X 2) * 1 * 0) +
      (0 * 0 * 0 + 0 * 1 * 0 + 0 * ((1/2 - X 4 - X 1) / X 2) * (X 3 * X 2) + 0 * 0 * 0 + 0 * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * 1 * 0 + 1 * ((1/2 - X 4 - X 1) / X 2) * 0 + 1 * 0 * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 4 - X 1) * X 1
    field_simp [h0,h1,h2,h3,h4] <;> ring
  · change ((0 * 0 * 0 + 0 * 1 * (X 0 * X 1) + 0 * 0 * 0 + 0 * ((1/2 - X 4 - X 1) / X 3) * 0 + 0 * 1 * (X 0 * X 4)) +
      (1 * 0 * (X 1 * X 0) + 1 * 1 * 0 + 1 * 0 * (X 1 * X 2) + 1 * ((1/2 - X 4 - X 1) / X 3) * 0 + 1 * 1 * 0) +
      (0 * 0 * 0 + 0 * 1 * (X 2 * X 1) + 0 * 0 * 0 + 0 * ((1/2 - X 4 - X 1) / X 3) * (X 2 * X 3) + 0 * 1 * 0) +
      (((1/2 - X 4 - X 1) / X 3) * 0 * 0 + ((1/2 - X 4 - X 1) / X 3) * 1 * 0 + ((1/2 - X 4 - X 1) / X 3) * 0 * (X 3 * X 2) + ((1/2 - X 4 - X 1) / X 3) * ((1/2 - X 4 - X 1) / X 3) * 0 + ((1/2 - X 4 - X 1) / X 3) * 1 * (X 3 * X 4)) +
      (1 * 0 * (X 4 * X 0) + 1 * 1 * 0 + 1 * 0 * 0 + 1 * ((1/2 - X 4 - X 1) / X 3) * (X 4 * X 3) + 1 * 1 * 0)) = 2 * (1/2 - X 4 - X 1) * X 4
    field_simp [h0,h1,h2,h3,h4] <;> ring

theorem template_mean (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) =
      1/25 - (∑ i, (X i + X (i+2) - 2/5)^2)/5 := by
  have h4 : X 4 = 1 - X 0 - X 1 - X 2 - X 3 := by
    rw [sum_fin5] at hsum
    linarith only [hsum]
  unfold mean10
  simp_rw [template_cost X hpos]
  norm_num [sum_fin5, residual, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4]
  rw [h4]
  ring

theorem template_mean_le (X : C → ℝ) (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j) :
    mean10 (classCost (fraction X) (template X)) ≤ 1/25 := by
  rw [template_mean X hsum hpos]
  have h : 0 ≤ ∑ i, (X i + X (i+2) - 2/5)^2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  linarith only [h]

theorem class_mean_comparison (lam : C → Bool → ℝ) (X : C → ℝ)
    (E : C → C → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 4/5)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y) :
    mean10 (classCost lam E) ≤ mean10 (classCost lam (template X)) -
      (1/15) * missing X E + (3/5) * illegal E := by
  have hp (x y : C) :
      pairMean lam x y * E x y ≤ pairMean lam x y * template X x y -
        (1/15) * (if cycAdj x y then X x * X y - E x y else 0) +
        (3/5) * (if cycAdj x y then 0 else E x y) := by
    by_cases h : cycAdj x y
    · have hμ := pairMean_legal lam hlam x y h
      have hd := sub_nonneg.mpr (hcap x y h)
      have hm := mul_nonneg (sub_nonneg.mpr hμ) hd
      simp only [template, if_pos h, mul_zero, add_zero]
      nlinarith only [hm]
    · have hμ := pairMean_illegal lam hlam x y h
      have hm := mul_le_mul_of_nonneg_right hμ (hE x y)
      simpa only [template, if_neg h, mul_zero, sub_zero, zero_add] using hm
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset C)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset C)) => hp x y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [mean_classCost, mean_classCost]
  exact h

theorem exists_class_half (X : C → ℝ) (E : C → C → ℝ)
    (hsum : (∑ j, X j) = 1)
    (hX : ∀ j, 9/50 ≤ X j ∧ X j ≤ 6/25)
    (hpair : ∀ i, 9/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y)
    (hdefect : illegal E ≤ missing X E / 9) :
    ∃ a : C → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧
      (∑ j, a j * X j) = 1/2 ∧
      (∑ x, ∑ y, a x * a y * E x y) ≤ 1/25 := by
  have hpos : ∀ j, 0 < X j := fun j => lt_of_lt_of_le (by norm_num) (hX j).1
  have hlam := fraction_bounds X hX hpair
  have hcmp := class_mean_comparison (fraction X) X E hlam hE hcap
  have hideal := template_mean_le X hsum hpos
  have hmean : mean10 (classCost (fraction X) E) ≤ 1/25 := by
    linarith only [hcmp, hideal, hdefect]
  have hex : ∃ i b, classCost (fraction X) E i b ≤ 1/25 := by
    by_contra h
    push_neg at h
    unfold mean10 at hmean
    rw [sum_fin5] at hmean
    linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
      h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]
  obtain ⟨i,b,h⟩ := hex
  exact ⟨coeff (fraction X) i b, fun j => coeff_bounds _ hlam i j b,
    half_mass X hpos i b, h⟩

theorem good_mass_bounds (y : C → ℝ) (e : ℝ)
    (hsum : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i + y (i+2) ≤ 2/5) (i : C) :
    1/5-e ≤ y i ∧ y i ≤ 1/5+e := by
  have h0 : y 0 + y 2 ≤ 2/5 := hind 0
  have h1 : y 1 + y 3 ≤ 2/5 := hind 1
  have h2 : y 2 + y 4 ≤ 2/5 := hind 2
  have h3 : y 3 + y 0 ≤ 2/5 := hind 3
  have h4 : y 4 + y 1 ≤ 2/5 := hind 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change 1/5-e ≤ y 0 ∧ y 0 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 1 ∧ y 1 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 2 ∧ y 2 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 3 ∧ y 3 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]
  · change 1/5-e ≤ y 4 ∧ y 4 ≤ 1/5+e
    constructor <;> linarith only [h0,h1,h2,h3,h4,hsum]

theorem nonnegative_class_pair_le_sum (z : C → ℝ) (e : ℝ)
    (hz : ∀ i, 0 ≤ z i) (hsum : (∑ i, z i) = e) (i : C) :
    z i + z (i+2) ≤ e := by
  have h0 := hz 0
  have h1 := hz 1
  have h2 := hz 2
  have h3 := hz 3
  have h4 := hz 4
  rw [sum_fin5] at hsum
  fin_cases i
  · change z 0 + z 2 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 1 + z 3 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 2 + z 4 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 3 + z 0 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]
  · change z 4 + z 1 ≤ e
    linarith only [h0,h1,h2,h3,h4,hsum]

theorem reassigned_bounds (y z : C → ℝ) (e : ℝ)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i + y (i+2) ≤ 2/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ 1/50) :
    (∑ i, (y i+z i)) = 1 ∧
    (∀ i, 9/50 ≤ y i ∧ 9/50 ≤ y i+z i ∧ y i+z i ≤ 6/25) ∧
    (∀ i, 9/25 ≤ (y i+z i)+(y (i+2)+z (i+2)) ∧
      (y i+z i)+(y (i+2)+z (i+2)) ≤ 21/50) := by
  have hyb := good_mass_bounds y e hy hind
  have hzb (i : C) : z i ≤ e := by
    have h := Finset.single_le_sum (fun j (_ : j ∈ (Finset.univ : Finset C)) => hz j)
      (Finset.mem_univ i)
    rwa [hsz] at h
  constructor
  · rw [Finset.sum_add_distrib, hy, hsz]
    ring
  constructor
  · intro i
    have hb := hyb i
    have h0 := hz i
    have hu := hzb i
    constructor
    · linarith only [hb.1, he]
    constructor
    · linarith only [hb.1, he, h0]
    · linarith only [hb.2, hu, he]
  · intro i
    have hb0 := hyb i
    have hb2 := hyb (i+2)
    have hz0 := hz i
    have hz2 := hz (i+2)
    have hzp := nonnegative_class_pair_le_sum z e hz hsz i
    have hyp := hind i
    constructor
    · linarith only [hb0.1,hb2.1,hz0,hz2,he]
    · linarith only [hyp,hzp,he]

end
end MathFleetC5Deletion


open scoped BigOperators

namespace MathFleetC5Deletion

universe u
variable {V : Type u}

/-- The five-cycle adjacency convention used throughout the deletion collar. -/
def cycleAdj (i j : Fin 5) : Prop := j = i + 1 ∨ i = j + 1

instance cycleAdj_decidable : DecidableRel cycleAdj := fun i j => by
  unfold cycleAdj
  infer_instance

theorem cycleAdj_symm (i j : Fin 5) : cycleAdj i j ↔ cycleAdj j i := by
  simp only [cycleAdj, or_comm]

/-- Two types that are not adjacent have a common legal neighbor type. -/
theorem common_cycle_neighbor :
    ∀ i j : Fin 5, ¬ cycleAdj i j →
      ∃ k : Fin 5, cycleAdj i k ∧ cycleAdj j k := by
  decide

/-- A finite weighted charging bound.  No symmetry assumption is needed:
we bound the two endpoint charges by the full square of the vertex set. -/
theorem finite_charge_bound
    (s : Finset V) (w l : V → ℝ) (K : V → V → Prop)
    [DecidableRel K] (c : ℝ)
    (hw : ∀ v ∈ s, 0 ≤ w v)
    (hl : ∀ v ∈ s, 0 ≤ l v)
    (hcharge : ∀ u ∈ s, ∀ v ∈ s, K u v → c ≤ l u + l v) :
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) ≤
      2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by
  have hp (u : V) (hu : u ∈ s) (v : V) (hv : v ∈ s) :
      c * (if K u v then w u * w v else 0) ≤
        w u * w v * (l u + l v) := by
    by_cases h : K u v
    · simp only [h, if_true]
      calc
        c * (w u * w v) ≤ (l u + l v) * (w u * w v) :=
          mul_le_mul_of_nonneg_right (hcharge u hu v hv h)
            (mul_nonneg (hw u hu) (hw v hv))
        _ = w u * w v * (l u + l v) := by ring
    · simp only [h, if_false, mul_zero]
      exact mul_nonneg (mul_nonneg (hw u hu) (hw v hv))
        (add_nonneg (hl u hu) (hl v hv))
  calc
    c * (∑ u ∈ s, ∑ v ∈ s, if K u v then w u * w v else 0) =
        ∑ u ∈ s, ∑ v ∈ s, c * (if K u v then w u * w v else 0) := by
      simp only [Finset.mul_sum]
    _ ≤ ∑ u ∈ s, ∑ v ∈ s, w u * w v * (l u + l v) := by
      apply Finset.sum_le_sum
      intro u hu
      exact Finset.sum_le_sum (fun v hv => hp u hu v hv)
    _ = (∑ u ∈ s, w u * l u) * (∑ v ∈ s, w v) +
        (∑ u ∈ s, w u) * (∑ v ∈ s, w v * l v) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v hv
      ring
    _ = 2 * (∑ u ∈ s, w u) * (∑ u ∈ s, w u * l u) := by ring

section GoodClasses

variable [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (G : Finset V) (w : V → ℝ)

/-- Mass of one original good class. -/
def goodClassMass (j : Fin 5) : ℝ :=
  ∑ z ∈ G, if g z = j then w z else 0

/-- Missing legal adjacency from a vertex into the original good set. -/
def missingGood (u : V) : ℝ :=
  ∑ z ∈ G, if cycleAdj (g u) (g z) ∧ ¬ R u z then w z else 0

theorem missingGood_nonneg
    (hw : ∀ z ∈ G, 0 ≤ w z) (u : V) :
    0 ≤ missingGood R g G w u := by
  unfold missingGood
  apply Finset.sum_nonneg
  intro z hz
  split_ifs <;> simp_all

/-- If two vertices have disjoint neighborhoods in a shared legal good class,
their combined missing legal adjacency pays for the whole class. -/
theorem shared_class_charge
    (hw : ∀ z ∈ G, 0 ≤ w z)
    (u v : V) (j : Fin 5)
    (hu : cycleAdj (g u) j) (hv : cycleAdj (g v) j)
    (hdisj : ∀ z ∈ G, ¬ (R u z ∧ R v z)) :
    goodClassMass g G w j ≤ missingGood R g G w u + missingGood R g G w v := by
  unfold goodClassMass missingGood
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z hz
  by_cases hj : g z = j
  · by_cases hru : R u z
    · have hrv : ¬ R v z := fun h => hdisj z hz ⟨hru, h⟩
      simp [hj, hu, hv, hru, hrv]
    · by_cases hrv : R v z
      · simp [hj, hu, hv, hru, hrv]
      · have h : w z ≤ w z + w z := by linarith [hw z hz]
        simpa [hj, hu, hv, hru, hrv] using h
  · simp only [hj, if_false]
    apply add_nonneg
    · split_ifs <;> simp_all
    · split_ifs <;> simp_all

/-- Triangle-freeness supplies the disjoint-neighborhood premise. -/
theorem illegal_pair_charge
    (hw : ∀ z ∈ G, 0 ≤ w z) (c : ℝ)
    (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (u v : V) (hR : R u v) (hbad : ¬ cycleAdj (g u) (g v)) :
    c ≤ missingGood R g G w u + missingGood R g G w v := by
  obtain ⟨j, hu, hv⟩ := common_cycle_neighbor (g u) (g v) hbad
  apply le_trans (hy j)
  apply shared_class_charge R g G w hw u v j hu hv
  intro z hz h
  exact htri u v z hR h.1 h.2

/-- Ordered illegal bad-bad mass is charged to unordered bad-good deficits. -/
theorem bad_bad_charge
    (B : Finset V) (hwB : ∀ u ∈ B, 0 ≤ w u) (hwG : ∀ z ∈ G, 0 ≤ w z)
    (c : ℝ) (hy : ∀ j : Fin 5, c ≤ goodClassMass g G w j)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False) :
    c * (∑ u ∈ B, ∑ v ∈ B,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
      2 * (∑ u ∈ B, w u) * (∑ u ∈ B, w u * missingGood R g G w u) := by
  apply finite_charge_bound B w (missingGood R g G w)
    (fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)) c hwB
  · intro u hu
    exact missingGood_nonneg R g G w hwG u
  · intro u hu v hv h
    exact illegal_pair_charge R g G w hwG c hy htri u v h.1 h.2

end GoodClasses

/-- Once the full ordered missing mass D contains both orientations of the
bad-good deficit L, the charge becomes c I ≤ e D. -/
theorem charge_to_ordered_missing
    (I D e L c : ℝ) (he : 0 ≤ e)
    (hcharge : c * I ≤ 2 * e * L) (hmissing : 2 * L ≤ D) :
    c * I ≤ e * D := by
  have h := mul_le_mul_of_nonneg_left hmissing he
  nlinarith

/-- Constants for deleting at most 1/50 of the weight. -/
theorem charge_constant_one_fiftieth
    (I D e L : ℝ)
    (he : e ≤ (1 : ℝ) / 50) (hL : 0 ≤ L)
    (hcharge : ((9 : ℝ) / 50) * I ≤ 2 * e * L)
    (hmissing : 2 * L ≤ D) :
    I ≤ D / 9 := by
  have hsmall : 2 * e * L ≤ L / 25 := by nlinarith
  nlinarith

section WholeVertexSums

variable [Fintype V] [DecidableEq V]

/-- Restricting a symmetric nonnegative matrix to the two oriented parts of
a cut accounts for at most its total mass. -/
theorem twice_cut_le_total
    (F : V → V → ℝ) (bad : V → Prop) [DecidablePred bad]
    (hF : ∀ u v, 0 ≤ F u v) (hsym : ∀ u v, F u v = F v u) :
    2 * (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) ≤
      ∑ u : V, ∑ v : V, F u v := by
  have hswap :
      (∑ u : V, ∑ v : V, if ¬ bad u ∧ bad v then F u v else 0) =
      (∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    simp only [and_comm, hsym v u]
  have hpoint (u v : V) :
      (if bad u ∧ ¬ bad v then F u v else 0) +
      (if ¬ bad u ∧ bad v then F u v else 0) ≤ F u v := by
    by_cases hu : bad u <;> by_cases hv : bad v <;>
      simp [hu, hv, hF u v]
  have hsum :
      (∑ u : V, ∑ v : V,
        ((if bad u ∧ ¬ bad v then F u v else 0) +
        (if ¬ bad u ∧ bad v then F u v else 0))) ≤
      ∑ u : V, ∑ v : V, F u v := by
    exact Finset.sum_le_sum (fun u hu =>
      Finset.sum_le_sum (fun v hv => hpoint u v))
  simp only [Finset.sum_add_distrib] at hsum
  rw [hswap] at hsum
  linarith

/-- Reindex a finite weighted sum by its five class fibers. -/
theorem sum_label_fiber (g : V → Fin 5) (f : V → ℝ) (H : Fin 5 → ℝ) :
    (∑ i : Fin 5, H i * (∑ u : V, if g u = i then f u else 0)) =
      ∑ u : V, H (g u) * f u := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u hu
  simp only [mul_ite, mul_zero]
  simp

/-- Double fiber reindexing for an arbitrary pair coefficient. -/
theorem sum_label_pair
    (g : V → Fin 5) (f : V → V → ℝ) (H : Fin 5 → Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
      ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
  rw [Finset.sum_comm]
  calc
    (∑ j : Fin 5, ∑ i : Fin 5, H i j *
      (∑ u : V, if g u = i then
        (∑ v : V, if g v = j then f u v else 0) else 0)) =
        ∑ j : Fin 5, ∑ u : V, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact sum_label_fiber g
        (fun u => ∑ v : V, if g v = j then f u v else 0)
        (fun i => H i j)
    _ = ∑ u : V, ∑ j : Fin 5, H (g u) j *
          (∑ v : V, if g v = j then f u v else 0) := Finset.sum_comm
    _ = ∑ u : V, ∑ v : V, H (g u) (g v) * f u v := by
      apply Finset.sum_congr rfl
      intro u hu
      exact sum_label_fiber g (f u) (H (g u))

end WholeVertexSums

section VertexAccounting

variable [Fintype V] [DecidableEq V]
variable (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (w : V → ℝ)
variable (bad : V → Prop) [DecidablePred bad]

/-- Complete vertex-level charge, including the two orientations of the
missing bad-good edges. All actual edges incident to a good vertex must be
legal in the extended five-type template. -/
theorem ordered_illegal_le_missing_ninth
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (9 : ℝ) / 50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) / 9 := by
  classical
  let G : Finset V := Finset.univ.filter (fun z => ¬ bad z)
  let l : V → ℝ := missingGood R g G w
  let wB : V → ℝ := fun u => if bad u then w u else 0
  let K : V → V → Prop := fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)
  let F : V → V → ℝ := fun u v =>
    if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0
  let e : ℝ := ∑ u : V, wB u
  let L : ℝ := ∑ u : V, wB u * l u
  let I : ℝ := ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
  let D : ℝ := ∑ u : V, ∑ v : V, F u v
  have hwB (u : V) : 0 ≤ wB u := by
    dsimp [wB]
    split_ifs <;> simp_all
  have hl (u : V) : 0 ≤ l u :=
    missingGood_nonneg R g G w (fun z hz => hw z) u
  have hLn : 0 ≤ L := by
    exact Finset.sum_nonneg (fun u hu => mul_nonneg (hwB u) (hl u))
  have hF (u v : V) : 0 ≤ F u v := by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hFs (u v : V) : F u v = F v u := by
    by_cases ha : cycleAdj (g u) (g v)
    · have ha' : cycleAdj (g v) (g u) := (cycleAdj_symm (g u) (g v)).mp ha
      by_cases hr : R u v
      · have hr' : R v u := (hsym u v).mp hr
        simp [F, ha, ha', hr, hr']
      · have hr' : ¬ R v u := fun h => hr ((hsym u v).mpr h)
        simp [F, ha, ha', hr, hr', mul_comm]
    · have ha' : ¬ cycleAdj (g v) (g u) :=
        fun h => ha ((cycleAdj_symm (g u) (g v)).mpr h)
      simp [F, ha, ha']
  have hL :
      L = ∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0 := by
    change (∑ u : V, wB u * l u) = _
    apply Finset.sum_congr rfl
    intro u hu
    dsimp [wB, l, missingGood, G]
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hbu : bad u <;> by_cases hbV : bad v <;>
      by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
      simp [F, hbu, hbV, ha, hr]
  have hmissing : 2 * L ≤ D := by
    have h := twice_cut_le_total F bad hF hFs
    rw [← hL] at h
    exact h
  have hI :
      (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) = I := by
    change (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) =
      ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hk : K u v
    · have hbu : bad u := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inl h))
      have hbV : bad v := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inr h))
      simp only [hk, if_true, wB, hbu, hbV]
    · simp only [hk, if_false]
  have hc := finite_charge_bound Finset.univ wB l K ((9 : ℝ) / 50)
    (fun u hu => hwB u) (fun u hu => hl u)
    (fun u hu v hv h =>
      illegal_pair_charge R g G w (fun z hz => hw z)
        ((9 : ℝ) / 50) hy htri u v h.1 h.2)
  rw [hI] at hc
  have hc' : ((9 : ℝ) / 50) * I ≤ 2 * e * L := by
    simpa only [e, L] using hc
  have he' : e ≤ (1 : ℝ) / 50 := he
  change I ≤ D / 9
  exact charge_constant_one_fiftieth I D e L he' hLn hc' hmissing

end VertexAccounting

section ClassAccounting

variable [Fintype V] [DecidableEq V]

def classMass (g : V → Fin 5) (w : V → ℝ) (i : Fin 5) : ℝ :=
  ∑ u : V, if g u = i then w u else 0

def classPair (g : V → Fin 5) (f : V → V → ℝ) (i j : Fin 5) : ℝ :=
  ∑ u : V, if g u = i then
    (∑ v : V, if g v = j then f u v else 0) else 0

def classEnergy (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ) (i j : Fin 5) : ℝ :=
  classPair g (fun u v => if R u v then w u * w v else 0) i j

theorem classPair_nonneg
    (g : V → Fin 5) (f : V → V → ℝ) (hf : ∀ u v, 0 ≤ f u v)
    (i j : Fin 5) :
    0 ≤ classPair g f i j := by
  unfold classPair
  apply Finset.sum_nonneg
  intro u hu
  split_ifs
  · apply Finset.sum_nonneg
    intro v hv
    split_ifs <;> simp_all
  · exact le_rfl

theorem classPair_mono
    (g : V → Fin 5) (f h : V → V → ℝ)
    (hf : ∀ u v, f u v ≤ h u v) (i j : Fin 5) :
    classPair g f i j ≤ classPair g h i j := by
  unfold classPair
  apply Finset.sum_le_sum
  intro u hu
  split_ifs
  · apply Finset.sum_le_sum
    intro v hv
    split_ifs <;> simp_all
  · exact le_rfl

theorem classPair_sub
    (g : V → Fin 5) (f h : V → V → ℝ) (i j : Fin 5) :
    classPair g (fun u v => f u v - h u v) i j =
      classPair g f i j - classPair g h i j := by
  unfold classPair
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hj : g v = j <;> simp [hj]
  · simp [hi]

theorem classPair_product
    (g : V → Fin 5) (w : V → ℝ) (i j : Fin 5) :
    classPair g (fun u v => w u * w v) i j =
      classMass g w i * classMass g w j := by
  unfold classPair classMass
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hi : g u = i
  · simp only [hi, if_true]
    simp only [Finset.mul_sum, mul_ite, mul_zero]
  · simp [hi]

theorem classMass_nonneg
    (g : V → Fin 5) (w : V → ℝ) (hw : ∀ u, 0 ≤ w u) (i : Fin 5) :
    0 ≤ classMass g w i := by
  unfold classMass
  apply Finset.sum_nonneg
  intro u hu
  split_ifs <;> simp_all

theorem classMass_sum (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, classMass g w i) = ∑ u : V, w u := by
  simpa only [classMass, one_mul] using
    sum_label_fiber g w (fun _ => (1 : ℝ))

theorem classEnergy_bounds
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (i j : Fin 5) :
    0 ≤ classEnergy R g w i j ∧
      classEnergy R g w i j ≤ classMass g w i * classMass g w j := by
  constructor
  · apply classPair_nonneg
    intro u v
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  · rw [← classPair_product g w i j]
    apply classPair_mono
    intro u v
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw u) (hw v)

theorem class_illegal_identity
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) := by
  have h := sum_label_pair g
    (fun u v => if R u v then w u * w v else 0)
    (fun i j => if ¬ cycleAdj i j then (1 : ℝ) else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  change (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if ¬ cycleAdj (g u) (g v) then
        (if R u v then w u * w v else 0) else 0) at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
    simp [ha, hr]

theorem class_missing_identity
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) =
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) := by
  have h := sum_label_pair g
    (fun u v => w u * w v - (if R u v then w u * w v else 0))
    (fun i j => if cycleAdj i j then (1 : ℝ) else 0)
  have hpair (i j : Fin 5) :
      classPair g (fun u v => w u * w v -
        (if R u v then w u * w v else 0)) i j =
      classMass g w i * classMass g w j - classEnergy R g w i j := by
    rw [classPair_sub, classPair_product]
    rfl
  change (∑ i : Fin 5, ∑ j : Fin 5, (if cycleAdj i j then (1 : ℝ) else 0) *
      classPair g (fun u v => w u * w v -
        (if R u v then w u * w v else 0)) i j) =
    (∑ u : V, ∑ v : V, (if cycleAdj (g u) (g v) then (1 : ℝ) else 0) *
      (w u * w v - (if R u v then w u * w v else 0))) at h
  simp only [hpair, ite_mul, one_mul, zero_mul] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
    simp [ha, hr]

/-- Class-matrix form needed by the ten-template average theorem. -/
theorem class_illegal_le_missing_ninth
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (9 : ℝ) / 50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) ≤
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) / 9 := by
  rw [class_illegal_identity, class_missing_identity]
  exact ordered_illegal_le_missing_ninth R g w bad hw hsym htri hlegal hy he

/-- A class coefficient lifts to exactly the corresponding vertex mass. -/
theorem lift_class_mass
    (g : V → Fin 5) (w : V → ℝ) (a : Fin 5 → ℝ) :
    (∑ i : Fin 5, a i * classMass g w i) =
      ∑ u : V, w u * a (g u) := by
  have h := sum_label_fiber g w a
  simpa only [classMass, mul_comm] using h

/-- Exact ordered-energy identity for lifting class coefficients to vertices. -/
theorem lift_class_cost
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ) (a : Fin 5 → ℝ) :
    (∑ i : Fin 5, ∑ j : Fin 5, a i * a j * classEnergy R g w i j) =
      ∑ u : V, ∑ v : V,
        if R u v then (w u * a (g u)) * (w v * a (g v)) else 0 := by
  have h := sum_label_pair g
    (fun u v => if R u v then w u * w v else 0)
    (fun i j => a i * a j)
  change (∑ i : Fin 5, ∑ j : Fin 5, a i * a j * classEnergy R g w i j) =
    (∑ u : V, ∑ v : V,
      a (g u) * a (g v) * (if R u v then w u * w v else 0)) at h
  rw [h]
  apply Finset.sum_congr rfl
  intro u hu
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hr : R u v
  · simp only [hr, if_true]
    ring
  · simp [hr]

/-- Exact split of a class into its original good and reassigned bad mass. -/
theorem classMass_good_bad
    (g : V → Fin 5) (w : V → ℝ) (bad : V → Prop) [DecidablePred bad]
    (i : Fin 5) :
    classMass g w i =
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      classMass g (fun u => if bad u then w u else 0) i := by
  unfold classMass goodClassMass
  rw [Finset.sum_filter]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u hu
  by_cases hb : bad u <;> by_cases hi : g u = i <;> simp [hb, hi]


end ClassAccounting

end MathFleetC5Deletion

namespace MathFleetC5Deletion

private theorem two_apart_labels_distinct :
    ∀ i : Fin 5, i ≠ i + 2 := by
  decide

private theorem two_apart_labels_independent :
    ∀ i a b : Fin 5,
      (a = i ∨ a = i + 2) → (b = i ∨ b = i + 2) → ¬ cycleAdj a b := by
  decide

/-- The two nonadjacent good fibers form a genuinely independent vertex set. -/
theorem good_two_apart_independent
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (G : Finset V)
    (hlegal : ∀ u ∈ G, ∀ v ∈ G, R u v → cycleAdj (g u) (g v))
    (i : Fin 5) :
    ∀ u ∈ G.filter (fun z => g z = i ∨ g z = i + 2),
      ∀ v ∈ G.filter (fun z => g z = i ∨ g z = i + 2), ¬ R u v := by
  classical
  intro u hu v hv hR
  obtain ⟨huG, huLabel⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvG, hvLabel⟩ := Finset.mem_filter.mp hv
  exact two_apart_labels_independent i (g u) (g v) huLabel hvLabel
    (hlegal u huG v hvG hR)

/-- The two fibers are disjoint, so their masses add exactly. -/
theorem goodClassMass_pair_eq_sum_filter
    {V : Type*} [DecidableEq V]
    (g : V → Fin 5) (G : Finset V) (w : V → ℝ) (i : Fin 5) :
    goodClassMass g G w i + goodClassMass g G w (i + 2) =
      ∑ z ∈ G.filter (fun z => g z = i ∨ g z = i + 2), w z := by
  classical
  unfold goodClassMass
  rw [Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hi : g z = i
  · have hj : g z ≠ i + 2 := by
      intro h
      exact two_apart_labels_distinct i (hi.symm.trans h)
    simp [hi, hj]
  · by_cases hj : g z = i + 2 <;> simp [hi, hj]

/-- An independent-set mass bound transfers to every nonadjacent pair of good
classes. This bridge does not require weight nonnegativity or triangle-freeness. -/
theorem goodClassMass_pair_le_of_independent_bound
    {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (G : Finset V) (w : V → ℝ) (c : ℝ)
    (hlegal : ∀ u ∈ G, ∀ v ∈ G, R u v → cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ z ∈ S, w z) ≤ c)
    (i : Fin 5) :
    goodClassMass g G w i + goodClassMass g G w (i + 2) ≤ c := by
  rw [goodClassMass_pair_eq_sum_filter]
  exact hind _ (good_two_apart_independent R g G hlegal i)

/-- The exact two-fifths interface for the deletion collar. -/
theorem goodClassMass_pair_le_two_fifths
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) → cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ z ∈ S, w z) ≤ (2 : ℝ) / 5)
    (i : Fin 5) :
    goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w (i + 2) ≤ (2 : ℝ) / 5 := by
  refine goodClassMass_pair_le_of_independent_bound R g _ w ((2 : ℝ) / 5) ?_ hind i
  intro u hu v hv hR
  exact hlegal u v hR (Or.inl (Finset.mem_filter.mp hu).2)

end MathFleetC5Deletion

-- Append after C5DeletionTemplate.lean and C5DeletionCharge.lean.
-- Both dependency files import Mathlib and use this same namespace.

namespace MathFleetC5Deletion
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- A deleted-C5 collar with an explicit total coloring. The good-pair mass
hypothesis is exactly the independent-set bound on two nonconsecutive good
classes. No claim about a global finite cover is part of this theorem. -/
theorem exists_half_of_deleted_c5_coloring
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ i : Fin 5,
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w (i+2) ≤ 2/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  classical
  let y : Fin 5 → ℝ :=
    goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w
  let z : Fin 5 → ℝ := classMass g (fun u => if bad u then w u else 0)
  let e : ℝ := ∑ u : V, if bad u then w u else 0
  let X : Fin 5 → ℝ := classMass g w
  let E : Fin 5 → Fin 5 → ℝ := classEnergy R g w
  have hsplit (i : Fin 5) : X i = y i + z i :=
    classMass_good_bad g w bad i
  have hsumX : (∑ i : Fin 5, X i) = 1 :=
    (classMass_sum g w).trans hwtotal
  have hsumz : (∑ i : Fin 5, z i) = e :=
    classMass_sum g (fun u => if bad u then w u else 0)
  have hsumy : (∑ i : Fin 5, y i) = 1-e := by
    have h : (∑ i : Fin 5, X i) =
        (∑ i : Fin 5, y i) + (∑ i : Fin 5, z i) := by
      simp_rw [hsplit]
      exact Finset.sum_add_distrib
    linarith only [h, hsumX, hsumz]
  have hz (i : Fin 5) : 0 ≤ z i := by
    apply classMass_nonneg
    intro u
    split_ifs <;> simp_all
  have hreb := reassigned_bounds y z e hsumy hind hz hsumz he
  have hX : ∀ i, (9 : ℝ)/50 ≤ X i ∧ X i ≤ 6/25 := by
    intro i
    rw [hsplit i]
    exact (hreb.2.1 i).2
  have hpair : ∀ i,
      (9 : ℝ)/25 ≤ X i + X (i+2) ∧ X i + X (i+2) ≤ 21/50 := by
    intro i
    rw [hsplit i, hsplit (i+2)]
    exact hreb.2.2 i
  have hgood : ∀ i : Fin 5,
      (9 : ℝ)/50 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i :=
    fun i => (hreb.2.1 i).1
  have henergy := classEnergy_bounds R g w hw
  have hdefect : illegal E ≤ missing X E / 9 := by
    have h := class_illegal_le_missing_ninth R g w bad hw hsym htri hlegal hgood he
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if ¬ cycleAdj i j then E i j else 0) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
        X i * X j - E i j else 0) / 9 at h
    have hie (i j : Fin 5) :
        (if ¬ cycleAdj i j then E i j else 0) =
          (if cycAdj i j then 0 else E i j) := by
      by_cases ha : cycleAdj i j
      · have ha' : cycAdj i j := ha
        simp [ha, ha']
      · have ha' : ¬ cycAdj i j := ha
        simp [ha, ha']
    simp_rw [hie] at h
    simpa only [illegal, missing, cycAdj, cycleAdj] using h
  obtain ⟨a, ha, hamass, hacost⟩ := exists_class_half X E hsumX hX hpair
    (fun i j => (henergy i j).1)
    (fun i j hij => (henergy i j).2) hdefect
  refine ⟨fun u => w u * a (g u), ?_, ?_, ?_⟩
  · intro u
    constructor
    · exact mul_nonneg (hw u) (ha (g u)).1
    · calc
        w u * a (g u) ≤ w u * 1 :=
          mul_le_mul_of_nonneg_left (ha (g u)).2 (hw u)
        _ = w u := mul_one _
  · rw [← lift_class_mass g w a]
    exact hamass
  · rw [← lift_class_cost R g w a]
    exact hacost

/-- Public collar endpoint using only the original independent-set mass
hypothesis and a supplied total C5 coloring legal at every good incidence. -/
theorem exists_half_of_deleted_c5
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  apply exists_half_of_deleted_c5_coloring R g w bad hw hwtotal hsym htri hlegal
  · exact goodClassMass_pair_le_two_fifths R g w bad hlegal hind
  · exact he


end MathFleetC5Deletion

-- Append after the verified fractional-rounding helpers and C5DeletionCombined.
namespace MathFleetC5Deletion
open scoped BigOperators

theorem deleted_c5_mask {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hlegal : ∀ u v, G.Adj u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ u ∈ I, w u) ≤ 1/2 ∧
      1/2 - (∑ u ∈ I, w u) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun u => if u ∈ I then w u else if u = j then
          1/2 - (∑ v ∈ I, w v) else 0) ≤ 1 := by
  classical
  obtain ⟨f, hf, hmass, hcost⟩ := exists_half_of_deleted_c5 G.Adj g w bad
    hw hwtotal (fun u v => ⟨fun h => h.symm, fun h => h.symm⟩)
    (fun u v z huv huz hvz => hTF u v z huv hvz huz)
    hlegal hind he
  obtain ⟨I, j, hj, hI, hp, hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hmass
  refine ⟨I, j, hj, hI, hp, ?_⟩
  have hc : MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 := hcost
  nlinarith only [hc, hQ]

end MathFleetC5Deletion

-- Append after C5DeletionCombined.lean.  This file defines its own canonical
-- Vega relation, definitionally equal to MathFleetVegaStructure.adj.
namespace MathFleetC5DeletionVega
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev V := Fin 8 ⊕ Fin 8

def adj : V → V → Prop := fun x y =>
  match x, y with
  | Sum.inl p, Sum.inl q =>
    3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
    ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
    ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
    ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
    (t₁.val < 6 ∧ t₂.val < 6 ∧
      ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
    (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
    (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
    (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
    (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))

instance : DecidableRel adj := by
  intro x y
  cases x <;> cases y <;> unfold adj <;> infer_instance


theorem adj_symmetric : ∀ u v : V, adj u v ↔ adj v u := by decide

theorem adj_triangle_free :
    ∀ u v z : V, adj u v → adj u z → adj v z → False := by decide

structure CollarColoring where
  good : Finset V
  label : V → Fin 5
  legal : ∀ u v : V, adj u v → (u ∈ good ∨ v ∈ good) →
    MathFleetC5Deletion.cycleAdj (label u) (label v)

/-- Every record contains its own finite, kernel-computed legality proof.
No enumeration completeness premise is used by the collar theorem. -/
def collarColorings : Fin 103 → CollarColoring := ![
  -- good support mask 879
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 891
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 951
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 4, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 957
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 1005
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 4, 3, 0, 0, 2],
    legal := by decide },
  -- good support mask 1754
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 2, 3, 2, 1],
    legal := by decide },
  -- good support mask 1902
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 1914
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 1980
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 2028
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 2, 1, 3, 0, 3, 2],
    legal := by decide },
  -- good support mask 2415
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 4, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2427
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 4, 4, 2, 0] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2487
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 1, 1, 4, 4, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2493
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 1, 1, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2541
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 3, 3, 1, 1, 4, 2, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 2550
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 0, 3, 4, 0, 3, 0, 0],
    legal := by decide },
  -- good support mask 3286
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 2, 3, 4, 0, 3, 2, 0],
    legal := by decide },
  -- good support mask 3794
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 3, 2, 3],
    legal := by decide },
  -- good support mask 3942
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 3954
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 4068
  { good := {Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3},
    label := Sum.elim ![0, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 4, 0, 0, 2, 3],
    legal := by decide },
  -- good support mask 4719
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4731
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 1, 1, 4, 2] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4791
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 2, 0, 3, 3, 1, 1, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4797
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 2, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4827
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 4845
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 4},
    label := Sum.elim ![2, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 1, 2, 3, 1, 1],
    legal := by decide },
  -- good support mask 6255
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6267
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6327
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 4, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6333
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 6381
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![4, 3, 0, 4, 3, 2, 2, 0],
    legal := by decide },
  -- good support mask 7247
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 3, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7319
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 3, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7325
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7373
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 0, 3, 1, 1] ![3, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7827
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 3, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7833
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 7881
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4},
    label := Sum.elim ![4, 2, 2, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 8662
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 5},
    label := Sum.elim ![0, 0, 3, 3, 1, 4, 4, 2] ![4, 0, 3, 4, 2, 3, 0, 2],
    legal := by decide },
  -- good support mask 9039
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 2, 2, 0, 3, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9111
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 3, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9117
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 4, 2, 0, 0, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9165
  { good := {Sum.inl 0, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 5},
    label := Sum.elim ![4, 2, 2, 0, 0, 3, 1, 1] ![3, 4, 0, 3, 1, 2, 2, 3],
    legal := by decide },
  -- good support mask 9438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 0, 3, 3, 1, 4, 4, 2] ![4, 2, 3, 4, 2, 3, 2, 2],
    legal := by decide },
  -- good support mask 10062
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 4, 4, 1, 3, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 10140
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 2, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 10188
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5},
    label := Sum.elim ![2, 4, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 12506
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![2, 0, 3, 3, 1, 1, 4, 2] ![4, 2, 3, 1, 2, 3, 1, 2],
    legal := by decide },
  -- good support mask 12754
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 3, 3, 1, 1, 4, 2] ![4, 0, 3, 1, 2, 3, 3, 2],
    legal := by decide },
  -- good support mask 13203
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 2, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 13209
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 13257
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![1, 3, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 14446
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14458
  { good := {Sum.inl 1, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 4, 4, 1, 3] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14524
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inl 7, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 3, 0, 2, 2, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14572
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 0, 0, 2, 2, 4, 1, 1] ![1, 3, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14694
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 1] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14706
  { good := {Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 3] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 14820
  { good := {Sum.inl 2, Sum.inl 5, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![0, 0, 0, 2, 2, 4, 1, 1] ![1, 0, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 15438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 1, 1, 4, 2, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 15516
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 3, 1, 4, 4, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 15564
  { good := {Sum.inl 2, Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5},
    label := Sum.elim ![3, 1, 1, 4, 4, 2, 0, 0] ![0, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 20294
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 3, 1, 1, 4, 4] ![1, 2, 3, 4, 3, 0, 2, 3],
    legal := by decide },
  -- good support mask 20420
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 3, 3, 1, 4, 4] ![1, 2, 3, 4, 3, 0, 2, 3],
    legal := by decide },
  -- good support mask 24216
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6},
    label := Sum.elim ![4, 4, 2, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 24264
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6},
    label := Sum.elim ![4, 2, 2, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 0, 3, 2],
    legal := by decide },
  -- good support mask 26438
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![2, 4, 4, 1, 3, 3, 0, 0] ![3, 2, 1, 0, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 26564
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![2, 4, 4, 1, 1, 3, 0, 0] ![3, 2, 1, 0, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 29479
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 2, 2] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 29491
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 2, 4] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 29497
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 4, 4] ![2, 1, 2, 0, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 31015
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 1] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31027
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 3] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31033
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 3, 3] ![1, 0, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 31896
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![3, 3, 1, 4, 4, 2, 0, 0] ![3, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 31944
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6},
    label := Sum.elim ![3, 1, 1, 4, 4, 2, 0, 0] ![3, 0, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 36647
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 4] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 36659
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 2] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 36665
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 2, 2] ![1, 2, 3, 4, 0, 2, 2, 3],
    legal := by decide },
  -- good support mask 40487
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 3, 3] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 40499
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 3, 1] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 40505
  { good := {Sum.inl 0, Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 1, 1] ![0, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 42904
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![2, 2, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 42952
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 0, 4, 2, 3],
    legal := by decide },
  -- good support mask 45976
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 46024
  { good := {Sum.inl 3, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 3, 3, 0, 0, 0, 4, 4] ![2, 1, 0, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 47430
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 2, 4, 4, 1, 1] ![1, 2, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 47556
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 2, 2, 4, 1, 1] ![1, 2, 0, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 48198
  { good := {Sum.inl 1, Sum.inl 2, Sum.inl 6, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 2, 2, 0, 0] ![0, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 48324
  { good := {Sum.inl 2, Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 4, 2, 0, 0] ![0, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 52999
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 4, 4] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 55096
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 56583
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 4, 4] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 56888
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 1, 1] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 59328
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 60167
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 1, Sum.inr 3, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 1, 1, 1, 1, 1] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 61120
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 1, 1, 1, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 62264
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 0, Sum.inr 1, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 0, 0, 0, 4, 4] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 62912
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 0, Sum.inr 2, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![2, 4, 4, 4, 4, 2, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide },
  -- good support mask 63751
  { good := {Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![0, 0, 0, 4, 4, 4, 1, 1] ![1, 2, 3, 4, 3, 2, 2, 3],
    legal := by decide },
  -- good support mask 64056
  { good := {Sum.inl 3, Sum.inl 4, Sum.inl 5, Sum.inr 1, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![4, 4, 4, 0, 0, 0, 4, 4] ![2, 1, 2, 3, 4, 3, 3, 2],
    legal := by decide },
  -- good support mask 64704
  { good := {Sum.inl 6, Sum.inl 7, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5, Sum.inr 6, Sum.inr 7},
    label := Sum.elim ![1, 1, 1, 4, 4, 2, 0, 0] ![3, 2, 1, 2, 3, 4, 2, 3],
    legal := by decide }
]

theorem catalog_fractional_half
    (k : Fin 103) (w : V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (htotal : (∑ u : V, w u) = 1)
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ adj u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if u ∉ (collarColorings k).good then w u else 0) ≤ (1 : ℝ)/50) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if adj u v then f u * f v else 0) ≤ 1/25 := by
  classical
  apply MathFleetC5Deletion.exists_half_of_deleted_c5 adj
    (collarColorings k).label w (fun u => u ∉ (collarColorings k).good)
    hw htotal adj_symmetric adj_triangle_free
  · intro u v hR hgood
    apply (collarColorings k).legal u v hR
    simpa only [not_not] using hgood
  · exact hind
  · exact he

end MathFleetC5DeletionVega

namespace MathFleetExactCell

/-- The ordered edge energy of ordinary mask 3384 with pivot 13. -/
noncomputable def maskCost (a b c d e f : ℝ) : ℝ :=
  2*e*f + 2*(1/2-(a+b+c+d+e+f))*d

/-- Exact twelve-term certificate on a polyhedral region. -/
theorem maskCost_bound (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f ≤ 118582/3003125 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have hc' := sub_nonneg.mpr hc
  have hd' := sub_nonneg.mpr hd
  have he' := sub_nonneg.mpr he
  have hE' := sub_nonneg.mpr hE
  have hf' := sub_nonneg.mpr hf
  have hcert : 0 ≤
      (844/3875)*(a-172/3875) +
      (844/3875)*(b-172/3875) +
      (844/3875)*(c-47/3875) +
      (158/3875)*(d-422/3875) +
      (63/3875)*(f-422/3875) +
      2*(a-172/3875)*(d-422/3875) +
      2*(b-172/3875)*(d-422/3875) +
      2*(c-47/3875)*(d-422/3875) +
      2*(d-422/3875)*(d-422/3875) +
      2*(d-422/3875)*(e-719/7750) +
      2*(d-422/3875)*(f-422/3875) +
      2*(781/7750-e)*(f-422/3875) := by positivity
  unfold maskCost
  nlinarith only [hcert]

theorem maskCost_lt_one_twenty_fifth (a b c d e f : ℝ)
    (ha : 172/3875 ≤ a) (hb : 172/3875 ≤ b)
    (hc : 47/3875 ≤ c) (hd : 422/3875 ≤ d)
    (he : 719/7750 ≤ e) (hE : e ≤ 781/7750)
    (hf : 422/3875 ≤ f) :
    maskCost a b c d e f < 1/25 := by
  have h := maskCost_bound a b c d e f ha hb hc hd he hE hf
  linarith only [h]

end MathFleetExactCell


namespace VegaSparseHalfCertificate

/-- A monotone region for the cost of a half supported on a bipartite component,
an isolated pivot-neighbor class, and an isolated filler class. -/
theorem two_component_cost_le
    (a b c d a₀ b₀ c₀ d₀ : ℝ)
    (ha : a₀ ≤ a) (hb : b₀ ≤ b) (hc : c₀ ≤ c) (hd : d₀ ≤ d)
    (hc₀ : 0 ≤ c₀) (hbc : b₀ ≤ c₀) (hac : a ≤ c)
    (hcrit : (1 : ℝ) / 2 ≤ a₀ + b₀ + 2 * c₀ + d₀) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀)) := by
  have hca : 0 ≤ c - a := sub_nonneg.mpr hac
  have hcb : 0 ≤ c - b₀ := sub_nonneg.mpr (le_trans hbc hc)
  have hcn : 0 ≤ c := le_trans hc₀ hc
  have hda : 0 ≤ a - a₀ := sub_nonneg.mpr ha
  have hdb : 0 ≤ b - b₀ := sub_nonneg.mpr hb
  have hdc : 0 ≤ c - c₀ := sub_nonneg.mpr hc
  have hdd : 0 ≤ d - d₀ := sub_nonneg.mpr hd
  have he : 0 ≤ a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2 :=
    sub_nonneg.mpr hcrit
  have hid :
      (2 * a₀ * b₀ + 2 * c₀ * ((1 : ℝ) / 2 - (a₀ + b₀ + c₀ + d₀))) -
        (2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d))) =
      2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by ring
  have hnonneg :
      0 ≤ 2 * (c - c₀) ^ 2 +
        2 * (a₀ + b₀ + 2 * c₀ + d₀ - (1 : ℝ) / 2) * (c - c₀) +
        2 * c * (d - d₀) + 2 * (c - b₀) * (a - a₀) +
        2 * (c - a) * (b - b₀) := by positivity
  linarith

theorem two_component_cost_le_23_625
    (a b c d : ℝ)
    (ha : (2 : ℝ) / 25 ≤ a) (hb : (2 : ℝ) / 25 ≤ b)
    (hc : (3 : ℝ) / 25 ≤ c) (hd : (3 : ℝ) / 25 ≤ d)
    (hac : a ≤ c) :
    2 * a * b + 2 * c * ((1 : ℝ) / 2 - (a + b + c + d)) ≤
      (23 : ℝ) / 625 := by
  calc
    _ ≤ 2 * ((2 : ℝ) / 25) * ((2 : ℝ) / 25) +
        2 * ((3 : ℝ) / 25) *
          ((1 : ℝ) / 2 -
            ((2 : ℝ) / 25 + (2 : ℝ) / 25 + (3 : ℝ) / 25 + (3 : ℝ) / 25)) :=
      two_component_cost_le a b c d _ _ _ _ ha hb hc hd
        (by norm_num) (by norm_num) hac (by norm_num)
    _ = _ := by norm_num

end VegaSparseHalfCertificate


namespace MathFleetVegaStructure

def exactCellMask : Finset V := {L 3, L 4, L 5, R 0, R 2, R 3}
def fourAggregateMask : Finset V := {L 0, L 1, R 0, R 2, R 4, R 7}

theorem exactCell_energy (w : V → ℝ) :
    Q (choose w exactCellMask (R 5)) =
      MathFleetExactCell.maskCost (w (L 3)) (w (L 4)) (w (L 5))
        (w (R 0)) (w (R 2)) (w (R 3)) := by
  simp only [Q_expansion]
  norm_num [choose, mass, exactCellMask, L, R, MathFleetExactCell.maskCost,
    Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem exactCell_sparse_mask (w : V → ℝ)
    (hI : mass w exactCellMask ≤ 1/2)
    (hp : 1/2 - mass w exactCellMask ≤ w (R 5))
    (ha : 172/3875 ≤ w (L 3)) (hb : 172/3875 ≤ w (L 4))
    (hc : 47/3875 ≤ w (L 5)) (hd : 422/3875 ≤ w (R 0))
    (he : 719/7750 ≤ w (R 2)) (hE : w (R 2) ≤ 781/7750)
    (hf : 422/3875 ≤ w (R 3)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1/2 ∧ 1/2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  refine ⟨exactCellMask, R 5, by decide, hI, hp, ?_⟩
  rw [exactCell_energy]
  have h := MathFleetExactCell.maskCost_lt_one_twenty_fifth
    (w (L 3)) (w (L 4)) (w (L 5)) (w (R 0)) (w (R 2)) (w (R 3))
    ha hb hc hd he hE hf
  linarith only [h]

theorem fourAggregate_energy (w : V → ℝ) :
    Q (choose w fourAggregateMask (L 7)) =
      2 * (w (L 0)+w (L 1)) * w (R 0) +
      2 * w (R 2) * (1/2 -
        ((w (L 0)+w (L 1)) + w (R 0) + w (R 2) + (w (R 4)+w (R 7)))) := by
  simp only [Q_expansion]
  norm_num [choose, mass, fourAggregateMask, L, R,
    Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl] <;> ring

theorem fourAggregate_sparse_mask (w : V → ℝ)
    (hI : mass w fourAggregateMask ≤ 1/2)
    (hp : 1/2 - mass w fourAggregateMask ≤ w (L 7))
    (ha : 2/25 ≤ w (L 0)+w (L 1)) (hb : 2/25 ≤ w (R 0))
    (hc : 3/25 ≤ w (R 2)) (hd : 3/25 ≤ w (R 4)+w (R 7))
    (hac : w (L 0)+w (L 1) ≤ w (R 2)) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      mass w I ≤ 1/2 ∧ 1/2 - mass w I ≤ w j ∧
      25 * Q (choose w I j) ≤ 1 := by
  refine ⟨fourAggregateMask, L 7, by decide, hI, hp, ?_⟩
  rw [fourAggregate_energy]
  have h := VegaSparseHalfCertificate.two_component_cost_le_23_625
    (w (L 0)+w (L 1)) (w (R 0)) (w (R 2)) (w (R 4)+w (R 7))
    ha hb hc hd hac
  linarith only [h]

end MathFleetVegaStructure

namespace VegaSparseHalfCertificate

/-- The union of all symmetric lower-threshold boxes is one linear region.
The threshold is chosen from the actual aggregate masses, with no rational
grid and no strict positivity assumption on the first two aggregates. -/
theorem exists_symmetric_threshold
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hac : (1 : ℝ)/5 ≤ a+c) (had : (1 : ℝ)/5 ≤ a+d)
    (hbc : (1 : ℝ)/5 ≤ b+c) (hbd : (1 : ℝ)/5 ≤ b+d) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ (1 : ℝ)/10 ∧
      x ≤ a ∧ x ≤ b ∧ (1 : ℝ)/5-x ≤ c ∧ (1 : ℝ)/5-x ≤ d := by
  let x : ℝ := min a (min b ((1 : ℝ)/10))
  have hx0 : 0 ≤ x :=
    le_min ha (le_min hb (by norm_num))
  have hxa : x ≤ a := min_le_left _ _
  have hxb : x ≤ b :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hx10 : x ≤ (1 : ℝ)/10 :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hcx : (1 : ℝ)/5-c ≤ x := by
    apply le_min
    · linarith only [hac]
    · apply le_min
      · linarith only [hbc]
      · linarith only [hc]
  have hdx : (1 : ℝ)/5-d ≤ x := by
    apply le_min
    · linarith only [had]
    · apply le_min
      · linarith only [hbd]
      · linarith only [hd]
  refine ⟨x, hx0, hx10, hxa, hxb, ?_, ?_⟩ <;> linarith only [hcx, hdx]

/-- A single linear sufficient region for each four-aggregate half motif.
This subsumes every symmetric threshold profile
(x,x,1/5-x,1/5-x), for all real x in [0,1/10]. -/
theorem two_component_cost_le_symmetric_continuum
    (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : (1 : ℝ)/10 ≤ c) (hd : (1 : ℝ)/10 ≤ d)
    (hacross : (1 : ℝ)/5 ≤ a+c) (hadcross : (1 : ℝ)/5 ≤ a+d)
    (hbcross : (1 : ℝ)/5 ≤ b+c) (hbdcross : (1 : ℝ)/5 ≤ b+d)
    (hac : a ≤ c) :
    2*a*b + 2*c*((1 : ℝ)/2-(a+b+c+d)) ≤ (1 : ℝ)/25 := by
  obtain ⟨x, hx0, hx10, hxa, hxb, hxc, hxd⟩ :=
    exists_symmetric_threshold a b c d ha hb hc hd hacross hadcross hbcross hbdcross
  have hbase : 0 ≤ (1 : ℝ)/5-x := by linarith only [hx10]
  have horder : x ≤ (1 : ℝ)/5-x := by linarith only [hx10]
  have hcrit :
      (1 : ℝ)/2 ≤ x+x+2*((1 : ℝ)/5-x)+((1 : ℝ)/5-x) := by
    linarith only [hx10]
  have hmono := two_component_cost_le a b c d
    x x ((1 : ℝ)/5-x) ((1 : ℝ)/5-x)
    hxa hxb hxc hxd hbase horder hac hcrit
  have hgap : 0 ≤ x*((1 : ℝ)/10-x) :=
    mul_nonneg hx0 (sub_nonneg.mpr hx10)
  nlinarith only [hmono, hgap]

end VegaSparseHalfCertificate

-- Append after the existing worker helpers, C5DeletionCombined,
-- C5DeletionCatalog and C5DeletionRounding.  This adds a proved regional
-- reduction; it does not close the still-open global residual.

namespace MathFleetC5Deletion
noncomputable section
open scoped BigOperators

theorem fraction_complement (X : C → ℝ)
    (hsum : (∑ j, X j) = 1) (hpos : ∀ j, 0 < X j) (i : C) :
    fraction X i false + fraction X (i+4) true = 1 := by
  rw [sum_fin5] at hsum
  fin_cases i
  · change ((1:ℝ)/2-X 0-X 2)/X 3 + ((1:ℝ)/2-X 4-X 1)/X 3 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 3))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 1-X 3)/X 4 + ((1:ℝ)/2-X 0-X 2)/X 4 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 4))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 2-X 4)/X 0 + ((1:ℝ)/2-X 1-X 3)/X 0 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 0))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 3-X 0)/X 1 + ((1:ℝ)/2-X 2-X 4)/X 1 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 1))).mpr
    linarith only [hsum]
  · change ((1:ℝ)/2-X 4-X 1)/X 2 + ((1:ℝ)/2-X 3-X 0)/X 2 = 1
    rw [← add_div]
    apply (div_eq_iff (ne_of_gt (hpos 2))).mpr
    linarith only [hsum]

theorem reassigned_triplet_bound (y z : C → ℝ) (e : ℝ)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i+y (i+2) ≤ (2:ℝ)/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ (1:ℝ)/40) (i : C) (b : Bool) :
    3*((y i+z i)+(y (i+2)+z (i+2)))+
      (y (pivot i b)+z (pivot i b)) ≤ (3:ℝ)/2 := by
  have hyu := (good_mass_bounds y e hy hind (pivot i b)).2
  have hyp := hind i
  have hzpart : 3*(z i+z (i+2))+z (pivot i b) ≤ 3*e := by
    have h0 := hz 0
    have h1 := hz 1
    have h2 := hz 2
    have h3 := hz 3
    have h4 := hz 4
    rw [sum_fin5] at hsz
    fin_cases i <;> cases b
    · change 3*(z 0+z 2)+z 3 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 0+z 2)+z 4 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 1+z 3)+z 4 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 1+z 3)+z 0 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 2+z 4)+z 0 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 2+z 4)+z 1 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 3+z 0)+z 1 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 3+z 0)+z 2 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 4+z 1)+z 2 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
    · change 3*(z 4+z 1)+z 3 ≤ 3*e
      linarith only [hsz,h0,h1,h2,h3,h4]
  linarith only [hyu,hyp,hzpart,he]

theorem fraction_bounds_fortieth (X y z : C → ℝ) (e : ℝ)
    (hsplit : ∀ i, X i=y i+z i)
    (hy : (∑ i, y i) = 1-e)
    (hind : ∀ i, y i+y (i+2) ≤ (2:ℝ)/5)
    (hz : ∀ i, 0 ≤ z i) (hsz : (∑ i, z i) = e)
    (he : e ≤ (1:ℝ)/40) :
    (∀ i, 0 < X i) ∧ (∀ i b, (1:ℝ)/3 ≤ fraction X i b ∧
      fraction X i b ≤ (2:ℝ)/3) := by
  have hpos (i : C) : 0 < X i := by
    have hl := (good_mass_bounds y e hy hind i).1
    rw [hsplit]
    linarith only [hl,hz i,he]
  have hsumX : (∑ i, X i) = 1 := by
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib,hy,hsz]
    ring
  have hlo (i : C) (b : Bool) : (1:ℝ)/3 ≤ fraction X i b := by
    have ht := reassigned_triplet_bound y z e hy hind hz hsz he i b
    have ht' : 3*(X i+X (i+2))+X (pivot i b) ≤ (3:ℝ)/2 := by
      simpa only [hsplit] using ht
    unfold fraction residual
    apply (le_div_iff₀ (hpos (pivot i b))).mpr
    linarith only [ht']
  refine ⟨hpos, ?_⟩
  intro i b
  constructor
  · exact hlo i b
  · cases b with
    | false =>
        have hc := fraction_complement X hsumX hpos i
        linarith only [hc,hlo (i+4) true]
    | true =>
        have hi : (i+1)+4 = i := by fin_cases i <;> decide
        have hc := fraction_complement X hsumX hpos (i+1)
        rw [hi] at hc
        linarith only [hc,hlo (i+1) false]

theorem pairMean_illegal_fortieth (lam : C → Bool → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 2/3)
    (hcomp : ∀ i, lam i false+lam (i+4) true = 1)
    (x y : C) (h : ¬ cycAdj x y) : pairMean lam x y ≤ 7/15 := by
  have hsq (i : C) (b : Bool) : (lam i b)^2 ≤ (2:ℝ)/3*lam i b := by
    have h := hlam i b
    have hp := mul_nonneg (show 0 ≤ lam i b by linarith only [h.1])
      (sub_nonneg.mpr h.2)
    nlinarith only [hp]
  have hc0 : lam 0 false+lam 4 true = 1 := hcomp 0
  have hs0f := hsq 0 false
  have hs0t := hsq 0 true
  have hc1 : lam 1 false+lam 0 true = 1 := hcomp 1
  have hs1f := hsq 1 false
  have hs1t := hsq 1 true
  have hc2 : lam 2 false+lam 1 true = 1 := hcomp 2
  have hs2f := hsq 2 false
  have hs2t := hsq 2 true
  have hc3 : lam 3 false+lam 2 true = 1 := hcomp 3
  have hs3f := hsq 3 false
  have hs3t := hsq 3 true
  have hc4 : lam 4 false+lam 3 true = 1 := hcomp 4
  have hs4f := hsq 4 false
  have hs4t := hsq 4 true
  have h0f := hlam 0 false
  have h0t := hlam 0 true
  have h1f := hlam 1 false
  have h1t := hlam 1 true
  have h2f := hlam 2 false
  have h2t := hlam 2 true
  have h3f := hlam 3 false
  have h3t := hlam 3 true
  have h4f := hlam 4 false
  have h4t := hlam 4 true
  fin_cases x <;> fin_cases y <;>
    norm_num [cycAdj, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] at h <;>
    norm_num [pairMean, mean10, sum_fin5, coeff, pivot, cadd_0_1, cadd_0_2, cadd_0_3, cadd_0_4, cadd_1_1, cadd_1_2, cadd_1_3, cadd_1_4, cadd_2_1, cadd_2_2, cadd_2_3, cadd_2_4, cadd_3_1, cadd_3_2, cadd_3_3, cadd_3_4, cadd_4_1, cadd_4_2, cadd_4_3, cadd_4_4, Fin.ext_iff] <;>
    nlinarith only [h0f, h0t, h1f, h1t, h2f, h2t, h3f, h3t, h4f, h4t, hc0,hc1,hc2,hc3,hc4,hs0f,hs0t,hs1f,hs1t,hs2f,hs2t,hs3f,hs3t,hs4f,hs4t]

theorem class_mean_comparison_fortieth (lam : C → Bool → ℝ) (X : C → ℝ)
    (E : C → C → ℝ)
    (hlam : ∀ i b, 1/3 ≤ lam i b ∧ lam i b ≤ 2/3)
    (hcomp : ∀ i, lam i false+lam (i+4) true = 1)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y) :
    mean10 (classCost lam E) ≤ mean10 (classCost lam (template X)) -
      (1/15) * missing X E + (7/15) * illegal E := by
  have hp (x y : C) :
      pairMean lam x y * E x y ≤ pairMean lam x y * template X x y -
        (1/15) * (if cycAdj x y then X x * X y - E x y else 0) +
        (7/15) * (if cycAdj x y then 0 else E x y) := by
    by_cases h : cycAdj x y
    · have hμ := pairMean_legal lam (fun i b => ⟨(hlam i b).1, by linarith only [(hlam i b).2]⟩) x y h
      have hd := sub_nonneg.mpr (hcap x y h)
      have hm := mul_nonneg (sub_nonneg.mpr hμ) hd
      simp only [template, if_pos h, mul_zero, add_zero]
      nlinarith only [hm]
    · have hμ := pairMean_illegal_fortieth lam hlam hcomp x y h
      have hm := mul_le_mul_of_nonneg_right hμ (hE x y)
      simpa only [template, if_neg h, mul_zero, sub_zero, zero_add] using hm
  have h := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset C)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (Finset.univ : Finset C)) => hp x y))
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
  rw [mean_classCost, mean_classCost]
  exact h

theorem exists_class_half_fortieth (X : C → ℝ) (E : C → C → ℝ)
    (hsum : (∑ j, X j) = 1)
    (hpos : ∀ j, 0 < X j)
    (hlam : ∀ i b, (1:ℝ)/3 ≤ fraction X i b ∧ fraction X i b ≤ (2:ℝ)/3)
    (hE : ∀ x y, 0 ≤ E x y)
    (hcap : ∀ x y, cycAdj x y → E x y ≤ X x * X y)
    (hdefect : illegal E ≤ missing X E / 7) :
    ∃ a : C → ℝ, (∀ j, 0 ≤ a j ∧ a j ≤ 1) ∧
      (∑ j, a j * X j) = 1/2 ∧
      (∑ x, ∑ y, a x * a y * E x y) ≤ 1/25 := by
  have hcmp := class_mean_comparison_fortieth (fraction X) X E hlam
    (fraction_complement X hsum hpos) hE hcap
  have hideal := template_mean_le X hsum hpos
  have hmean : mean10 (classCost (fraction X) E) ≤ 1/25 := by
    linarith only [hcmp, hideal, hdefect]
  have hex : ∃ i b, classCost (fraction X) E i b ≤ 1/25 := by
    by_contra h
    push_neg at h
    unfold mean10 at hmean
    rw [sum_fin5] at hmean
    linarith only [hmean, h 0 false, h 0 true, h 1 false, h 1 true,
      h 2 false, h 2 true, h 3 false, h 3 true, h 4 false, h 4 true]
  obtain ⟨i,b,h⟩ := hex
  exact ⟨coeff (fraction X) i b, fun j => coeff_bounds _ (fun i b => ⟨(hlam i b).1, by linarith only [(hlam i b).2]⟩) i j b,
    half_mass X hpos i b, h⟩

end
end MathFleetC5Deletion

namespace MathFleetC5Deletion
open scoped BigOperators
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem charge_constant_one_fortieth
    (I D e L : ℝ)
    (he : e ≤ (1 : ℝ) / 40) (hL : 0 ≤ L)
    (hcharge : ((7 : ℝ) / 40) * I ≤ 2 * e * L)
    (hmissing : 2 * L ≤ D) :
    I ≤ D / 7 := by
  have hsmall : 2 * e * L ≤ L / 20 := by nlinarith
  nlinarith

section FortiethVertex
variable (R : V → V → Prop) [DecidableRel R]
variable (g : V → Fin 5) (w : V → ℝ)
variable (bad : V → Prop) [DecidablePred bad]

theorem ordered_illegal_le_missing_seventh
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (7 : ℝ) / 40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
    (∑ u : V, ∑ v : V,
      if R u v ∧ ¬ cycleAdj (g u) (g v) then w u * w v else 0) ≤
    (∑ u : V, ∑ v : V,
      if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0) / 7 := by
  classical
  let G : Finset V := Finset.univ.filter (fun z => ¬ bad z)
  let l : V → ℝ := missingGood R g G w
  let wB : V → ℝ := fun u => if bad u then w u else 0
  let K : V → V → Prop := fun u v => R u v ∧ ¬ cycleAdj (g u) (g v)
  let F : V → V → ℝ := fun u v =>
    if cycleAdj (g u) (g v) ∧ ¬ R u v then w u * w v else 0
  let e : ℝ := ∑ u : V, wB u
  let L : ℝ := ∑ u : V, wB u * l u
  let I : ℝ := ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
  let D : ℝ := ∑ u : V, ∑ v : V, F u v
  have hwB (u : V) : 0 ≤ wB u := by
    dsimp [wB]
    split_ifs <;> simp_all
  have hl (u : V) : 0 ≤ l u :=
    missingGood_nonneg R g G w (fun z hz => hw z) u
  have hLn : 0 ≤ L := by
    exact Finset.sum_nonneg (fun u hu => mul_nonneg (hwB u) (hl u))
  have hF (u v : V) : 0 ≤ F u v := by
    dsimp [F]
    split_ifs
    · exact mul_nonneg (hw u) (hw v)
    · exact le_rfl
  have hFs (u v : V) : F u v = F v u := by
    by_cases ha : cycleAdj (g u) (g v)
    · have ha' : cycleAdj (g v) (g u) := (cycleAdj_symm (g u) (g v)).mp ha
      by_cases hr : R u v
      · have hr' : R v u := (hsym u v).mp hr
        simp [F, ha, ha', hr, hr']
      · have hr' : ¬ R v u := fun h => hr ((hsym u v).mpr h)
        simp [F, ha, ha', hr, hr', mul_comm]
    · have ha' : ¬ cycleAdj (g v) (g u) :=
        fun h => ha ((cycleAdj_symm (g u) (g v)).mpr h)
      simp [F, ha, ha']
  have hL :
      L = ∑ u : V, ∑ v : V, if bad u ∧ ¬ bad v then F u v else 0 := by
    change (∑ u : V, wB u * l u) = _
    apply Finset.sum_congr rfl
    intro u hu
    dsimp [wB, l, missingGood, G]
    rw [Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hbu : bad u <;> by_cases hbV : bad v <;>
      by_cases ha : cycleAdj (g u) (g v) <;> by_cases hr : R u v <;>
      simp [F, hbu, hbV, ha, hr]
  have hmissing : 2 * L ≤ D := by
    have h := twice_cut_le_total F bad hF hFs
    rw [← hL] at h
    exact h
  have hI :
      (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) = I := by
    change (∑ u : V, ∑ v : V, if K u v then wB u * wB v else 0) =
      ∑ u : V, ∑ v : V, if K u v then w u * w v else 0
    apply Finset.sum_congr rfl
    intro u hu
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hk : K u v
    · have hbu : bad u := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inl h))
      have hbV : bad v := by
        by_contra h
        exact hk.2 (hlegal u v hk.1 (Or.inr h))
      simp only [hk, if_true, wB, hbu, hbV]
    · simp only [hk, if_false]
  have hc := finite_charge_bound Finset.univ wB l K ((7 : ℝ) / 40)
    (fun u hu => hwB u) (fun u hu => hl u)
    (fun u hu v hv h =>
      illegal_pair_charge R g G w (fun z hz => hw z)
        ((7 : ℝ) / 40) hy htri u v h.1 h.2)
  rw [hI] at hc
  have hc' : ((7 : ℝ) / 40) * I ≤ 2 * e * L := by
    simpa only [e, L] using hc
  have he' : e ≤ (1 : ℝ) / 40 := he
  change I ≤ D / 7
  exact charge_constant_one_fortieth I D e L he' hLn hc' hmissing

end FortiethVertex

theorem class_illegal_le_missing_seventh
    (R : V → V → Prop) [DecidableRel R] (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hy : ∀ j : Fin 5,
      (7 : ℝ) / 40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w j)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
    (∑ i : Fin 5, ∑ j : Fin 5,
      if ¬ cycleAdj i j then classEnergy R g w i j else 0) ≤
    (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
      classMass g w i * classMass g w j - classEnergy R g w i j else 0) / 7 := by
  rw [class_illegal_identity, class_missing_identity]
  exact ordered_illegal_le_missing_seventh R g w bad hw hsym htri hlegal hy he

theorem exists_half_of_deleted_c5_coloring_fortieth
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ i : Fin 5,
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i +
      goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w (i+2) ≤ 2/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ) / 40) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  classical
  let y : Fin 5 → ℝ :=
    goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w
  let z : Fin 5 → ℝ := classMass g (fun u => if bad u then w u else 0)
  let e : ℝ := ∑ u : V, if bad u then w u else 0
  let X : Fin 5 → ℝ := classMass g w
  let E : Fin 5 → Fin 5 → ℝ := classEnergy R g w
  have hsplit (i : Fin 5) : X i = y i + z i :=
    classMass_good_bad g w bad i
  have hsumX : (∑ i : Fin 5, X i) = 1 :=
    (classMass_sum g w).trans hwtotal
  have hsumz : (∑ i : Fin 5, z i) = e :=
    classMass_sum g (fun u => if bad u then w u else 0)
  have hsumy : (∑ i : Fin 5, y i) = 1-e := by
    have h : (∑ i : Fin 5, X i) =
        (∑ i : Fin 5, y i) + (∑ i : Fin 5, z i) := by
      simp_rw [hsplit]
      exact Finset.sum_add_distrib
    linarith only [h, hsumX, hsumz]
  have hz (i : Fin 5) : 0 ≤ z i := by
    apply classMass_nonneg
    intro u
    split_ifs <;> simp_all
  have hfb := fraction_bounds_fortieth X y z e hsplit hsumy hind hz hsumz he
  have hgood : ∀ i : Fin 5,
      (7 : ℝ)/40 ≤ goodClassMass g (Finset.univ.filter (fun z => ¬ bad z)) w i := by
    intro i
    have h := (good_mass_bounds y e hsumy hind i).1
    change (7:ℝ)/40 ≤ y i
    linarith only [h,he]
  have henergy := classEnergy_bounds R g w hw
  have hdefect : illegal E ≤ missing X E / 7 := by
    have h := class_illegal_le_missing_seventh R g w bad hw hsym htri hlegal hgood he
    change (∑ i : Fin 5, ∑ j : Fin 5,
        if ¬ cycleAdj i j then E i j else 0) ≤
      (∑ i : Fin 5, ∑ j : Fin 5, if cycleAdj i j then
        X i * X j - E i j else 0) / 7 at h
    have hie (i j : Fin 5) :
        (if ¬ cycleAdj i j then E i j else 0) =
          (if cycAdj i j then 0 else E i j) := by
      by_cases ha : cycleAdj i j
      · have ha' : cycAdj i j := ha
        simp [ha, ha']
      · have ha' : ¬ cycAdj i j := ha
        simp [ha, ha']
    simp_rw [hie] at h
    simpa only [illegal, missing, cycAdj, cycleAdj] using h
  obtain ⟨a, ha, hamass, hacost⟩ := exists_class_half_fortieth X E hsumX hfb.1 hfb.2
    (fun i j => (henergy i j).1)
    (fun i j hij => (henergy i j).2) hdefect
  refine ⟨fun u => w u * a (g u), ?_, ?_, ?_⟩
  · intro u
    constructor
    · exact mul_nonneg (hw u) (ha (g u)).1
    · calc
        w u * a (g u) ≤ w u * 1 :=
          mul_le_mul_of_nonneg_left (ha (g u)).2 (hw u)
        _ = w u := mul_one _
  · rw [← lift_class_mass g w a]
    exact hamass
  · rw [← lift_class_cost R g w a]
    exact hacost

theorem exists_half_of_deleted_c5_fortieth
    (R : V → V → Prop) [DecidableRel R]
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hsym : ∀ u v, R u v ↔ R v u)
    (htri : ∀ u v z : V, R u v → R u z → R v z → False)
    (hlegal : ∀ u v, R u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ R u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/40) :
    ∃ f : V → ℝ, (∀ u, 0 ≤ f u ∧ f u ≤ w u) ∧
      (∑ u : V, f u) = 1/2 ∧
      (∑ u : V, ∑ v : V, if R u v then f u * f v else 0) ≤ 1/25 := by
  apply exists_half_of_deleted_c5_coloring_fortieth R g w bad hw hwtotal hsym htri hlegal
  · exact goodClassMass_pair_le_two_fifths R g w bad hlegal hind
  · exact he

end MathFleetC5Deletion

namespace MathFleetC5Deletion
open scoped BigOperators

theorem deleted_c5_mask_fortieth {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hTF : ∀ x y z, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (g : V → Fin 5) (w : V → ℝ)
    (bad : V → Prop) [DecidablePred bad]
    (hw : ∀ u, 0 ≤ w u) (hwtotal : (∑ u : V, w u) = 1)
    (hlegal : ∀ u v, G.Adj u v → (¬ bad u ∨ ¬ bad v) →
      cycleAdj (g u) (g v))
    (hind : ∀ S : Finset V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ G.Adj u v) → (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (he : (∑ u : V, if bad u then w u else 0) ≤ (1 : ℝ)/40) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ u ∈ I, w u) ≤ 1/2 ∧
      1/2 - (∑ u ∈ I, w u) ≤ w j ∧
      25 * MathFleetFractionalRounding.Q G
        (fun u => if u ∈ I then w u else if u = j then
          1/2 - (∑ v ∈ I, w v) else 0) ≤ 1 := by
  classical
  obtain ⟨f, hf, hmass, hcost⟩ := exists_half_of_deleted_c5_fortieth G.Adj g w bad
    hw hwtotal (fun u v => ⟨fun h => h.symm, fun h => h.symm⟩)
    (fun u v z huv huz hvz => hTF u v z huv hvz huz)
    hlegal hind he
  obtain ⟨I, j, hj, hI, hp, hQ⟩ :=
    MathFleetFractionalRounding.half_to_mask G w f hf hmass
  refine ⟨I, j, hj, hI, hp, ?_⟩
  have hc : MathFleetFractionalRounding.Q G f ≤ (1 : ℝ)/25 := hcost
  nlinarith only [hc, hQ]

end MathFleetC5Deletion

namespace MathFleetCanonicalVega
open scoped BigOperators

def HasDeletedC5Collar (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  ∃ k : Fin 103,
    (∑ u : MathFleetVegaStructure.V,
      if u ∉ (MathFleetC5DeletionVega.collarColorings k).good then w u else 0) ≤ (1 : ℝ)/40

theorem deleted_c5_collar_mask
    (w : MathFleetVegaStructure.V → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hsum : (∑ u, w u) = 1)
    (hind : ∀ S : Finset MathFleetVegaStructure.V,
      (∀ u ∈ S, ∀ v ∈ S, ¬ MathFleetVegaStructure.adj u v) →
      (∑ u ∈ S, w u) ≤ (2 : ℝ)/5)
    (hcollar : HasDeletedC5Collar w) :
    ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
      (∑ u ∈ I, w u) ≤ 1/2 ∧
      1/2 - (∑ u ∈ I, w u) ≤ w j ∧
      25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1 := by
  classical
  obtain ⟨k, he⟩ := hcollar
  let c := MathFleetC5DeletionVega.collarColorings k
  have hlegal : ∀ u v : MathFleetVegaStructure.V,
      graph.Adj u v → (¬ (u ∉ c.good) ∨ ¬ (v ∉ c.good)) →
      MathFleetC5Deletion.cycleAdj (c.label u) (c.label v) := by
    intro u v hR hgood
    apply c.legal u v hR
    simpa only [not_not] using hgood
  obtain ⟨I, j, hj, hI, hp, hQ⟩ := MathFleetC5Deletion.deleted_c5_mask_fortieth
    graph MathFleetVegaStructure.adj_triangle_free c.label w
    (fun u => u ∉ c.good) hw hsum hlegal hind he
  exact ⟨I, j, hj, hI, hp, hQ⟩

theorem no_collar_mass_gt
    (w : MathFleetVegaStructure.V → ℝ) (h : ¬ HasDeletedC5Collar w)
    (k : Fin 103) :
    (1 : ℝ)/40 <
      (∑ u : MathFleetVegaStructure.V,
        if u ∉ (MathFleetC5DeletionVega.collarColorings k).good then w u else 0) := by
  exact lt_of_not_ge (fun he => h ⟨k, he⟩)

open scoped Classical

def RemainingC5Interior : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 1 / 5) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    (¬ ∃ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20) →
    (¬ FiveCapRegion w) →
    (¬ HasAnticompleteFill w) →
    (¬ HasMantelFill w) → (¬ HasCheapShorePair w) →
    (¬ HasDeletedC5Collar w) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1


theorem RemainingCutInterior_of_c5_interior
    (hr : RemainingC5Interior) : RemainingCutInterior := by
  classical
  unfold RemainingCutInterior
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight
    hfar hlit hbox hanti hmantel hshore
  by_cases hc : HasDeletedC5Collar w
  · obtain ⟨I,j,hj,hI,hp,hQ⟩ :=
      deleted_c5_collar_mask w hw hs (fun S hS => (hind S hS).le) hc
    refine ⟨I,j,hj,hI,hp,?_⟩
    change 25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1
    rwa [shift_mask_energy]
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight
      hfar hlit hbox hanti hmantel hshore hc

theorem H1_of_c5_interior (hr : RemainingC5Interior) : H1 :=
  H1_of_cut_interior (RemainingCutInterior_of_c5_interior hr)

end MathFleetCanonicalVega


namespace MathFleetCanonicalVega
open MathFleetVegaStructure

def HasExactMaskRegion (w : MathFleetVegaStructure.V → ℝ) : Prop :=
  (mass w exactCellMask ≤ 1/2 ∧
    1/2 - mass w exactCellMask ≤ w (R 5) ∧
    172/3875 ≤ w (L 3) ∧ 172/3875 ≤ w (L 4) ∧
    47/3875 ≤ w (L 5) ∧ 422/3875 ≤ w (R 0) ∧
    719/7750 ≤ w (R 2) ∧ w (R 2) ≤ 781/7750 ∧ 422/3875 ≤ w (R 3)) ∨
  (mass w fourAggregateMask ≤ 1/2 ∧
    1/2 - mass w fourAggregateMask ≤ w (L 7) ∧
    2/25 ≤ w (L 0)+w (L 1) ∧ 2/25 ≤ w (R 0) ∧
    3/25 ≤ w (R 2) ∧ 3/25 ≤ w (R 4)+w (R 7) ∧
    w (L 0)+w (L 1) ≤ w (R 2))

theorem exact_mask_region_sparse (w : MathFleetVegaStructure.V → ℝ)
    (h : HasExactMaskRegion w) :
    ∃ (I : Finset MathFleetVegaStructure.V) (j : MathFleetVegaStructure.V), j ∉ I ∧
      mass w I ≤ 1/2 ∧ 1/2 - mass w I ≤ w j ∧
      25 * MathFleetVegaStructure.Q (MathFleetVegaStructure.choose w I j) ≤ 1 := by
  rcases h with ⟨hI,hp,ha,hb,hc,hd,he,hE,hf⟩ | ⟨hI,hp,ha,hb,hc,hd,hac⟩
  · exact exactCell_sparse_mask w hI hp ha hb hc hd he hE hf
  · exact fourAggregate_sparse_mask w hI hp ha hb hc hd hac

open scoped Classical

def RemainingCertifiedInterior : Prop :=
  let V := Fin 8 ⊕ Fin 8
  let adj : V → V → Prop := fun x y =>
    match x, y with
    | Sum.inl p, Sum.inl q =>
      3 ≤ (q.val + 8 - p.val) % 8 ∧ (q.val + 8 - p.val) % 8 ≤ 5
    | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 3) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 3 ≤ p.val ∧ p.val < 6) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 6 ≤ p.val)
    | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
  let Q : (V → ℝ) → ℝ := fun f =>
    ∑ x, ∑ y, if adj x y then f x * f y else 0
  let choose : (V → ℝ) → Finset V → V → (V → ℝ) :=
    fun w I j z => if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0
  ∀ w : V → ℝ,
    (∀ z, 0 ≤ w z) → (∑ z, w z) = 1 →
    0 < w (Sum.inr 0) + w (Sum.inr 1) →
    0 < w (Sum.inr 3) + w (Sum.inr 4) →
    0 < w (Sum.inr 1) + w (Sum.inr 6) →
    0 < w (Sum.inr 4) + w (Sum.inr 7) →
    w (Sum.inr 0) + w (Sum.inr 2) + w (Sum.inr 4) + w (Sum.inr 7) ≤
      w (Sum.inr 1) + w (Sum.inr 3) + w (Sum.inr 5) + w (Sum.inr 6) →
    4 < 25 * Q w →
    (∀ I : Finset V, (∀ x ∈ I, ∀ y ∈ I, ¬ adj x y) → (∑ z ∈ I, w z) < 2 / 5) →
    (∀ (I : Finset V) (j : V), j ∉ I →
      (∑ z ∈ I, w z) ≤ 1 / 2 → 1 / 2 - (∑ z ∈ I, w z) ≤ w j →
      2 < 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z))) →
    ((∑ p : Fin 8, w (Sum.inl p)) ≤ 1 / 2) →
    (¬ ∀ v : V, MathFleetVegaStructure.degree w v ≤ 13601 / 40000) →
    (∀ v : V, w v < 1 / 5) →
    (∀ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) →
      2 / 5 < 13 * (∑ v ∈ MathFleetC5Incidence.bad graph.Adj c, w v) +
        6 * (∑ v ∈ MathFleetC5Incidence.extraTwins graph.Adj c, w v)) →
    (¬ ∃ c : Fin 5 → V, (∀ i j, graph.Adj (c i) (c j) ↔ MathFleetC5Incidence.cycAdj i j) ∧
      (∀ i, 9 / 50 ≤ w (c i)) ∧ (∑ v ∈ (MathFleetC5Incidence.literalSet c)ᶜ, w v) ≤ 1 / 20) →
    (¬ FiveCapRegion w) →
    (¬ HasAnticompleteFill w) →
    (¬ HasMantelFill w) → (¬ HasCheapShorePair w) →
    (¬ HasDeletedC5Collar w) → (¬ HasExactMaskRegion w) →
    ∃ (I : Finset V) (j : V), j ∉ I ∧
      (∑ z ∈ I, w z) ≤ 1 / 2 ∧ 1 / 2 - (∑ z ∈ I, w z) ≤ w j ∧
      25 * Q (choose w I j) ≤ 1


theorem RemainingC5Interior_of_certified_interior
    (hr : RemainingCertifiedInterior) : RemainingC5Interior := by
  classical
  unfold RemainingC5Interior
  dsimp only
  intro w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight
    hfar hlit hbox hanti hmantel hshore hcollar
  by_cases he : HasExactMaskRegion w
  · obtain ⟨I,j,hj,hI,hp,hQ⟩ := exact_mask_region_sparse w he
    refine ⟨I,j,hj,hI,hp,?_⟩
    change 25 * MathFleetVegaCap.Q (MathFleetVegaCap.choose w I j) ≤ 1
    rwa [shift_mask_energy]
  · exact hr w hw hs h01 h34 h16 h47 hb hdens hind hobs hcore hdeg hlight
      hfar hlit hbox hanti hmantel hshore hcollar he

theorem H1_of_certified_interior (hr : RemainingCertifiedInterior) : H1 :=
  H1_of_c5_interior (RemainingC5Interior_of_certified_interior hr)

end MathFleetCanonicalVega

/- Worker research proof: the remaining obligation is the certified interior. -/
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  change MathFleetCanonicalVega.H1
  apply MathFleetCanonicalVega.H1_of_certified_interior
  unfold MathFleetCanonicalVega.RemainingCertifiedInterior
  dsimp only
  intro w hw hsum h01 h34 h16 h47 hbal hdens hind hobs hcore hdeg hlight hfar hlit hbox hanti hmantel hshores hcollar hregions
  sorry
