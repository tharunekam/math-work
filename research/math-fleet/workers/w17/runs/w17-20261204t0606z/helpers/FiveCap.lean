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
