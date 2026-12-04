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
