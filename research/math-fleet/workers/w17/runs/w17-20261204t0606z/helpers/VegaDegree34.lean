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
  have habsr : |p 0 - p 5| ≤ (1 : ℝ) / 5 := abs_le.mpr ⟨hrmin, hrmax⟩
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
