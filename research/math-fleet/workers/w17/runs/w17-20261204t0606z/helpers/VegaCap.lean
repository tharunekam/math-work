import Mathlib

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
      · simpa [fill, hz, hzj] using hr
      · simp [fill, hz, hzj]
  have hfu : ∀ z, fill w S j r z ≤ upper S j M r z := by
    intro z
    by_cases hz : z ∈ S
    · simpa [fill, upper, hz] using hcap z
    · by_cases hzj : z = j <;> simp [fill, upper, hz, hzj]
  have hc : ∀ z, 0 ≤ w z - fill w S j r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, hz]
    · by_cases hzj : z = j
      · simpa [fill, hz, hzj] using sub_nonneg.mpr hj
      · simpa [fill, hz, hzj] using hw z
  have hcu : ∀ z, w z - fill w S j r z ≤ upperComplement S j M r z := by
    intro z
    by_cases hz : z ∈ S
    · simp [fill, upperComplement, hz]
    · by_cases hzj : z = j
      · simpa [fill, upperComplement, hz, hzj] using sub_le_sub_right (hcap j) r
      · simpa [fill, upperComplement, hz, hzj] using hcap z
  exact add_le_add (Q_mono _ _ hf hfu) (Q_mono _ _ hc hcu)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_I_5 (M r : ℝ) :
    Q (upper maskI (Sum.inr 5) M r) +
      Q (upperComplement maskI (Sum.inr 5) M r) =
        16 * M ^ 2 + 2 * M * r := by
  norm_num [Q, upper, upperComplement, maskI, adj,
    Fintype.sum_sum_type, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_I_7 (M r : ℝ) :
    Q (upper maskI (Sum.inr 7) M r) +
      Q (upperComplement maskI (Sum.inr 7) M r) =
        16 * M ^ 2 := by
  norm_num [Q, upper, upperComplement, maskI, adj,
    Fintype.sum_sum_type, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_J_3 (M r : ℝ) :
    Q (upper maskJ (Sum.inl 3) M r) +
      Q (upperComplement maskJ (Sum.inl 3) M r) =
        16 * M ^ 2 + 2 * M * r := by
  norm_num [Q, upper, upperComplement, maskJ, adj,
    Fintype.sum_sum_type, Fin.sum_univ_succ] <;> ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem upper_J_7 (M r : ℝ) :
    Q (upper maskJ (Sum.inl 7) M r) +
      Q (upperComplement maskJ (Sum.inl 7) M r) =
        16 * M ^ 2 + 2 * M * r := by
  norm_num [Q, upper, upperComplement, maskJ, adj,
    Fintype.sum_sum_type, Fin.sum_univ_succ] <;> ring

theorem small_cap_pair (w : V → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hsum : (∑ z, w z) = 1)
    (hcap : ∀ z, w z ≤ 1 / 15) :
    ∃ (S : Finset V) (j : V), j ∉ S ∧
      (∑ z ∈ S, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ S, w z) ≤ w j ∧
      25 * (Q (choose w S j) + Q (fun z => w z - choose w S j z)) < 2 := by
  have hcompl : maskIᶜ = maskJ := by decide
  have htotal := Finset.sum_compl_add_sum maskI w
  rw [hcompl, hsum] at htotal
  have hIcap : (∑ z ∈ maskI, w z) ≤ 8 / 15 := by
    calc
      _ ≤ ∑ z ∈ maskI, (1 : ℝ) / 15 :=
        Finset.sum_le_sum fun z _ => hcap z
      _ = 8 / 15 := by norm_num [maskI]
  have hJcap : (∑ z ∈ maskJ, w z) ≤ 8 / 15 := by
    calc
      _ ≤ ∑ z ∈ maskJ, (1 : ℝ) / 15 :=
        Finset.sum_le_sum fun z _ => hcap z
      _ = 8 / 15 := by norm_num [maskJ]
  have hpairI : (1 : ℝ) / 15 ≤ w (Sum.inr 5) + w (Sum.inr 7) := by
    have hs := hsum
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ] at hs
    linarith [
      hcap (Sum.inl 0), hcap (Sum.inl 1), hcap (Sum.inl 2), hcap (Sum.inl 3),
      hcap (Sum.inl 4), hcap (Sum.inl 5), hcap (Sum.inl 6), hcap (Sum.inl 7),
      hcap (Sum.inr 0), hcap (Sum.inr 1), hcap (Sum.inr 2), hcap (Sum.inr 3),
      hcap (Sum.inr 4), hcap (Sum.inr 6)]
  have hpairJ : (1 : ℝ) / 15 ≤ w (Sum.inl 3) + w (Sum.inl 7) := by
    have hs := hsum
    norm_num [Fintype.sum_sum_type, Fin.sum_univ_succ] at hs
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
    · refine ⟨maskI, Sum.inr 5, by norm_num [maskI], hm, hj, ?_⟩
      change 25 * (Q (fill w maskI (Sum.inr 5) r) +
        Q (fun z => w z - fill w maskI (Sum.inr 5) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskI (Sum.inr 5) r hr hj
      rw [upper_I_5] at he
      nlinarith
    · have hj7 : r ≤ w (Sum.inr 7) := by linarith
      refine ⟨maskI, Sum.inr 7, by norm_num [maskI], hm, hj7, ?_⟩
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
    · refine ⟨maskJ, Sum.inl 3, by norm_num [maskJ], hmJ, hj, ?_⟩
      change 25 * (Q (fill w maskJ (Sum.inl 3) r) +
        Q (fun z => w z - fill w maskJ (Sum.inl 3) r z)) < 2
      have he := pair_le_upper w (1 / 15) hw hcap maskJ (Sum.inl 3) r hr hj
      rw [upper_J_3] at he
      nlinarith
    · have hj7 : r ≤ w (Sum.inl 7) := by linarith
      refine ⟨maskJ, Sum.inl 7, by norm_num [maskJ], hmJ, hj7, ?_⟩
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
