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
