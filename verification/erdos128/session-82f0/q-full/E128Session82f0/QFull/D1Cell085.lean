import E128Session82f0.QFull.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0.QFull

def take085_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take085_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take085_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take085_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take085_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take085_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take085_6 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell085 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ cut85 w)
    (_h39 : 0 ≤ (-(cut86 w)))
    (h40 : 0 ≤ cut87 w) : Good w := by
  have h0 : 0 ≤ w 0 := hw _
  have h1 : 0 ≤ w 1 := hw _
  have h2 : 0 ≤ w 2 := hw _
  have h3 : 0 ≤ w 3 := hw _
  have h4 : 0 ≤ w 4 := hw _
  have h5 : 0 ≤ w 5 := hw _
  have h6 : 0 ≤ w 6 := hw _
  have h7 : 0 ≤ w 7 := hw _
  have h8 : 0 ≤ w 8 := hw _
  have h9 : 0 ≤ w 9 := hw _
  have h10 : 0 ≤ w 10 := hw _
  have h11 : 0 ≤ w 11 := hw _
  have h12 : 0 ≤ w 12 := hw _
  have hm0 : 0 ≤ mass w := by unfold mass; positivity
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap0 : ∀ i, 0 ≤ take085_0 w i ∧ take085_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take085_0 w) = mass w / 2 := by
    norm_num [mass, take085_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut87 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap1 : ∀ i, 0 ≤ take085_1 w i ∧ take085_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take085_1 w) = mass w / 2 := by
    norm_num [mass, take085_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut87 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap2 : ∀ i, 0 ≤ take085_2 w i ∧ take085_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take085_2 w) = mass w / 2 := by
    norm_num [mass, take085_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut87 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap3 : ∀ i, 0 ≤ take085_3 w i ∧ take085_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take085_3 w) = mass w / 2 := by
    norm_num [mass, take085_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap4 : ∀ i, 0 ≤ take085_4 w i ∧ take085_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take085_4 w) = mass w / 2 := by
    norm_num [mass, take085_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut86 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut87 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap5 : ∀ i, 0 ≤ take085_5 w i ∧ take085_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take085_5 w) = mass w / 2 := by
    norm_num [mass, take085_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut85 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap6 : ∀ i, 0 ≤ take085_6 w i ∧ take085_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take085_6 w) = mass w / 2 := by
    norm_num [mass, take085_6] ; ring
  have square0 : 0 ≤ (33 / 100000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + w 3)) + ((-4) * (w 4) + ((-4) * (w 5) + w 6))) + ((6 * (w 7) + (w 8 + (-3) * (w 9))) + (4 * (w 10) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (9 / 100000 : ℝ) * (((((4 * (w 0) + (-3) * (w 1)) + ((-3) * (w 2) + (4 * (w 3) + (-4) * (w 4)))) + ((6 * (w 5) + ((-4) * (w 6) + 3 * (w 9))) + ((-2) * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (377 / 100000 : ℝ) * ((((w 0 + ((-(w 2)) + w 3)) + ((-(w 4)) + (w 5 + (-(w 6)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1 / 10000 : ℝ) * (((((w 0 + (4 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (6 * (w 7) + 8 * (w 8))) + (((-5) * (w 9) + (-(w 10))) + ((-5) * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (91 / 25000 : ℝ) * (((((w 1 + w 2) + ((-(w 4)) + (w 5 + (-(w 6))))) + ((2 * (w 7) + 3 * (w 8)) + ((-2) * (w 9) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (1 / 4000 : ℝ) * (((((w 0 + (w 1 + w 2)) + ((-5) * (w 3) + (w 4 + (-6) * (w 5)))) + ((4 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((-(w 9)) + (2 * (w 10) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((1583 / 50000 : ℝ) * (energy (take085_0 w)) + ((24549 / 100000 : ℝ) * (energy (take085_1 w)) + (87 / 10000 : ℝ) * (energy (take085_2 w)))) + (((517 / 20000 : ℝ) * (energy (take085_3 w)) + (1413 / 100000 : ℝ) * (energy (take085_4 w))) + ((20457 / 50000 : ℝ) * (energy (take085_5 w)) + (26503 / 100000 : ℝ) * (energy (take085_6 w))))) := by
    calc
      0 ≤ ((((((((2941 / 100000 : ℝ) * ((w 4) * (f2 w)) + (119 / 12500 : ℝ) * ((w 4) * (f8 w))) + ((4403 / 50000 : ℝ) * ((w 4) * (cut85 w)) + ((3141 / 100000 : ℝ) * ((w 5) * (cut85 w)) + (12643 / 100000 : ℝ) * ((w 10) * (cut84 w))))) + (((7279 / 25000 : ℝ) * ((w 12) * (cut85 w)) + (5937 / 25000 : ℝ) * ((f0 w) * (f2 w))) + ((163 / 1000 : ℝ) * ((f1 w) * (f2 w)) + ((4339 / 50000 : ℝ) * ((f1 w) * (f6 w)) + (11119 / 25000 : ℝ) * ((f1 w) * (f14 w)))))) + ((((4841 / 25000 : ℝ) * ((f1 w) * (f20 w)) + (3837 / 100000 : ℝ) * ((f1 w) * ((-(cut45 w))))) + ((17339 / 100000 : ℝ) * ((f2 w) * (f3 w)) + ((25229 / 100000 : ℝ) * ((f2 w) * (f4 w)) + (39301 / 100000 : ℝ) * ((f2 w) * (f6 w))))) + (((1081 / 100000 : ℝ) * ((f2 w) * (f7 w)) + ((3501 / 12500 : ℝ) * ((f2 w) * (f10 w)) + (37 / 3125 : ℝ) * ((f2 w) * (f15 w)))) + ((11581 / 50000 : ℝ) * ((f2 w) * (f16 w)) + ((1149 / 20000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (7249 / 50000 : ℝ) * ((f2 w) * (cut84 w))))))) + (((((1669 / 100000 : ℝ) * ((f3 w) * (f14 w)) + (461 / 100000 : ℝ) * ((f3 w) * ((-(cut45 w))))) + ((1653 / 50000 : ℝ) * ((f3 w) * (cut85 w)) + ((63 / 20000 : ℝ) * ((f4 w) * (f4 w)) + (5669 / 100000 : ℝ) * ((f4 w) * (f7 w))))) + (((5749 / 100000 : ℝ) * ((f4 w) * (f14 w)) + ((4011 / 20000 : ℝ) * ((f4 w) * (f19 w)) + (689 / 100000 : ℝ) * ((f4 w) * (f20 w)))) + ((1527 / 25000 : ℝ) * ((f4 w) * (cut85 w)) + ((23601 / 100000 : ℝ) * ((f5 w) * (f5 w)) + (8473 / 100000 : ℝ) * ((f5 w) * (f6 w)))))) + ((((1637 / 25000 : ℝ) * ((f5 w) * (f8 w)) + (32937 / 100000 : ℝ) * ((f5 w) * (f15 w))) + ((3599 / 100000 : ℝ) * ((f5 w) * (f19 w)) + ((10397 / 100000 : ℝ) * ((f6 w) * (f8 w)) + (5157 / 100000 : ℝ) * ((f6 w) * (f16 w))))) + (((169 / 100000 : ℝ) * ((f6 w) * (f18 w)) + ((401 / 25000 : ℝ) * ((f6 w) * (f19 w)) + (1901 / 10000 : ℝ) * ((f6 w) * (cut85 w)))) + ((637 / 6250 : ℝ) * ((f7 w) * (f14 w)) + ((20421 / 100000 : ℝ) * ((f7 w) * ((-(cut0 w)))) + (613 / 6250 : ℝ) * ((f7 w) * (cut85 w)))))))) + ((((((33117 / 100000 : ℝ) * ((f8 w) * (f14 w)) + (16839 / 50000 : ℝ) * ((f8 w) * (f15 w))) + ((1223 / 50000 : ℝ) * ((f8 w) * (f19 w)) + ((6767 / 100000 : ℝ) * ((f8 w) * (f20 w)) + (36271 / 100000 : ℝ) * ((f8 w) * ((-(cut45 w))))))) + (((587 / 6250 : ℝ) * ((f8 w) * (cut85 w)) + ((387 / 100000 : ℝ) * ((f9 w) * ((-(cut0 w)))) + (951 / 20000 : ℝ) * ((f9 w) * ((-(cut45 w)))))) + ((249 / 25000 : ℝ) * ((f9 w) * (cut84 w)) + ((687 / 5000 : ℝ) * ((f10 w) * (f10 w)) + (403 / 2000 : ℝ) * ((f10 w) * (f14 w)))))) + ((((4461 / 100000 : ℝ) * ((f10 w) * (f19 w)) + (11611 / 100000 : ℝ) * ((f10 w) * (cut85 w))) + ((6003 / 100000 : ℝ) * ((f10 w) * (cut87 w)) + ((1051 / 20000 : ℝ) * ((f14 w) * (cut87 w)) + (163 / 6250 : ℝ) * ((f15 w) * ((-(cut0 w))))))) + (((2291 / 25000 : ℝ) * ((f15 w) * (cut84 w)) + ((26413 / 100000 : ℝ) * ((f15 w) * (cut85 w)) + (517 / 25000 : ℝ) * ((f15 w) * (cut87 w)))) + ((8717 / 100000 : ℝ) * ((f16 w) * ((-(cut45 w)))) + ((11319 / 50000 : ℝ) * ((f18 w) * (f18 w)) + (997 / 100000 : ℝ) * ((f18 w) * (cut84 w))))))) + (((((2067 / 50000 : ℝ) * ((f19 w) * ((-(cut0 w)))) + (11799 / 100000 : ℝ) * ((f19 w) * ((-(cut45 w))))) + ((13109 / 100000 : ℝ) * ((f19 w) * (cut84 w)) + ((20483 / 100000 : ℝ) * ((f19 w) * (cut87 w)) + (94 / 3125 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((2117 / 100000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((1663 / 100000 : ℝ) * ((f20 w) * (cut84 w)) + (319 / 100000 : ℝ) * (((-(cut0 w))) * ((-(cut45 w)))))) + ((4681 / 20000 : ℝ) * (((-(cut45 w))) * ((-(cut76 w)))) + ((537 / 50000 : ℝ) * (((-(cut76 w))) * (cut85 w)) + (119 / 100000 : ℝ) * ((cut84 w) * (cut87 w)))))) + ((((6233 / 100000 : ℝ) * ((cut85 w) * (cut87 w)) + (809 / 25000 : ℝ) * ((cut87 w) * (cut87 w))) + ((33 / 100000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + w 3)) + ((-4) * (w 4) + ((-4) * (w 5) + w 6))) + ((6 * (w 7) + (w 8 + (-3) * (w 9))) + (4 * (w 10) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) + ((9 / 100000 : ℝ) * (((((4 * (w 0) + (-3) * (w 1)) + ((-3) * (w 2) + (4 * (w 3) + (-4) * (w 4)))) + ((6 * (w 5) + ((-4) * (w 6) + 3 * (w 9))) + ((-2) * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) + (377 / 100000 : ℝ) * ((((w 0 + ((-(w 2)) + w 3)) + ((-(w 4)) + (w 5 + (-(w 6)))))) ^ 2)))) + (((1 / 10000 : ℝ) * (((((w 0 + (4 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (6 * (w 7) + 8 * (w 8))) + (((-5) * (w 9) + (-(w 10))) + ((-5) * (w 11) + (-6) * (w 12)))))) ^ 2) + ((91 / 25000 : ℝ) * (((((w 1 + w 2) + ((-(w 4)) + (w 5 + (-(w 6))))) + ((2 * (w 7) + 3 * (w 8)) + ((-2) * (w 9) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) + (1 / 4000 : ℝ) * (((((w 0 + (w 1 + w 2)) + ((-5) * (w 3) + (w 4 + (-6) * (w 5)))) + ((4 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((-(w 9)) + (2 * (w 10) + (-(w 12))))))) ^ 2))) + ((973 / 3200000 : ℝ) * (w 0 * w 0) + ((87 / 320000 : ℝ) * (w 0 * w 1) + (427 / 1600000 : ℝ) * (w 0 * w 2)))))))) + (((((((909 / 1600000 : ℝ) * (w 0 * w 3) + (211 / 1600000 : ℝ) * (w 0 * w 4)) + ((879 / 1600000 : ℝ) * (w 0 * w 5) + ((323 / 1600000 : ℝ) * (w 0 * w 6) + (159 / 320000 : ℝ) * (w 0 * w 7)))) + (((673 / 1600000 : ℝ) * (w 0 * w 8) + ((683 / 1600000 : ℝ) * (w 0 * w 9) + (23 / 64000 : ℝ) * (w 0 * w 10))) + ((83 / 320000 : ℝ) * (w 0 * w 11) + ((427 / 1600000 : ℝ) * (w 0 * w 12) + (857 / 3200000 : ℝ) * (w 1 * w 1))))) + ((((157 / 320000 : ℝ) * (w 1 * w 2) + (387 / 1600000 : ℝ) * (w 1 * w 3)) + ((149 / 320000 : ℝ) * (w 1 * w 4) + ((389 / 1600000 : ℝ) * (w 1 * w 5) + (697 / 1600000 : ℝ) * (w 1 * w 6)))) + (((641 / 1600000 : ℝ) * (w 1 * w 7) + ((791 / 1600000 : ℝ) * (w 1 * w 8) + (401 / 1600000 : ℝ) * (w 1 * w 9))) + ((613 / 1600000 : ℝ) * (w 1 * w 10) + ((113 / 320000 : ℝ) * (w 1 * w 11) + (109 / 320000 : ℝ) * (w 1 * w 12)))))) + (((((777 / 3200000 : ℝ) * (w 2 * w 2) + (79 / 320000 : ℝ) * (w 2 * w 3)) + ((753 / 1600000 : ℝ) * (w 2 * w 4) + ((333 / 1600000 : ℝ) * (w 2 * w 5) + (753 / 1600000 : ℝ) * (w 2 * w 6)))) + (((633 / 1600000 : ℝ) * (w 2 * w 7) + ((687 / 1600000 : ℝ) * (w 2 * w 8) + (17 / 64000 : ℝ) * (w 2 * w 9))) + ((653 / 1600000 : ℝ) * (w 2 * w 10) + ((121 / 320000 : ℝ) * (w 2 * w 11) + (569 / 1600000 : ℝ) * (w 2 * w 12))))) + ((((749 / 3200000 : ℝ) * (w 3 * w 3) + (339 / 1600000 : ℝ) * (w 3 * w 4)) + ((799 / 1600000 : ℝ) * (w 3 * w 5) + ((451 / 1600000 : ℝ) * (w 3 * w 6) + (667 / 1600000 : ℝ) * (w 3 * w 7)))) + (((529 / 1600000 : ℝ) * (w 3 * w 8) + ((747 / 1600000 : ℝ) * (w 3 * w 9) + (559 / 1600000 : ℝ) * (w 3 * w 10))) + ((559 / 1600000 : ℝ) * (w 3 * w 11) + ((523 / 1600000 : ℝ) * (w 3 * w 12) + (197 / 640000 : ℝ) * (w 4 * w 4))))))) + ((((((357 / 1600000 : ℝ) * (w 4 * w 5) + (33 / 64000 : ℝ) * (w 4 * w 6)) + ((337 / 1600000 : ℝ) * (w 4 * w 7) + ((503 / 1600000 : ℝ) * (w 4 * w 8) + (109 / 320000 : ℝ) * (w 4 * w 9)))) + (((597 / 1600000 : ℝ) * (w 4 * w 10) + ((161 / 320000 : ℝ) * (w 4 * w 11) + (817 / 1600000 : ℝ) * (w 4 * w 12))) + ((1169 / 3200000 : ℝ) * (w 5 * w 5) + ((277 / 1600000 : ℝ) * (w 5 * w 6) + (573 / 1600000 : ℝ) * (w 5 * w 7))))) + ((((119 / 320000 : ℝ) * (w 5 * w 8) + (169 / 320000 : ℝ) * (w 5 * w 9)) + ((353 / 1600000 : ℝ) * (w 5 * w 10) + ((529 / 1600000 : ℝ) * (w 5 * w 11) + (493 / 1600000 : ℝ) * (w 5 * w 12)))) + (((793 / 3200000 : ℝ) * (w 6 * w 6) + ((529 / 1600000 : ℝ) * (w 6 * w 7) + (551 / 1600000 : ℝ) * (w 6 * w 8))) + ((449 / 1600000 : ℝ) * (w 6 * w 9) + ((29 / 64000 : ℝ) * (w 6 * w 10) + (677 / 1600000 : ℝ) * (w 6 * w 11)))))) + (((((141 / 320000 : ℝ) * (w 6 * w 12) + (1001 / 3200000 : ℝ) * (w 7 * w 7)) + ((943 / 1600000 : ℝ) * (w 7 * w 8) + ((297 / 1600000 : ℝ) * (w 7 * w 9) + (717 / 1600000 : ℝ) * (w 7 * w 10)))) + (((301 / 1600000 : ℝ) * (w 7 * w 11) + ((297 / 1600000 : ℝ) * (w 7 * w 12) + (917 / 3200000 : ℝ) * (w 8 * w 8))) + ((67 / 320000 : ℝ) * (w 8 * w 9) + ((579 / 1600000 : ℝ) * (w 8 * w 10) + (71 / 320000 : ℝ) * (w 8 * w 11))))) + ((((319 / 1600000 : ℝ) * (w 8 * w 12) + (969 / 3200000 : ℝ) * (w 9 * w 9)) + ((89 / 320000 : ℝ) * (w 9 * w 10) + ((153 / 320000 : ℝ) * (w 9 * w 11) + (761 / 1600000 : ℝ) * (w 9 * w 12)))) + (((753 / 3200000 : ℝ) * (w 10 * w 10) + ((577 / 1600000 : ℝ) * (w 10 * w 11) + (557 / 1600000 : ℝ) * (w 10 * w 12))) + ((157 / 640000 : ℝ) * (w 11 * w 11) + ((169 / 320000 : ℝ) * (w 11 * w 12) + (841 / 3200000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h10 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h38)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h27)) (mul_nonneg (by norm_num) (mul_nonneg h16 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h17)) (mul_nonneg (by norm_num) (mul_nonneg h17 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h18)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h38)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (mul_nonneg (by norm_num) (mul_nonneg h21 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h40)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (mul_nonneg (by norm_num) (mul_nonneg h28 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg square4 square5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87, take085_0, take085_1, take085_2, take085_3, take085_4, take085_5, take085_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take085_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take085_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take085_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take085_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take085_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take085_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take085_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell085
end E128Session82f0.QFull
