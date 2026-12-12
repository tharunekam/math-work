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

def take030_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take030_1 (w : W) : W := fun i => match i.val with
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

def take030_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take030_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take030_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take030_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take030_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell030 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ cut30 w)
    (h39 : 0 ≤ (-(cut31 w)))
    (h40 : 0 ≤ cut32 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + (f19 w + ((-(cut1 w)) + cut30 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap0 : ∀ i, 0 ≤ take030_0 w i ∧ take030_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take030_0 w) = mass w / 2 := by
    norm_num [mass, take030_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap1 : ∀ i, 0 ≤ take030_1 w i ∧ take030_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take030_1 w) = mass w / 2 := by
    norm_num [mass, take030_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi2 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap2 : ∀ i, 0 ≤ take030_2 w i ∧ take030_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take030_2 w) = mass w / 2 := by
    norm_num [mass, take030_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi3 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap3 : ∀ i, 0 ≤ take030_3 w i ∧ take030_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take030_3 w) = mass w / 2 := by
    norm_num [mass, take030_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f10 w))) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * ((-(cut13 w))) + (-(cut31 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut30 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap4 : ∀ i, 0 ≤ take030_4 w i ∧ take030_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take030_4 w) = mass w / 2 := by
    norm_num [mass, take030_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi5 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap5 : ∀ i, 0 ≤ take030_5 w i ∧ take030_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take030_5 w) = mass w / 2 := by
    norm_num [mass, take030_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap6 : ∀ i, 0 ≤ take030_6 w i ∧ take030_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take030_6 w) = mass w / 2 := by
    norm_num [mass, take030_6] ; ring
  have square0 : 0 ≤ (1 / 625 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-3) * (w 3) + w 4))) + (((-2) * (w 5) + 3 * (w 6)) + ((-2) * (w 8) + (2 * (w 10) + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1 / 1250 : ℝ) * (((((2 * (w 0) + (-2) * (w 1)) + (4 * (w 2) + ((-4) * (w 3) + w 4))) + (((-3) * (w 5) + 4 * (w 6)) + ((-3) * (w 8) + (3 * (w 10) + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((451 / 5000 : ℝ) * (energy (take030_0 w)) + ((1247 / 10000 : ℝ) * (energy (take030_1 w)) + (2743 / 10000 : ℝ) * (energy (take030_2 w)))) + (((49 / 2500 : ℝ) * (energy (take030_3 w)) + (1717 / 5000 : ℝ) * (energy (take030_4 w))) + ((453 / 5000 : ℝ) * (energy (take030_5 w)) + (143 / 2500 : ℝ) * (energy (take030_6 w))))) := by
    calc
      0 ≤ ((((((((103 / 5000 : ℝ) * ((w 0) * (f8 w)) + (33 / 5000 : ℝ) * ((w 1) * (f1 w))) + ((237 / 2500 : ℝ) * ((w 1) * (f19 w)) + ((763 / 2500 : ℝ) * ((w 2) * (f6 w)) + (49 / 2000 : ℝ) * ((w 3) * (f1 w))))) + (((281 / 10000 : ℝ) * ((w 4) * (f3 w)) + (113 / 1250 : ℝ) * ((w 4) * (cut30 w))) + ((477 / 2500 : ℝ) * ((w 4) * (cut32 w)) + ((93 / 1250 : ℝ) * ((w 5) * (cut30 w)) + (1839 / 10000 : ℝ) * ((w 6) * (f1 w)))))) + ((((393 / 2500 : ℝ) * ((w 6) * (f10 w)) + (83 / 1250 : ℝ) * ((w 7) * (f6 w))) + ((791 / 10000 : ℝ) * ((w 10) * (f19 w)) + ((23 / 2000 : ℝ) * ((w 12) * (cut30 w)) + (149 / 10000 : ℝ) * ((f1 w) * (f2 w))))) + (((257 / 10000 : ℝ) * ((f1 w) * (f6 w)) + ((27 / 10000 : ℝ) * ((f1 w) * (f16 w)) + (143 / 1000 : ℝ) * ((f1 w) * (f20 w)))) + ((473 / 2000 : ℝ) * ((f1 w) * (cut30 w)) + ((419 / 2500 : ℝ) * ((f1 w) * (cut32 w)) + (268 / 625 : ℝ) * ((f2 w) * (f2 w))))))) + (((((583 / 5000 : ℝ) * ((f2 w) * (f6 w)) + (21 / 100 : ℝ) * ((f2 w) * (f10 w))) + ((5433 / 10000 : ℝ) * ((f2 w) * (f18 w)) + ((1821 / 5000 : ℝ) * ((f2 w) * (f19 w)) + (183 / 1250 : ℝ) * ((f2 w) * (f20 w))))) + (((1269 / 2500 : ℝ) * ((f2 w) * ((-(cut13 w)))) + ((771 / 2500 : ℝ) * ((f2 w) * (cut30 w)) + (3217 / 10000 : ℝ) * ((f3 w) * (f6 w)))) + ((63 / 5000 : ℝ) * ((f3 w) * (f13 w)) + ((347 / 1000 : ℝ) * ((f3 w) * (cut30 w)) + (1591 / 10000 : ℝ) * ((f4 w) * (f17 w)))))) + ((((499 / 10000 : ℝ) * ((f4 w) * ((-(cut1 w)))) + (51 / 250 : ℝ) * ((f5 w) * (f18 w))) + ((717 / 2500 : ℝ) * ((f5 w) * (f19 w)) + ((67 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (6 / 25 : ℝ) * ((f5 w) * (cut30 w))))) + (((27 / 400 : ℝ) * ((f5 w) * (cut32 w)) + ((1973 / 10000 : ℝ) * ((f6 w) * (f9 w)) + (607 / 1250 : ℝ) * ((f6 w) * (f10 w)))) + ((393 / 10000 : ℝ) * ((f6 w) * (f12 w)) + ((2743 / 10000 : ℝ) * ((f6 w) * (f19 w)) + (83 / 1000 : ℝ) * ((f6 w) * (f20 w)))))))) + ((((((1 / 5 : ℝ) * ((f6 w) * (cut0 w)) + (167 / 625 : ℝ) * ((f6 w) * ((-(cut13 w))))) + ((1191 / 10000 : ℝ) * ((f8 w) * (f20 w)) + ((2057 / 10000 : ℝ) * ((f8 w) * (cut30 w)) + (307 / 2000 : ℝ) * ((f8 w) * (cut32 w))))) + (((67 / 10000 : ℝ) * ((f9 w) * (f20 w)) + ((1127 / 5000 : ℝ) * ((f10 w) * (f17 w)) + (3063 / 10000 : ℝ) * ((f10 w) * (cut0 w)))) + ((2597 / 10000 : ℝ) * ((f10 w) * (cut30 w)) + ((4881 / 10000 : ℝ) * ((f10 w) * (cut32 w)) + (1081 / 10000 : ℝ) * ((f13 w) * (f19 w)))))) + ((((63 / 1000 : ℝ) * ((f13 w) * ((-(cut1 w)))) + (59 / 5000 : ℝ) * ((f14 w) * ((-(cut13 w))))) + ((199 / 5000 : ℝ) * ((f15 w) * (cut0 w)) + ((13 / 80 : ℝ) * ((f16 w) * (f19 w)) + (569 / 2000 : ℝ) * ((f17 w) * (f19 w))))) + (((23 / 80 : ℝ) * ((f17 w) * ((-(cut13 w)))) + ((961 / 5000 : ℝ) * ((f17 w) * ((-(cut31 w)))) + (61 / 2500 : ℝ) * ((f18 w) * (f18 w)))) + ((87 / 2000 : ℝ) * ((f18 w) * (f20 w)) + ((1133 / 5000 : ℝ) * ((f18 w) * (cut0 w)) + (567 / 10000 : ℝ) * ((f19 w) * (f19 w))))))) + (((((497 / 5000 : ℝ) * ((f19 w) * (f20 w)) + (301 / 2000 : ℝ) * ((f19 w) * ((-(cut13 w))))) + ((1633 / 10000 : ℝ) * ((f19 w) * (cut30 w)) + ((1931 / 10000 : ℝ) * ((f19 w) * (cut32 w)) + (1117 / 10000 : ℝ) * ((f20 w) * ((-(cut1 w))))))) + (((7 / 2000 : ℝ) * ((f20 w) * ((-(cut13 w)))) + ((223 / 2500 : ℝ) * ((f20 w) * ((-(cut31 w)))) + (837 / 10000 : ℝ) * ((cut0 w) * (cut0 w)))) + ((921 / 5000 : ℝ) * ((cut0 w) * ((-(cut13 w)))) + ((4133 / 10000 : ℝ) * ((cut0 w) * ((-(cut31 w)))) + (1511 / 10000 : ℝ) * ((cut0 w) * (cut32 w)))))) + ((((241 / 5000 : ℝ) * (((-(cut1 w))) * ((-(cut1 w)))) + (273 / 10000 : ℝ) * (((-(cut1 w))) * (cut32 w))) + ((129 / 5000 : ℝ) * (((-(cut13 w))) * (cut32 w)) + ((3321 / 10000 : ℝ) * ((cut30 w) * ((-(cut31 w)))) + (1279 / 10000 : ℝ) * (((-(cut31 w))) * (cut32 w))))) + (((1 / 625 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-3) * (w 3) + w 4))) + (((-2) * (w 5) + 3 * (w 6)) + ((-2) * (w 8) + (2 * (w 10) + (-(w 11))))))) ^ 2) + ((1 / 1250 : ℝ) * (((((2 * (w 0) + (-2) * (w 1)) + (4 * (w 2) + ((-4) * (w 3) + w 4))) + (((-3) * (w 5) + 4 * (w 6)) + ((-3) * (w 8) + (3 * (w 10) + (-(w 11))))))) ^ 2) + (231 / 640000 : ℝ) * (w 0 * w 0))) + ((199 / 320000 : ℝ) * (w 0 * w 1) + ((223 / 320000 : ℝ) * (w 0 * w 2) + (187 / 320000 : ℝ) * (w 0 * w 3)))))))) + (((((((223 / 320000 : ℝ) * (w 0 * w 4) + (179 / 320000 : ℝ) * (w 0 * w 5)) + ((167 / 320000 : ℝ) * (w 0 * w 6) + ((203 / 320000 : ℝ) * (w 0 * w 7) + (179 / 320000 : ℝ) * (w 0 * w 8)))) + (((211 / 320000 : ℝ) * (w 0 * w 9) + (179 / 320000 : ℝ) * (w 0 * w 10)) + ((203 / 320000 : ℝ) * (w 0 * w 11) + ((23 / 64000 : ℝ) * (w 0 * w 12) + (167 / 640000 : ℝ) * (w 1 * w 1))))) + ((((51 / 64000 : ℝ) * (w 1 * w 2) + (31 / 64000 : ℝ) * (w 1 * w 3)) + ((223 / 320000 : ℝ) * (w 1 * w 4) + ((23 / 64000 : ℝ) * (w 1 * w 5) + (199 / 320000 : ℝ) * (w 1 * w 6)))) + (((47 / 64000 : ℝ) * (w 1 * w 7) + ((23 / 64000 : ℝ) * (w 1 * w 8) + (243 / 320000 : ℝ) * (w 1 * w 9))) + ((211 / 320000 : ℝ) * (w 1 * w 10) + ((203 / 320000 : ℝ) * (w 1 * w 11) + (23 / 64000 : ℝ) * (w 1 * w 12)))))) + (((((43 / 128000 : ℝ) * (w 2 * w 2) + (179 / 320000 : ℝ) * (w 2 * w 3)) + ((183 / 320000 : ℝ) * (w 2 * w 4) + ((171 / 320000 : ℝ) * (w 2 * w 5) + (159 / 320000 : ℝ) * (w 2 * w 6)))) + (((39 / 64000 : ℝ) * (w 2 * w 7) + ((47 / 64000 : ℝ) * (w 2 * w 8) + (47 / 64000 : ℝ) * (w 2 * w 9))) + ((171 / 320000 : ℝ) * (w 2 * w 10) + ((39 / 64000 : ℝ) * (w 2 * w 11) + (171 / 320000 : ℝ) * (w 2 * w 12))))) + ((((79 / 640000 : ℝ) * (w 3 * w 3) + (147 / 320000 : ℝ) * (w 3 * w 4)) + ((199 / 320000 : ℝ) * (w 3 * w 5) + ((251 / 320000 : ℝ) * (w 3 * w 6) + (223 / 320000 : ℝ) * (w 3 * w 7)))) + (((199 / 320000 : ℝ) * (w 3 * w 8) + ((199 / 320000 : ℝ) * (w 3 * w 9) + (231 / 320000 : ℝ) * (w 3 * w 10))) + ((51 / 64000 : ℝ) * (w 3 * w 11) + ((199 / 320000 : ℝ) * (w 3 * w 12) + (151 / 640000 : ℝ) * (w 4 * w 4))))))) + ((((((47 / 64000 : ℝ) * (w 4 * w 5) + (17247 / 320000 : ℝ) * (w 4 * w 6)) + ((39 / 64000 : ℝ) * (w 4 * w 7) + ((47 / 64000 : ℝ) * (w 4 * w 8) + (203 / 320000 : ℝ) * (w 4 * w 9)))) + (((171 / 320000 : ℝ) * (w 4 * w 10) + ((227 / 320000 : ℝ) * (w 4 * w 11) + (203 / 320000 : ℝ) * (w 4 * w 12))) + ((191 / 640000 : ℝ) * (w 5 * w 5) + ((243 / 320000 : ℝ) * (w 5 * w 6) + (247 / 320000 : ℝ) * (w 5 * w 7))))) + ((((159 / 320000 : ℝ) * (w 5 * w 8) + (159 / 320000 : ℝ) * (w 5 * w 9)) + ((51 / 64000 : ℝ) * (w 5 * w 10) + ((183 / 320000 : ℝ) * (w 5 * w 11) + (191 / 320000 : ℝ) * (w 5 * w 12)))) + (((167 / 640000 : ℝ) * (w 6 * w 6) + ((47 / 64000 : ℝ) * (w 6 * w 7) + (179 / 320000 : ℝ) * (w 6 * w 8))) + ((179 / 320000 : ℝ) * (w 6 * w 9) + ((179 / 320000 : ℝ) * (w 6 * w 10) + (139 / 320000 : ℝ) * (w 6 * w 11)))))) + (((((179 / 320000 : ℝ) * (w 6 * w 12) + (111 / 640000 : ℝ) * (w 7 * w 7)) + ((247 / 320000 : ℝ) * (w 7 * w 8) + ((151 / 320000 : ℝ) * (w 7 * w 9) + (43 / 64000 : ℝ) * (w 7 * w 10)))) + (((143 / 320000 : ℝ) * (w 7 * w 11) + ((247 / 320000 : ℝ) * (w 7 * w 12) + (127 / 640000 : ℝ) * (w 8 * w 8))) + ((191 / 320000 : ℝ) * (w 8 * w 9) + ((223 / 320000 : ℝ) * (w 8 * w 10) + (183 / 320000 : ℝ) * (w 8 * w 11))))) + ((((159 / 320000 : ℝ) * (w 8 * w 12) + (191 / 640000 : ℝ) * (w 9 * w 9)) + ((191 / 320000 : ℝ) * (w 9 * w 10) + ((183 / 320000 : ℝ) * (w 9 * w 11) + (223 / 320000 : ℝ) * (w 9 * w 12)))) + (((191 / 640000 : ℝ) * (w 10 * w 10) + ((183 / 320000 : ℝ) * (w 10 * w 11) + (223 / 320000 : ℝ) * (w 10 * w 12))) + ((7 / 25600 : ℝ) * (w 11 * w 11) + ((43 / 64000 : ℝ) * (w 11 * w 12) + (191 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h1 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h19)) (mul_nonneg (by norm_num) (mul_nonneg h3 h14))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (mul_nonneg (by norm_num) (mul_nonneg h4 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h7 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h29)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h16 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (mul_nonneg (by norm_num) (mul_nonneg h17 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h38)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h39)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40))))) (add_nonneg (add_nonneg square0 (add_nonneg square1 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32, take030_0, take030_1, take030_2, take030_3, take030_4, take030_5, take030_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take030_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take030_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take030_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take030_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take030_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take030_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take030_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell030
end E128Session82f0.QFull
