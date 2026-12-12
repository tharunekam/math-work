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

def take003_0 (w : W) : W := fun i => match i.val with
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

def take003_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take003_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take003_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take003_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take003_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take003_6 (w : W) : W := fun i => match i.val with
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

theorem cell003 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ cut3 w)
    (_h38 : 0 ≤ (-(cut4 w)))
    (h39 : 0 ≤ (-(cut5 w)))
    (h40 : 0 ≤ cut6 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap0 : ∀ i, 0 ≤ take003_0 w i ∧ take003_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take003_0 w) = mass w / 2 := by
    norm_num [mass, take003_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap1 : ∀ i, 0 ≤ take003_1 w i ∧ take003_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take003_1 w) = mass w / 2 := by
    norm_num [mass, take003_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap2 : ∀ i, 0 ≤ take003_2 w i ∧ take003_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take003_2 w) = mass w / 2 := by
    norm_num [mass, take003_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap3 : ∀ i, 0 ≤ take003_3 w i ∧ take003_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take003_3 w) = mass w / 2 := by
    norm_num [mass, take003_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap4 : ∀ i, 0 ≤ take003_4 w i ∧ take003_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take003_4 w) = mass w / 2 := by
    norm_num [mass, take003_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut5 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut6 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap5 : ∀ i, 0 ≤ take003_5 w i ∧ take003_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take003_5 w) = mass w / 2 := by
    norm_num [mass, take003_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap6 : ∀ i, 0 ≤ take003_6 w i ∧ take003_6 w i ≤ w i := by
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
  have mass6 : mass (take003_6 w) = mass w / 2 := by
    norm_num [mass, take003_6] ; ring
  have square0 : 0 ≤ (139 / 200000 : ℝ) * (((((6 * (w 0) + (-(w 1))) + ((-4) * (w 2) + ((-3) * (w 3) + 3 * (w 5)))) + ((7 * (w 7) + ((-7) * (w 8) + (-3) * (w 9))) + ((-8) * (w 10) + ((-2) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (213 / 1000000 : ℝ) * (((((5 * (w 0) + (w 1 + (-6) * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + 5 * (w 5)))) + ((w 6 + ((-5) * (w 7) + 3 * (w 8))) + ((8 * (w 9) + (-(w 10))) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (517 / 500000 : ℝ) * (((((w 0 + (-4) * (w 1)) + (3 * (w 2) + ((-2) * (w 3) + (-(w 4))))) + (((-3) * (w 5) + 3 * (w 6)) + ((-2) * (w 8) + (3 * (w 10) + 2 * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (4623 / 500000 : ℝ) * ((((w 1 + (-(w 2))) + (w 5 + ((-(w 6)) + (-(w 10)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((898 / 15625 : ℝ) * (energy (take003_0 w)) + ((45087 / 500000 : ℝ) * (energy (take003_1 w)) + (21817 / 500000 : ℝ) * (energy (take003_2 w)))) + (((270267 / 1000000 : ℝ) * (energy (take003_3 w)) + (3151 / 62500 : ℝ) * (energy (take003_4 w))) + ((136727 / 500000 : ℝ) * (energy (take003_5 w)) + (214583 / 1000000 : ℝ) * (energy (take003_6 w))))) := by
    calc
      0 ≤ ((((((((14187 / 125000 : ℝ) * ((w 1) * (f0 w)) + (37911 / 1000000 : ℝ) * ((w 1) * (f1 w))) + ((353481 / 1000000 : ℝ) * ((w 1) * (f2 w)) + ((198977 / 1000000 : ℝ) * ((w 1) * (f18 w)) + (303079 / 1000000 : ℝ) * ((w 1) * (f19 w))))) + (((136273 / 1000000 : ℝ) * ((w 4) * (f2 w)) + (6479 / 200000 : ℝ) * ((w 4) * (f12 w))) + ((87431 / 1000000 : ℝ) * ((w 4) * (f16 w)) + ((2079 / 62500 : ℝ) * ((w 4) * (f19 w)) + (31 / 2000 : ℝ) * ((w 4) * (f20 w)))))) + ((((93233 / 1000000 : ℝ) * ((w 4) * (cut0 w)) + (26913 / 1000000 : ℝ) * ((w 6) * (f5 w))) + ((73969 / 1000000 : ℝ) * ((w 6) * (f13 w)) + ((54753 / 1000000 : ℝ) * ((w 10) * (f17 w)) + (979 / 31250 : ℝ) * ((f0 w) * (f2 w))))) + (((66383 / 200000 : ℝ) * ((f0 w) * (f10 w)) + ((172487 / 1000000 : ℝ) * ((f0 w) * (f15 w)) + (12199 / 100000 : ℝ) * ((f0 w) * (f17 w)))) + ((169731 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + ((24137 / 500000 : ℝ) * ((f1 w) * (f2 w)) + (40489 / 250000 : ℝ) * ((f1 w) * (cut1 w))))))) + (((((160043 / 500000 : ℝ) * ((f2 w) * (f3 w)) + (4273 / 500000 : ℝ) * ((f2 w) * (f4 w))) + ((72347 / 1000000 : ℝ) * ((f2 w) * (f5 w)) + ((32297 / 1000000 : ℝ) * ((f2 w) * (f6 w)) + (44027 / 500000 : ℝ) * ((f2 w) * (f9 w))))) + (((4676 / 15625 : ℝ) * ((f2 w) * (f10 w)) + ((83441 / 1000000 : ℝ) * ((f2 w) * (cut1 w)) + (17657 / 50000 : ℝ) * ((f2 w) * ((-(cut5 w)))))) + ((78813 / 500000 : ℝ) * ((f3 w) * (cut1 w)) + ((101929 / 200000 : ℝ) * ((f4 w) * (f10 w)) + (174253 / 1000000 : ℝ) * ((f4 w) * (f12 w)))))) + ((((76313 / 1000000 : ℝ) * ((f4 w) * (f13 w)) + (121031 / 500000 : ℝ) * ((f4 w) * (f16 w))) + ((173757 / 1000000 : ℝ) * ((f4 w) * (f17 w)) + ((2319 / 50000 : ℝ) * ((f4 w) * (f18 w)) + (236783 / 1000000 : ℝ) * ((f4 w) * (f19 w))))) + (((1408 / 15625 : ℝ) * ((f4 w) * (f20 w)) + ((142403 / 1000000 : ℝ) * ((f4 w) * (cut0 w)) + (103517 / 200000 : ℝ) * ((f4 w) * (cut1 w)))) + ((21207 / 500000 : ℝ) * ((f6 w) * (f16 w)) + ((1747 / 100000 : ℝ) * ((f6 w) * (f17 w)) + (13319 / 200000 : ℝ) * ((f6 w) * (f19 w)))))))) + ((((((22403 / 500000 : ℝ) * ((f6 w) * (f20 w)) + (31907 / 1000000 : ℝ) * ((f6 w) * (cut0 w))) + ((47963 / 1000000 : ℝ) * ((f6 w) * (cut1 w)) + ((52527 / 1000000 : ℝ) * ((f7 w) * (f10 w)) + (16271 / 1000000 : ℝ) * ((f7 w) * (f13 w))))) + (((4307 / 100000 : ℝ) * ((f7 w) * (f18 w)) + ((11327 / 1000000 : ℝ) * ((f7 w) * (f19 w)) + (7273 / 200000 : ℝ) * ((f7 w) * (f20 w)))) + ((9733 / 500000 : ℝ) * ((f7 w) * (cut0 w)) + ((2693 / 12500 : ℝ) * ((f8 w) * (f10 w)) + (8657 / 250000 : ℝ) * ((f8 w) * (f13 w)))))) + ((((5099 / 1000000 : ℝ) * ((f8 w) * (f18 w)) + (4761 / 500000 : ℝ) * ((f8 w) * (f19 w))) + ((12967 / 500000 : ℝ) * ((f8 w) * (f20 w)) + ((136343 / 1000000 : ℝ) * ((f8 w) * (cut0 w)) + (21207 / 125000 : ℝ) * ((f8 w) * (cut1 w))))) + (((8473 / 62500 : ℝ) * ((f9 w) * (f10 w)) + ((107131 / 1000000 : ℝ) * ((f9 w) * (f20 w)) + (16711 / 1000000 : ℝ) * ((f9 w) * (cut0 w)))) + ((97121 / 1000000 : ℝ) * ((f9 w) * (cut1 w)) + ((190177 / 1000000 : ℝ) * ((f10 w) * (f12 w)) + (379 / 10000 : ℝ) * ((f10 w) * (f19 w))))))) + (((((8591 / 250000 : ℝ) * ((f12 w) * (f12 w)) + (9927 / 50000 : ℝ) * ((f12 w) * (f15 w))) + ((49 / 2000 : ℝ) * ((f12 w) * (f17 w)) + ((3253 / 500000 : ℝ) * ((f12 w) * (f20 w)) + (4567 / 40000 : ℝ) * ((f13 w) * (f17 w))))) + (((36717 / 500000 : ℝ) * ((f17 w) * (f17 w)) + ((10347 / 100000 : ℝ) * ((f17 w) * (cut1 w)) + (17331 / 500000 : ℝ) * ((f17 w) * ((-(cut5 w)))))) + ((146797 / 1000000 : ℝ) * ((f19 w) * ((-(cut5 w)))) + ((38813 / 500000 : ℝ) * ((f20 w) * ((-(cut5 w)))) + (359647 / 1000000 : ℝ) * ((cut0 w) * ((-(cut5 w)))))))) + ((((40957 / 1000000 : ℝ) * ((cut1 w) * (cut1 w)) + (36951 / 125000 : ℝ) * ((cut1 w) * (cut6 w))) + ((36119 / 500000 : ℝ) * ((cut3 w) * (cut3 w)) + ((139 / 200000 : ℝ) * (((((6 * (w 0) + (-(w 1))) + ((-4) * (w 2) + ((-3) * (w 3) + 3 * (w 5)))) + ((7 * (w 7) + ((-7) * (w 8) + (-3) * (w 9))) + ((-8) * (w 10) + ((-2) * (w 11) + 7 * (w 12)))))) ^ 2) + (213 / 1000000 : ℝ) * (((((5 * (w 0) + (w 1 + (-6) * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + 5 * (w 5)))) + ((w 6 + ((-5) * (w 7) + 3 * (w 8))) + ((8 * (w 9) + (-(w 10))) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2)))) + (((517 / 500000 : ℝ) * (((((w 0 + (-4) * (w 1)) + (3 * (w 2) + ((-2) * (w 3) + (-(w 4))))) + (((-3) * (w 5) + 3 * (w 6)) + ((-2) * (w 8) + (3 * (w 10) + 2 * (w 11)))))) ^ 2) + ((4623 / 500000 : ℝ) * ((((w 1 + (-(w 2))) + (w 5 + ((-(w 6)) + (-(w 10)))))) ^ 2) + (811 / 32000000 : ℝ) * (w 0 * w 0))) + ((1081 / 16000000 : ℝ) * (w 0 * w 1) + ((1017 / 16000000 : ℝ) * (w 0 * w 2) + (1103 / 16000000 : ℝ) * (w 0 * w 3)))))))) + (((((((219 / 3200000 : ℝ) * (w 0 * w 4) + (991 / 16000000 : ℝ) * (w 0 * w 5)) + ((939 / 16000000 : ℝ) * (w 0 * w 6) + ((667 / 16000000 : ℝ) * (w 0 * w 7) + (1297 / 16000000 : ℝ) * (w 0 * w 8)))) + (((1199 / 16000000 : ℝ) * (w 0 * w 9) + (1203 / 16000000 : ℝ) * (w 0 * w 10)) + ((907 / 16000000 : ℝ) * (w 0 * w 11) + ((709 / 16000000 : ℝ) * (w 0 * w 12) + (711 / 32000000 : ℝ) * (w 1 * w 1))))) + ((((1127 / 16000000 : ℝ) * (w 1 * w 2) + (169 / 3200000 : ℝ) * (w 1 * w 3)) + ((949 / 16000000 : ℝ) * (w 1 * w 4) + ((169 / 3200000 : ℝ) * (w 1 * w 5) + (1177 / 16000000 : ℝ) * (w 1 * w 6)))) + (((1017 / 16000000 : ℝ) * (w 1 * w 7) + ((831 / 16000000 : ℝ) * (w 1 * w 8) + (989 / 16000000 : ℝ) * (w 1 * w 9))) + ((1121 / 16000000 : ℝ) * (w 1 * w 10) + ((213 / 3200000 : ℝ) * (w 1 * w 11) + (1011 / 16000000 : ℝ) * (w 1 * w 12)))))) + (((((871 / 32000000 : ℝ) * (w 2 * w 2) + (1037 / 16000000 : ℝ) * (w 2 * w 3)) + ((901 / 16000000 : ℝ) * (w 2 * w 4) + ((1101 / 16000000 : ℝ) * (w 2 * w 5) + (841 / 16000000 : ℝ) * (w 2 * w 6)))) + (((1209 / 16000000 : ℝ) * (w 2 * w 7) + ((863 / 16000000 : ℝ) * (w 2 * w 8) + (797 / 16000000 : ℝ) * (w 2 * w 9))) + ((689 / 16000000 : ℝ) * (w 2 * w 10) + ((953 / 16000000 : ℝ) * (w 2 * w 11) + (1187 / 16000000 : ℝ) * (w 2 * w 12))))) + ((((851 / 32000000 : ℝ) * (w 3 * w 3) + (891 / 16000000 : ℝ) * (w 3 * w 4)) + ((183 / 3200000 : ℝ) * (w 3 * w 5) + ((1087 / 16000000 : ℝ) * (w 3 * w 6) + (227 / 3200000 : ℝ) * (w 3 * w 7)))) + (((789 / 16000000 : ℝ) * (w 3 * w 8) + ((899 / 16000000 : ℝ) * (w 3 * w 9) + (187 / 3200000 : ℝ) * (w 3 * w 10))) + ((1071 / 16000000 : ℝ) * (w 3 * w 11) + ((1113 / 16000000 : ℝ) * (w 3 * w 12) + (1091 / 32000000 : ℝ) * (w 4 * w 4))))))) + ((((((207 / 3200000 : ℝ) * (w 4 * w 5) + (413323 / 3200000 : ℝ) * (w 4 * w 6)) + ((887 / 16000000 : ℝ) * (w 4 * w 7) + ((1021 / 16000000 : ℝ) * (w 4 * w 8) + (1147 / 16000000 : ℝ) * (w 4 * w 9)))) + (((1007 / 16000000 : ℝ) * (w 4 * w 10) + ((887 / 16000000 : ℝ) * (w 4 * w 11) + (189 / 3200000 : ℝ) * (w 4 * w 12))) + ((851 / 32000000 : ℝ) * (w 5 * w 5) + ((1119 / 16000000 : ℝ) * (w 5 * w 6) + (163 / 3200000 : ℝ) * (w 5 * w 7))))) + ((((209 / 3200000 : ℝ) * (w 5 * w 8) + (1139 / 16000000 : ℝ) * (w 5 * w 9)) + ((1223 / 16000000 : ℝ) * (w 5 * w 10) + ((1023 / 16000000 : ℝ) * (w 5 * w 11) + (33 / 640000 : ℝ) * (w 5 * w 12)))) + (((843 / 32000000 : ℝ) * (w 6 * w 6) + ((191 / 3200000 : ℝ) * (w 6 * w 7) + (1073 / 16000000 : ℝ) * (w 6 * w 8))) + ((991 / 16000000 : ℝ) * (w 6 * w 9) + ((851 / 16000000 : ℝ) * (w 6 * w 10) + (859 / 16000000 : ℝ) * (w 6 * w 11)))))) + (((((981 / 16000000 : ℝ) * (w 6 * w 12) + (779 / 32000000 : ℝ) * (w 7 * w 7)) + ((1217 / 16000000 : ℝ) * (w 7 * w 8) + ((1007 / 16000000 : ℝ) * (w 7 * w 9) + (1331 / 16000000 : ℝ) * (w 7 * w 10)))) + (((1163 / 16000000 : ℝ) * (w 7 * w 11) + ((29 / 640000 : ℝ) * (w 7 * w 12) + (663 / 32000000 : ℝ) * (w 8 * w 8))) + ((901 / 16000000 : ℝ) * (w 8 * w 9) + ((149 / 3200000 : ℝ) * (w 8 * w 10) + (897 / 16000000 : ℝ) * (w 8 * w 11))))) + ((((1259 / 16000000 : ℝ) * (w 8 * w 12) + (43 / 1280000 : ℝ) * (w 9 * w 9)) + ((839 / 16000000 : ℝ) * (w 9 * w 10) + ((783 / 16000000 : ℝ) * (w 9 * w 11) + (1081 / 16000000 : ℝ) * (w 9 * w 12)))) + (((19 / 1280000 : ℝ) * (w 10 * w 10) + ((167 / 3200000 : ℝ) * (w 10 * w 11) + (1309 / 16000000 : ℝ) * (w 10 * w 12))) + ((207 / 6400000 : ℝ) * (w 11 * w 11) + ((9 / 128000 : ℝ) * (w 11 * w 12) + (703 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h13)) (mul_nonneg (by norm_num) (mul_nonneg h1 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h31)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (mul_nonneg (by norm_num) (mul_nonneg h4 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h28)) (mul_nonneg (by norm_num) (mul_nonneg h13 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h31)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h30 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg square0 square1))) (add_nonneg (add_nonneg square2 (add_nonneg square3 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, take003_0, take003_1, take003_2, take003_3, take003_4, take003_5, take003_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take003_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take003_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take003_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take003_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take003_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take003_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take003_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell003
end E128Session82f0.QFull
