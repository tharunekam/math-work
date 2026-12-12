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

def take055_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take055_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))

def take055_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take055_3 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take055_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take055_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take055_6 (w : W) : W := fun i => match i.val with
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

def take055_7 (w : W) : W := fun i => match i.val with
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

def take055_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell055 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (_h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ (-(cut51 w)))
    (_h42 : 0 ≤ (-(cut56 w)))
    (h43 : 0 ≤ (-(cut57 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut57 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi0 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f16 w))) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * (cut45 w) + cut46 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap0 : ∀ i, 0 ≤ take055_0 w i ∧ take055_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take055_0 w) = mass w / 2 := by
    norm_num [mass, take055_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + ((-(cut48 w)) + cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap1 : ∀ i, 0 ≤ take055_1 w i ∧ take055_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take055_1 w) = mass w / 2 := by
    norm_num [mass, take055_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap2 : ∀ i, 0 ≤ take055_2 w i ∧ take055_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take055_2 w) = mass w / 2 := by
    norm_num [mass, take055_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((-(cut0 w)) + cut45 w) + ((-(cut48 w)) + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap3 : ∀ i, 0 ≤ take055_3 w i ∧ take055_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take055_3 w) = mass w / 2 := by
    norm_num [mass, take055_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut50 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap4 : ∀ i, 0 ≤ take055_4 w i ∧ take055_4 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take055_4 w) = mass w / 2 := by
    norm_num [mass, take055_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut51 w)) + (w 2 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap5 : ∀ i, 0 ≤ take055_5 w i ∧ take055_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take055_5 w) = mass w / 2 := by
    norm_num [mass, take055_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f13 w + f17 w)) + (f19 w + (cut45 w + (-(cut57 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap6 : ∀ i, 0 ≤ take055_6 w i ∧ take055_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take055_6 w) = mass w / 2 := by
    norm_num [mass, take055_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap7 : ∀ i, 0 ≤ take055_7 w i ∧ take055_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take055_7 w) = mass w / 2 := by
    norm_num [mass, take055_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (2 * (f17 w) + (cut45 w + (-(cut51 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have hi8 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut57 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57] ; ring
  have cap8 : ∀ i, 0 ≤ take055_8 w i ∧ take055_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take055_8 w) = mass w / 2 := by
    norm_num [mass, take055_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((87 / 1000 : ℝ) * (energy (take055_0 w)) + (273 / 10000 : ℝ) * (energy (take055_1 w))) + ((249 / 10000 : ℝ) * (energy (take055_2 w)) + (709 / 10000 : ℝ) * (energy (take055_3 w)))) + (((39 / 1000 : ℝ) * (energy (take055_4 w)) + (2223 / 10000 : ℝ) * (energy (take055_5 w))) + ((1611 / 10000 : ℝ) * (energy (take055_6 w)) + ((1493 / 5000 : ℝ) * (energy (take055_7 w)) + (689 / 10000 : ℝ) * (energy (take055_8 w)))))) := by
    calc
      0 ≤ ((((((((279 / 2000 : ℝ) * ((w 1) * (cut45 w)) + (731 / 2000 : ℝ) * ((w 2) * (f2 w))) + ((1381 / 5000 : ℝ) * ((w 2) * (f9 w)) + ((4917 / 5000 : ℝ) * ((w 2) * (f17 w)) + (118 / 625 : ℝ) * ((w 2) * (f19 w))))) + (((23 / 1250 : ℝ) * ((w 2) * ((-(cut0 w)))) + (1833 / 10000 : ℝ) * ((w 2) * ((-(cut57 w))))) + ((3527 / 10000 : ℝ) * ((w 4) * (f2 w)) + ((409 / 2500 : ℝ) * ((w 4) * (f7 w)) + (67 / 2000 : ℝ) * ((w 4) * (f13 w)))))) + ((((2429 / 10000 : ℝ) * ((w 4) * (cut45 w)) + (883 / 10000 : ℝ) * ((w 5) * ((-(cut57 w))))) + ((39 / 100 : ℝ) * ((w 8) * (f2 w)) + ((34 / 625 : ℝ) * ((w 10) * (f13 w)) + (118 / 625 : ℝ) * ((w 10) * (f15 w))))) + (((827 / 5000 : ℝ) * ((w 10) * (f20 w)) + ((111 / 2500 : ℝ) * ((w 10) * (cut45 w)) + (843 / 10000 : ℝ) * ((w 10) * (cut46 w)))) + ((66 / 625 : ℝ) * ((w 10) * ((-(cut48 w)))) + ((941 / 10000 : ℝ) * ((w 10) * ((-(cut51 w)))) + (1339 / 10000 : ℝ) * ((f1 w) * (f2 w))))))) + (((((1391 / 5000 : ℝ) * ((f2 w) * (f2 w)) + (67 / 1000 : ℝ) * ((f2 w) * (f3 w))) + ((41 / 5000 : ℝ) * ((f2 w) * (f4 w)) + ((124 / 625 : ℝ) * ((f2 w) * (f7 w)) + (683 / 10000 : ℝ) * ((f2 w) * (f8 w))))) + (((1053 / 5000 : ℝ) * ((f2 w) * (f19 w)) + (39 / 2000 : ℝ) * ((f2 w) * (f20 w))) + ((122 / 625 : ℝ) * ((f2 w) * (cut50 w)) + ((1039 / 2500 : ℝ) * ((f4 w) * (f19 w)) + (121 / 2500 : ℝ) * ((f4 w) * (f20 w)))))) + ((((1343 / 10000 : ℝ) * ((f4 w) * (cut45 w)) + (893 / 10000 : ℝ) * ((f4 w) * (cut50 w))) + ((4733 / 10000 : ℝ) * ((f4 w) * ((-(cut57 w)))) + ((497 / 5000 : ℝ) * ((f5 w) * ((-(cut57 w)))) + (189 / 2500 : ℝ) * ((f6 w) * (f8 w))))) + (((29 / 250 : ℝ) * ((f6 w) * (f9 w)) + ((59 / 5000 : ℝ) * ((f6 w) * (f16 w)) + (479 / 5000 : ℝ) * ((f6 w) * (f20 w)))) + ((31 / 400 : ℝ) * ((f7 w) * (f13 w)) + ((23 / 80 : ℝ) * ((f7 w) * (cut45 w)) + (959 / 10000 : ℝ) * ((f7 w) * (cut46 w)))))))) + ((((((91 / 1000 : ℝ) * ((f8 w) * (cut45 w)) + (1549 / 10000 : ℝ) * ((f8 w) * (cut46 w))) + ((739 / 2500 : ℝ) * ((f8 w) * ((-(cut57 w)))) + ((637 / 10000 : ℝ) * ((f9 w) * (f13 w)) + (1303 / 10000 : ℝ) * ((f9 w) * (f20 w))))) + (((31 / 200 : ℝ) * ((f10 w) * (cut46 w)) + (17 / 250 : ℝ) * ((f10 w) * (cut50 w))) + ((4109 / 10000 : ℝ) * ((f10 w) * ((-(cut57 w)))) + ((1343 / 10000 : ℝ) * ((f13 w) * (f14 w)) + (1647 / 10000 : ℝ) * ((f13 w) * (f17 w)))))) + ((((421 / 10000 : ℝ) * ((f13 w) * (f20 w)) + (201 / 10000 : ℝ) * ((f14 w) * (f19 w))) + ((497 / 5000 : ℝ) * ((f14 w) * ((-(cut57 w)))) + ((843 / 10000 : ℝ) * ((f15 w) * (f16 w)) + (2119 / 10000 : ℝ) * ((f15 w) * (f18 w))))) + (((403 / 10000 : ℝ) * ((f15 w) * (f19 w)) + ((1041 / 10000 : ℝ) * ((f15 w) * ((-(cut51 w)))) + (49 / 5000 : ℝ) * ((f15 w) * ((-(cut57 w)))))) + ((52 / 625 : ℝ) * ((f16 w) * (f16 w)) + ((21 / 2500 : ℝ) * ((f16 w) * (f18 w)) + (667 / 10000 : ℝ) * ((f17 w) * (cut45 w))))))) + (((((1891 / 10000 : ℝ) * ((f17 w) * ((-(cut57 w)))) + (131 / 2000 : ℝ) * ((f19 w) * (cut45 w))) + ((1357 / 10000 : ℝ) * ((f19 w) * ((-(cut51 w)))) + ((177 / 5000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (61 / 10000 : ℝ) * ((f20 w) * ((-(cut48 w))))))) + (((2983 / 10000 : ℝ) * ((f20 w) * ((-(cut51 w)))) + (769 / 10000 : ℝ) * ((f20 w) * ((-(cut57 w))))) + ((3121 / 10000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((309 / 2500 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (3179 / 10000 : ℝ) * ((cut45 w) * (cut45 w)))))) + ((((31 / 500 : ℝ) * ((cut45 w) * (cut50 w)) + (197 / 2000 : ℝ) * ((cut45 w) * ((-(cut57 w))))) + ((251 / 10000 : ℝ) * ((cut46 w) * ((-(cut48 w)))) + ((521 / 2500 : ℝ) * ((cut46 w) * (cut50 w)) + (59 / 400 : ℝ) * ((cut46 w) * ((-(cut57 w))))))) + (((187 / 160000 : ℝ) * (w 0 * w 0) + ((91 / 40000 : ℝ) * (w 0 * w 1) + (171 / 80000 : ℝ) * (w 0 * w 2))) + ((39 / 20000 : ℝ) * (w 0 * w 3) + ((149 / 80000 : ℝ) * (w 0 * w 4) + (161 / 80000 : ℝ) * (w 0 * w 5)))))))) + (((((((87 / 40000 : ℝ) * (w 0 * w 6) + (1 / 500 : ℝ) * (w 0 * w 7)) + ((11 / 5000 : ℝ) * (w 0 * w 8) + ((23 / 10000 : ℝ) * (w 0 * w 9) + (81 / 40000 : ℝ) * (w 0 * w 10)))) + (((37 / 16000 : ℝ) * (w 0 * w 11) + (39 / 20000 : ℝ) * (w 0 * w 12)) + ((177 / 160000 : ℝ) * (w 1 * w 1) + ((83 / 40000 : ℝ) * (w 1 * w 2) + (151 / 80000 : ℝ) * (w 1 * w 3))))) + ((((19 / 10000 : ℝ) * (w 1 * w 4) + (41 / 20000 : ℝ) * (w 1 * w 5)) + ((37 / 16000 : ℝ) * (w 1 * w 6) + ((31 / 16000 : ℝ) * (w 1 * w 7) + (179 / 80000 : ℝ) * (w 1 * w 8)))) + (((179 / 80000 : ℝ) * (w 1 * w 9) + ((33 / 16000 : ℝ) * (w 1 * w 10) + (9 / 4000 : ℝ) * (w 1 * w 11))) + ((167 / 80000 : ℝ) * (w 1 * w 12) + ((171 / 160000 : ℝ) * (w 2 * w 2) + (43 / 20000 : ℝ) * (w 2 * w 3)))))) + (((((173 / 80000 : ℝ) * (w 2 * w 4) + (161 / 80000 : ℝ) * (w 2 * w 5)) + ((83 / 40000 : ℝ) * (w 2 * w 6) + ((21 / 10000 : ℝ) * (w 2 * w 7) + (21 / 10000 : ℝ) * (w 2 * w 8)))) + (((11 / 5000 : ℝ) * (w 2 * w 9) + (17 / 8000 : ℝ) * (w 2 * w 10)) + ((169 / 80000 : ℝ) * (w 2 * w 11) + ((9 / 4000 : ℝ) * (w 2 * w 12) + (189 / 160000 : ℝ) * (w 3 * w 3))))) + ((((99 / 40000 : ℝ) * (w 3 * w 4) + (89 / 40000 : ℝ) * (w 3 * w 5)) + ((159 / 80000 : ℝ) * (w 3 * w 6) + ((177 / 80000 : ℝ) * (w 3 * w 7) + (161 / 80000 : ℝ) * (w 3 * w 8)))) + (((161 / 80000 : ℝ) * (w 3 * w 9) + ((187 / 80000 : ℝ) * (w 3 * w 10) + (77 / 40000 : ℝ) * (w 3 * w 11))) + ((189 / 80000 : ℝ) * (w 3 * w 12) + ((2611 / 32000 : ℝ) * (w 4 * w 4) + (179 / 80000 : ℝ) * (w 4 * w 5))))))) + ((((((21 / 10000 : ℝ) * (w 4 * w 6) + (89 / 40000 : ℝ) * (w 4 * w 7)) + ((81 / 40000 : ℝ) * (w 4 * w 8) + ((81 / 40000 : ℝ) * (w 4 * w 9) + (9 / 4000 : ℝ) * (w 4 * w 10)))) + (((31 / 16000 : ℝ) * (w 4 * w 11) + (91 / 40000 : ℝ) * (w 4 * w 12)) + ((183 / 160000 : ℝ) * (w 5 * w 5) + ((43 / 20000 : ℝ) * (w 5 * w 6) + (87 / 40000 : ℝ) * (w 5 * w 7))))) + ((((87 / 40000 : ℝ) * (w 5 * w 8) + (79 / 40000 : ℝ) * (w 5 * w 9)) + ((23 / 10000 : ℝ) * (w 5 * w 10) + ((159 / 80000 : ℝ) * (w 5 * w 11) + (89 / 40000 : ℝ) * (w 5 * w 12)))) + (((177 / 160000 : ℝ) * (w 6 * w 6) + ((171 / 80000 : ℝ) * (w 6 * w 7) + (179 / 80000 : ℝ) * (w 6 * w 8))) + ((171 / 80000 : ℝ) * (w 6 * w 9) + ((173 / 80000 : ℝ) * (w 6 * w 10) + (43 / 20000 : ℝ) * (w 6 * w 11)))))) + (((((151 / 80000 : ℝ) * (w 6 * w 12) + (181 / 160000 : ℝ) * (w 7 * w 7)) + ((33 / 16000 : ℝ) * (w 7 * w 8) + ((173 / 80000 : ℝ) * (w 7 * w 9) + (167 / 80000 : ℝ) * (w 7 * w 10)))) + (((87 / 40000 : ℝ) * (w 7 * w 11) + ((161 / 80000 : ℝ) * (w 7 * w 12) + (181 / 160000 : ℝ) * (w 8 * w 8))) + ((33 / 16000 : ℝ) * (w 8 * w 9) + ((7 / 3200 : ℝ) * (w 8 * w 10) + (83 / 40000 : ℝ) * (w 8 * w 11))))) + ((((161 / 80000 : ℝ) * (w 8 * w 12) + (181 / 160000 : ℝ) * (w 9 * w 9)) + ((159 / 80000 : ℝ) * (w 9 * w 10) + ((91 / 40000 : ℝ) * (w 9 * w 11) + (169 / 80000 : ℝ) * (w 9 * w 12)))) + (((169 / 160000 : ℝ) * (w 10 * w 10) + ((1 / 500 : ℝ) * (w 10 * w 11) + (179 / 80000 : ℝ) * (w 10 * w 12))) + ((183 / 160000 : ℝ) * (w 11 * w 11) + ((81 / 40000 : ℝ) * (w 11 * w 12) + (189 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h30)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h2 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h20)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h26)) (mul_nonneg (by norm_num) (mul_nonneg h10 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h10 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h41)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h36)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h26)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h29)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h28 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h31)) (mul_nonneg (by norm_num) (mul_nonneg h30 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h43)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h35 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h36 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, take055_0, take055_1, take055_2, take055_3, take055_4, take055_5, take055_6, take055_7, take055_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take055_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take055_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take055_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take055_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take055_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take055_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take055_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take055_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take055_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell055
end E128Session82f0.QFull
