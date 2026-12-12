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

def take050_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take050_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take050_2 (w : W) : W := fun i => match i.val with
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

def take050_3 (w : W) : W := fun i => match i.val with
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

def take050_4 (w : W) : W := fun i => match i.val with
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

def take050_5 (w : W) : W := fun i => match i.val with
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

def take050_6 (w : W) : W := fun i => match i.val with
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

def take050_7 (w : W) : W := fun i => match i.val with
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

def take050_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell050 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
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
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (_h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ cut51 w)
    (h42 : 0 ≤ (-(cut52 w)))
    (h43 : 0 ≤ cut53 w)
    (_h44 : 0 ≤ (-(cut54 w)))
    (h45 : 0 ≤ (-(cut55 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut52 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi0 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut53 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap0 : ∀ i, 0 ≤ take050_0 w i ∧ take050_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take050_0 w) = mass w / 2 := by
    norm_num [mass, take050_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap1 : ∀ i, 0 ≤ take050_1 w i ∧ take050_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take050_1 w) = mass w / 2 := by
    norm_num [mass, take050_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f7 w))) + ((1 / 2 : ℝ) * (f12 w) + ((-(cut0 w)) + (1 / 2 : ℝ) * (cut53 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap2 : ∀ i, 0 ≤ take050_2 w i ∧ take050_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take050_2 w) = mass w / 2 := by
    norm_num [mass, take050_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap3 : ∀ i, 0 ≤ take050_3 w i ∧ take050_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take050_3 w) = mass w / 2 := by
    norm_num [mass, take050_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut50 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap4 : ∀ i, 0 ≤ take050_4 w i ∧ take050_4 w i ≤ w i := by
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
  have mass4 : mass (take050_4 w) = mass w / 2 := by
    norm_num [mass, take050_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((cut45 w + cut46 w) + ((-(cut48 w)) + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap5 : ∀ i, 0 ≤ take050_5 w i ∧ take050_5 w i ≤ w i := by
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
  have mass5 : mass (take050_5 w) = mass w / 2 := by
    norm_num [mass, take050_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap6 : ∀ i, 0 ≤ take050_6 w i ∧ take050_6 w i ≤ w i := by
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
  have mass6 : mass (take050_6 w) = mass w / 2 := by
    norm_num [mass, take050_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap7 : ∀ i, 0 ≤ take050_7 w i ∧ take050_7 w i ≤ w i := by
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
  have mass7 : mass (take050_7 w) = mass w / 2 := by
    norm_num [mass, take050_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut53 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut52 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap8 : ∀ i, 0 ≤ take050_8 w i ∧ take050_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take050_8 w) = mass w / 2 := by
    norm_num [mass, take050_8] ; ring
  have square0 : 0 ≤ (351 / 5000000 : ℝ) * (((((6 * (w 0) + w 1) + ((-3) * (w 2) + ((-5) * (w 3) + 8 * (w 4)))) + ((3 * (w 5) + ((-(w 6)) + (-8) * (w 8))) + ((-3) * (w 10) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (397 / 10000000 : ℝ) * (((((3 * (w 0) + (6 * (w 1) + (-(w 2)))) + ((-3) * (w 3) + (3 * (w 4) + 2 * (w 5)))) + (((-5) * (w 6) + (w 7 + (-3) * (w 8))) + ((w 9 + 2 * (w 10)) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (28977 / 5000000 : ℝ) * ((((w 0 + (w 2 + (-2) * (w 3))) + (((-(w 5)) + w 6) + (w 7 + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (4107 / 10000000 : ℝ) * (((((w 0 + (5 * (w 1) + w 2)) + ((-2) * (w 3) + ((-3) * (w 4) + 5 * (w 5)))) + (((-4) * (w 6) + (7 * (w 7) + (-2) * (w 8))) + (((-2) * (w 9) + 4 * (w 10)) + (w 11 + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (1623 / 10000000 : ℝ) * (((((3 * (w 0) + 3 * (w 1)) + ((-(w 3)) + (4 * (w 4) + 5 * (w 5)))) + (((-5) * (w 6) + (2 * (w 7) + (-8) * (w 8))) + ((-5) * (w 9) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (3303 / 10000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-7) * (w 3) + ((-4) * (w 4) + (-8) * (w 5)))) + ((7 * (w 6) + (2 * (w 7) + 6 * (w 8))) + ((5 * (w 9) + (-(w 10))) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (1543 / 1250000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (w 4 + ((-5) * (w 5) + 8 * (w 6)))) + (((-5) * (w 7) + (7 * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (13919 / 10000000 : ℝ) * (((((5 * (w 0) + 2 * (w 1)) + ((-6) * (w 3) + 2 * (w 4))) + ((w 5 + 3 * (w 7)) + ((-3) * (w 8) + (-3) * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (9641 / 10000000 : ℝ) * (((((w 0 + (-6) * (w 1)) + (3 * (w 2) + ((-4) * (w 3) + (-(w 4))))) + (((-7) * (w 5) + (8 * (w 6) + 2 * (w 8))) + (2 * (w 9) + ((-2) * (w 10) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (3527 / 2500000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + w 2)) + ((-6) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((6 * (w 6) + (5 * (w 7) + 2 * (w 8))) + ((2 * (w 9) + (-2) * (w 10)) + (3 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (509 / 5000000 : ℝ) * (((((5 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (w 4 + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 7) + (-2) * (w 8))) + (4 * (w 9) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (163 / 1250000 : ℝ) * (((((5 * (w 0) + (-7) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + 5 * (w 4)))) + (((-2) * (w 5) + (8 * (w 6) + (-4) * (w 8))) + ((-(w 9)) + ((-4) * (w 10) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (3749 / 10000000 : ℝ) * (((((4 * (w 0) + (3 * (w 1) + 8 * (w 2))) + ((-4) * (w 3) + ((-4) * (w 4) + (-5) * (w 5)))) + ((2 * (w 6) + (3 * (w 8) + 2 * (w 9))) + (4 * (w 10) + ((-7) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (1 / 10000 : ℝ) * (((((6 * (w 0) + ((-5) * (w 1) + 2 * (w 2))) + ((-7) * (w 3) + (6 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + (-(w 8)))) + (((-(w 9)) + (-8) * (w 10)) + ((-3) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (64031 / 10000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + (-3) * (w 3))) + (((-2) * (w 5) + 2 * (w 6)) + (w 7 + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (21 / 100000 : ℝ) * (((((w 1 + 2 * (w 2)) + (3 * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + (((-8) * (w 7) + 5 * (w 8)) + (4 * (w 9) + ((-8) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (273 / 625000 : ℝ) * (((((5 * (w 0) + 8 * (w 1)) + (3 * (w 2) + ((-3) * (w 3) + (-3) * (w 4)))) + (((-8) * (w 6) + (w 7 + (-6) * (w 8))) + (w 9 + (3 * (w 10) + (-3) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (11693 / 10000000 : ℝ) * (((((4 * (w 0) + 6 * (w 1)) + (2 * (w 2) + ((-2) * (w 3) + (-2) * (w 4)))) + (((-6) * (w 6) + (w 7 + (-4) * (w 8))) + (w 9 + (2 * (w 10) + (-3) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((1873 / 100000 : ℝ) * (energy (take050_0 w)) + (28363 / 250000 : ℝ) * (energy (take050_1 w))) + ((318137 / 10000000 : ℝ) * (energy (take050_2 w)) + (1247407 / 10000000 : ℝ) * (energy (take050_3 w)))) + (((974559 / 5000000 : ℝ) * (energy (take050_4 w)) + (648057 / 5000000 : ℝ) * (energy (take050_5 w))) + ((159933 / 1000000 : ℝ) * (energy (take050_6 w)) + ((1918817 / 10000000 : ℝ) * (energy (take050_7 w)) + (349257 / 10000000 : ℝ) * (energy (take050_8 w)))))) := by
    calc
      0 ≤ ((((((((495859 / 10000000 : ℝ) * ((w 1) * (f2 w)) + (1145901 / 10000000 : ℝ) * ((w 1) * (cut46 w))) + ((56113 / 10000000 : ℝ) * ((w 2) * (cut50 w)) + ((2325913 / 5000000 : ℝ) * ((w 4) * (f10 w)) + (5929 / 250000 : ℝ) * ((w 4) * (cut46 w))))) + (((38357 / 2000000 : ℝ) * ((w 4) * (cut50 w)) + (22167 / 312500 : ℝ) * ((w 6) * (f2 w))) + ((914191 / 2000000 : ℝ) * ((w 6) * (cut45 w)) + ((2093947 / 10000000 : ℝ) * ((f0 w) * (f2 w)) + (594949 / 10000000 : ℝ) * ((f1 w) * (f20 w)))))) + ((((626099 / 5000000 : ℝ) * ((f2 w) * (f2 w)) + (2165607 / 10000000 : ℝ) * ((f2 w) * (f3 w))) + ((3818911 / 10000000 : ℝ) * ((f2 w) * (f4 w)) + ((1830609 / 5000000 : ℝ) * ((f2 w) * (f6 w)) + (57391 / 10000000 : ℝ) * ((f2 w) * (f7 w))))) + (((1285617 / 5000000 : ℝ) * ((f2 w) * (f10 w)) + ((59207 / 1000000 : ℝ) * ((f2 w) * (f12 w)) + (82039 / 156250 : ℝ) * ((f2 w) * (f17 w)))) + ((338753 / 10000000 : ℝ) * ((f2 w) * ((-(cut47 w)))) + ((3576413 / 10000000 : ℝ) * ((f2 w) * ((-(cut55 w)))) + (14253 / 156250 : ℝ) * ((f3 w) * (f19 w))))))) + (((((94153 / 2500000 : ℝ) * ((f3 w) * (cut51 w)) + (124287 / 1000000 : ℝ) * ((f4 w) * (f10 w))) + ((6796219 / 10000000 : ℝ) * ((f4 w) * (f19 w)) + ((7001 / 10000000 : ℝ) * ((f4 w) * (f20 w)) + (39473 / 2000000 : ℝ) * ((f4 w) * (cut51 w))))) + (((912313 / 10000000 : ℝ) * ((f4 w) * ((-(cut52 w)))) + ((812187 / 5000000 : ℝ) * ((f5 w) * (cut51 w)) + (662201 / 10000000 : ℝ) * ((f6 w) * (f8 w)))) + ((884279 / 10000000 : ℝ) * ((f6 w) * (f20 w)) + ((30977 / 1000000 : ℝ) * ((f6 w) * (cut50 w)) + (185521 / 1250000 : ℝ) * ((f6 w) * ((-(cut55 w)))))))) + ((((48437 / 1250000 : ℝ) * ((f7 w) * (cut45 w)) + (421299 / 2500000 : ℝ) * ((f8 w) * (cut46 w))) + ((41037 / 1000000 : ℝ) * ((f10 w) * (f10 w)) + ((85573 / 5000000 : ℝ) * ((f10 w) * (f14 w)) + (2217467 / 5000000 : ℝ) * ((f10 w) * (f15 w))))) + (((1448601 / 10000000 : ℝ) * ((f10 w) * (cut45 w)) + ((564303 / 10000000 : ℝ) * ((f10 w) * ((-(cut55 w)))) + (377107 / 2000000 : ℝ) * ((f12 w) * (f15 w)))) + ((511107 / 1000000 : ℝ) * ((f12 w) * (f17 w)) + ((7887 / 125000 : ℝ) * ((f12 w) * (cut46 w)) + (427989 / 2000000 : ℝ) * ((f13 w) * (f15 w)))))))) + ((((((42533 / 1000000 : ℝ) * ((f13 w) * (f20 w)) + (41 / 1000000 : ℝ) * ((f13 w) * ((-(cut0 w))))) + ((295869 / 2000000 : ℝ) * ((f13 w) * ((-(cut55 w)))) + ((3274557 / 10000000 : ℝ) * ((f15 w) * (f19 w)) + (127 / 2500000 : ℝ) * ((f15 w) * (cut46 w))))) + (((1076659 / 10000000 : ℝ) * ((f15 w) * (cut50 w)) + (16601 / 250000 : ℝ) * ((f16 w) * (f19 w))) + ((297487 / 5000000 : ℝ) * ((f16 w) * (cut46 w)) + ((94417 / 5000000 : ℝ) * ((f17 w) * (cut46 w)) + (1581697 / 10000000 : ℝ) * ((f18 w) * (cut51 w)))))) + ((((37329 / 1250000 : ℝ) * ((f19 w) * (cut53 w)) + (2489627 / 10000000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((2857419 / 10000000 : ℝ) * ((f20 w) * ((-(cut48 w)))) + ((142669 / 1000000 : ℝ) * ((f20 w) * (cut50 w)) + (41813 / 1250000 : ℝ) * ((f20 w) * (cut53 w))))) + (((393913 / 1000000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((107401 / 10000000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (1378387 / 10000000 : ℝ) * ((cut45 w) * (cut50 w)))) + ((448867 / 5000000 : ℝ) * ((cut45 w) * (cut51 w)) + ((468731 / 10000000 : ℝ) * ((cut46 w) * ((-(cut55 w)))) + (397751 / 10000000 : ℝ) * ((cut51 w) * (cut53 w))))))) + (((((351 / 5000000 : ℝ) * (((((6 * (w 0) + w 1) + ((-3) * (w 2) + ((-5) * (w 3) + 8 * (w 4)))) + ((3 * (w 5) + ((-(w 6)) + (-8) * (w 8))) + ((-3) * (w 10) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) + (397 / 10000000 : ℝ) * (((((3 * (w 0) + (6 * (w 1) + (-(w 2)))) + ((-3) * (w 3) + (3 * (w 4) + 2 * (w 5)))) + (((-5) * (w 6) + (w 7 + (-3) * (w 8))) + ((w 9 + 2 * (w 10)) + ((-5) * (w 11) + w 12))))) ^ 2)) + ((28977 / 5000000 : ℝ) * ((((w 0 + (w 2 + (-2) * (w 3))) + (((-(w 5)) + w 6) + (w 7 + (-(w 11)))))) ^ 2) + ((4107 / 10000000 : ℝ) * (((((w 0 + (5 * (w 1) + w 2)) + ((-2) * (w 3) + ((-3) * (w 4) + 5 * (w 5)))) + (((-4) * (w 6) + (7 * (w 7) + (-2) * (w 8))) + (((-2) * (w 9) + 4 * (w 10)) + (w 11 + (-8) * (w 12)))))) ^ 2) + (1623 / 10000000 : ℝ) * (((((3 * (w 0) + 3 * (w 1)) + ((-(w 3)) + (4 * (w 4) + 5 * (w 5)))) + (((-5) * (w 6) + (2 * (w 7) + (-8) * (w 8))) + ((-5) * (w 9) + ((-(w 11)) + 3 * (w 12)))))) ^ 2)))) + (((3303 / 10000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-7) * (w 3) + ((-4) * (w 4) + (-8) * (w 5)))) + ((7 * (w 6) + (2 * (w 7) + 6 * (w 8))) + ((5 * (w 9) + (-(w 10))) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) + ((1543 / 1250000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (w 4 + ((-5) * (w 5) + 8 * (w 6)))) + (((-5) * (w 7) + (7 * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + (13919 / 10000000 : ℝ) * (((((5 * (w 0) + 2 * (w 1)) + ((-6) * (w 3) + 2 * (w 4))) + ((w 5 + 3 * (w 7)) + ((-3) * (w 8) + (-3) * (w 12))))) ^ 2))) + ((9641 / 10000000 : ℝ) * (((((w 0 + (-6) * (w 1)) + (3 * (w 2) + ((-4) * (w 3) + (-(w 4))))) + (((-7) * (w 5) + (8 * (w 6) + 2 * (w 8))) + (2 * (w 9) + ((-2) * (w 10) + w 12))))) ^ 2) + ((3527 / 2500000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + w 2)) + ((-6) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((6 * (w 6) + (5 * (w 7) + 2 * (w 8))) + ((2 * (w 9) + (-2) * (w 10)) + (3 * (w 11) + (-8) * (w 12)))))) ^ 2) + (509 / 5000000 : ℝ) * (((((5 * (w 0) + (4 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (w 4 + (-2) * (w 5)))) + (((-2) * (w 6) + ((-2) * (w 7) + (-2) * (w 8))) + (4 * (w 9) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2))))) + ((((163 / 1250000 : ℝ) * (((((5 * (w 0) + (-7) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + 5 * (w 4)))) + (((-2) * (w 5) + (8 * (w 6) + (-4) * (w 8))) + ((-(w 9)) + ((-4) * (w 10) + 3 * (w 12)))))) ^ 2) + (3749 / 10000000 : ℝ) * (((((4 * (w 0) + (3 * (w 1) + 8 * (w 2))) + ((-4) * (w 3) + ((-4) * (w 4) + (-5) * (w 5)))) + ((2 * (w 6) + (3 * (w 8) + 2 * (w 9))) + (4 * (w 10) + ((-7) * (w 11) + (-2) * (w 12)))))) ^ 2)) + ((1 / 10000 : ℝ) * (((((6 * (w 0) + ((-5) * (w 1) + 2 * (w 2))) + ((-7) * (w 3) + (6 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + (-(w 8)))) + (((-(w 9)) + (-8) * (w 10)) + ((-3) * (w 11) + 7 * (w 12)))))) ^ 2) + ((64031 / 10000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + (-3) * (w 3))) + (((-2) * (w 5) + 2 * (w 6)) + (w 7 + (-(w 11)))))) ^ 2) + (21 / 100000 : ℝ) * (((((w 1 + 2 * (w 2)) + (3 * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + (((-8) * (w 7) + 5 * (w 8)) + (4 * (w 9) + ((-8) * (w 11) + 7 * (w 12)))))) ^ 2)))) + (((273 / 625000 : ℝ) * (((((5 * (w 0) + 8 * (w 1)) + (3 * (w 2) + ((-3) * (w 3) + (-3) * (w 4)))) + (((-8) * (w 6) + (w 7 + (-6) * (w 8))) + (w 9 + (3 * (w 10) + (-3) * (w 11)))))) ^ 2) + ((11693 / 10000000 : ℝ) * (((((4 * (w 0) + 6 * (w 1)) + (2 * (w 2) + ((-2) * (w 3) + (-2) * (w 4)))) + (((-6) * (w 6) + (w 7 + (-4) * (w 8))) + (w 9 + (2 * (w 10) + (-3) * (w 11)))))) ^ 2) + (3089 / 640000000 : ℝ) * (w 0 * w 0))) + ((937 / 320000000 : ℝ) * (w 0 * w 1) + ((1929 / 320000000 : ℝ) * (w 0 * w 2) + (377 / 64000000 : ℝ) * (w 0 * w 3)))))))) + (((((((713 / 64000000 : ℝ) * (w 0 * w 4) + (601 / 64000000 : ℝ) * (w 0 * w 5)) + ((4521 / 320000000 : ℝ) * (w 0 * w 6) + ((3109 / 320000000 : ℝ) * (w 0 * w 7) + (2029 / 320000000 : ℝ) * (w 0 * w 8)))) + (((489 / 64000000 : ℝ) * (w 0 * w 9) + (1601 / 320000000 : ℝ) * (w 0 * w 10)) + ((4249 / 320000000 : ℝ) * (w 0 * w 11) + ((17 / 2560000 : ℝ) * (w 0 * w 12) + (3329 / 640000000 : ℝ) * (w 1 * w 1))))) + ((((1473 / 320000000 : ℝ) * (w 1 * w 2) + (189 / 12800000 : ℝ) * (w 1 * w 3)) + ((1477 / 320000000 : ℝ) * (w 1 * w 4) + ((3509 / 320000000 : ℝ) * (w 1 * w 5) + (1089 / 320000000 : ℝ) * (w 1 * w 6)))) + (((2557 / 320000000 : ℝ) * (w 1 * w 7) + ((3397 / 320000000 : ℝ) * (w 1 * w 8) + (449 / 64000000 : ℝ) * (w 1 * w 9))) + ((2873 / 320000000 : ℝ) * (w 1 * w 10) + ((4273 / 320000000 : ℝ) * (w 1 * w 11) + (2213 / 320000000 : ℝ) * (w 1 * w 12)))))) + (((((1601 / 640000000 : ℝ) * (w 2 * w 2) + (689 / 64000000 : ℝ) * (w 2 * w 3)) + ((3301 / 320000000 : ℝ) * (w 2 * w 4) + ((2901 / 320000000 : ℝ) * (w 2 * w 5) + (3457 / 320000000 : ℝ) * (w 2 * w 6)))) + (((2237 / 320000000 : ℝ) * (w 2 * w 7) + ((2821 / 320000000 : ℝ) * (w 2 * w 8) + (2469 / 320000000 : ℝ) * (w 2 * w 9))) + ((1561 / 320000000 : ℝ) * (w 2 * w 10) + ((4273 / 320000000 : ℝ) * (w 2 * w 11) + (2789 / 320000000 : ℝ) * (w 2 * w 12))))) + ((((853 / 128000000 : ℝ) * (w 3 * w 3) + (1561 / 320000000 : ℝ) * (w 3 * w 4)) + ((81 / 12800000 : ℝ) * (w 3 * w 5) + ((821 / 320000000 : ℝ) * (w 3 * w 6) + (1297 / 320000000 : ℝ) * (w 3 * w 7)))) + (((4313 / 320000000 : ℝ) * (w 3 * w 8) + ((3321 / 320000000 : ℝ) * (w 3 * w 9) + (3661 / 320000000 : ℝ) * (w 3 * w 10))) + ((549 / 320000000 : ℝ) * (w 3 * w 11) + ((709 / 64000000 : ℝ) * (w 3 * w 12) + (3081 / 640000000 : ℝ) * (w 4 * w 4))))))) + ((((((421 / 64000000 : ℝ) * (w 4 * w 5) + (929 / 64000000 : ℝ) * (w 4 * w 6)) + ((21 / 2560000 : ℝ) * (w 4 * w 7) + ((2889 / 320000000 : ℝ) * (w 4 * w 8) + (3241 / 320000000 : ℝ) * (w 4 * w 9)))) + (((2461 / 320000000 : ℝ) * (w 4 * w 10) + ((2133 / 320000000 : ℝ) * (w 4 * w 11) + (2441 / 320000000 : ℝ) * (w 4 * w 12))) + ((2601 / 640000000 : ℝ) * (w 5 * w 5) + ((337 / 64000000 : ℝ) * (w 5 * w 6) + (637 / 64000000 : ℝ) * (w 5 * w 7))))) + ((((2489 / 320000000 : ℝ) * (w 5 * w 8) + (3001 / 320000000 : ℝ) * (w 5 * w 9)) + ((3437 / 320000000 : ℝ) * (w 5 * w 10) + ((2053 / 320000000 : ℝ) * (w 5 * w 11) + (2681 / 320000000 : ℝ) * (w 5 * w 12)))) + (((6273 / 640000000 : ℝ) * (w 6 * w 6) + ((2237 / 320000000 : ℝ) * (w 6 * w 7) + (2757 / 320000000 : ℝ) * (w 6 * w 8))) + ((3077 / 320000000 : ℝ) * (w 6 * w 9) + ((197 / 64000000 : ℝ) * (w 6 * w 10) + (2001 / 320000000 : ℝ) * (w 6 * w 11)))))) + (((((2501 / 320000000 : ℝ) * (w 6 * w 12) + (4473 / 640000000 : ℝ) * (w 7 * w 7)) + ((1281 / 320000000 : ℝ) * (w 7 * w 8) + ((2337 / 320000000 : ℝ) * (w 7 * w 9) + (2997 / 320000000 : ℝ) * (w 7 * w 10)))) + (((3949 / 320000000 : ℝ) * (w 7 * w 11) + ((1761 / 320000000 : ℝ) * (w 7 * w 12) + (4233 / 640000000 : ℝ) * (w 8 * w 8))) + ((533 / 64000000 : ℝ) * (w 8 * w 9) + ((409 / 64000000 : ℝ) * (w 8 * w 10) + (2069 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((113 / 12800000 : ℝ) * (w 8 * w 12) + (373 / 128000000 : ℝ) * (w 9 * w 9)) + ((409 / 64000000 : ℝ) * (w 9 * w 10) + ((3029 / 320000000 : ℝ) * (w 9 * w 11) + (3113 / 320000000 : ℝ) * (w 9 * w 12)))) + (((2673 / 640000000 : ℝ) * (w 10 * w 10) + ((789 / 64000000 : ℝ) * (w 10 * w 11) + (3261 / 320000000 : ℝ) * (w 10 * w 12))) + ((1121 / 640000000 : ℝ) * (w 11 * w 11) + ((1781 / 320000000 : ℝ) * (w 11 * w 12) + (3977 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (mul_nonneg (by norm_num) (mul_nonneg h4 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (mul_nonneg (by norm_num) (mul_nonneg h26 h28)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (mul_nonneg (by norm_num) (mul_nonneg h28 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h40)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (mul_nonneg (by norm_num) (mul_nonneg h31 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h45)) (mul_nonneg (by norm_num) (mul_nonneg h41 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg square5 (add_nonneg square6 square7)) (add_nonneg square8 (add_nonneg square9 square10)))) (add_nonneg (add_nonneg (add_nonneg square11 square12) (add_nonneg square13 (add_nonneg square14 square15))) (add_nonneg (add_nonneg square16 (add_nonneg square17 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55, take050_0, take050_1, take050_2, take050_3, take050_4, take050_5, take050_6, take050_7, take050_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take050_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take050_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take050_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take050_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take050_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take050_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take050_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take050_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take050_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell050
end E128Session82f0.QFull
