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

def take061_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 11 => w 11
  | _ => 0

def take061_1 (w : W) : W := fun i => match i.val with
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

def take061_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take061_3 (w : W) : W := fun i => match i.val with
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

def take061_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take061_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 11 => 0
  | _ => w 12

def take061_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | _ => w 12

def take061_7 (w : W) : W := fun i => match i.val with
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

theorem cell061 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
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
    (h39 : 0 ≤ (-(cut49 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi0 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap0 : ∀ i, 0 ≤ take061_0 w i ∧ take061_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take061_0 w) = mass w / 2 := by
    norm_num [mass, take061_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f6 w + (f7 w + f16 w)) + (f19 w + ((-(cut0 w)) + (-(cut49 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap1 : ∀ i, 0 ≤ take061_1 w i ∧ take061_1 w i ≤ w i := by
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
  have mass1 : mass (take061_1 w) = mass w / 2 := by
    norm_num [mass, take061_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap2 : ∀ i, 0 ≤ take061_2 w i ∧ take061_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take061_2 w) = mass w / 2 := by
    norm_num [mass, take061_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f12 w) + (1 / 2 : ℝ) * (f13 w))) + ((1 / 2 : ℝ) * (f15 w) + (cut45 w + (1 / 2 : ℝ) * (cut46 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap3 : ∀ i, 0 ≤ take061_3 w i ∧ take061_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take061_3 w) = mass w / 2 := by
    norm_num [mass, take061_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap4 : ∀ i, 0 ≤ take061_4 w i ∧ take061_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take061_4 w) = mass w / 2 := by
    norm_num [mass, take061_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap5 : ∀ i, 0 ≤ take061_5 w i ∧ take061_5 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take061_5 w) = mass w / 2 := by
    norm_num [mass, take061_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut49 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap6 : ∀ i, 0 ≤ take061_6 w i ∧ take061_6 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take061_6 w) = mass w / 2 := by
    norm_num [mass, take061_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49] ; ring
  have cap7 : ∀ i, 0 ≤ take061_7 w i ∧ take061_7 w i ≤ w i := by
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
  have mass7 : mass (take061_7 w) = mass w / 2 := by
    norm_num [mass, take061_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((643 / 2000 : ℝ) * (energy (take061_0 w)) + (243 / 10000 : ℝ) * (energy (take061_1 w))) + ((181 / 2500 : ℝ) * (energy (take061_2 w)) + (2809 / 10000 : ℝ) * (energy (take061_3 w)))) + (((27 / 2000 : ℝ) * (energy (take061_4 w)) + (97 / 5000 : ℝ) * (energy (take061_5 w))) + ((67 / 1250 : ℝ) * (energy (take061_6 w)) + (134 / 625 : ℝ) * (energy (take061_7 w))))) := by
    calc
      0 ≤ ((((((((1677 / 10000 : ℝ) * ((w 0) * (f2 w)) + (1707 / 5000 : ℝ) * ((w 0) * (f7 w))) + ((3 / 200 : ℝ) * ((w 0) * (f20 w)) + ((649 / 10000 : ℝ) * ((w 1) * (cut45 w)) + (877 / 10000 : ℝ) * ((w 1) * (cut46 w))))) + (((637 / 10000 : ℝ) * ((w 3) * (f8 w)) + (157 / 2500 : ℝ) * ((w 3) * (cut46 w))) + ((267 / 5000 : ℝ) * ((w 4) * (f3 w)) + ((211 / 2500 : ℝ) * ((w 4) * (f5 w)) + (1393 / 5000 : ℝ) * ((w 4) * (f10 w)))))) + ((((173 / 1000 : ℝ) * ((w 4) * (f12 w)) + (27 / 1250 : ℝ) * ((w 4) * (f13 w))) + ((87 / 5000 : ℝ) * ((w 4) * ((-(cut0 w)))) + ((2613 / 10000 : ℝ) * ((w 6) * (f13 w)) + (383 / 5000 : ℝ) * ((w 6) * (cut46 w))))) + (((1251 / 10000 : ℝ) * ((w 8) * (f20 w)) + ((1989 / 10000 : ℝ) * ((w 9) * (f20 w)) + (181 / 10000 : ℝ) * ((w 12) * (f20 w)))) + ((137 / 1000 : ℝ) * ((f0 w) * (f20 w)) + ((649 / 10000 : ℝ) * ((f1 w) * (f20 w)) + (83 / 5000 : ℝ) * ((f2 w) * (f3 w))))))) + (((((2227 / 10000 : ℝ) * ((f2 w) * (f6 w)) + (2753 / 10000 : ℝ) * ((f2 w) * (f10 w))) + ((3793 / 5000 : ℝ) * ((f2 w) * (f16 w)) + ((2049 / 5000 : ℝ) * ((f2 w) * (cut45 w)) + (859 / 2500 : ℝ) * ((f3 w) * (f12 w))))) + (((89 / 625 : ℝ) * ((f3 w) * ((-(cut0 w)))) + (517 / 10000 : ℝ) * ((f4 w) * (f20 w))) + ((173 / 1000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + ((891 / 5000 : ℝ) * ((f6 w) * (f6 w)) + (39 / 5000 : ℝ) * ((f6 w) * (f8 w)))))) + ((((307 / 5000 : ℝ) * ((f6 w) * (f9 w)) + (533 / 5000 : ℝ) * ((f6 w) * (f16 w))) + ((59 / 400 : ℝ) * ((f6 w) * (f20 w)) + ((779 / 10000 : ℝ) * ((f6 w) * (cut46 w)) + (143 / 1000 : ℝ) * ((f6 w) * ((-(cut49 w))))))) + (((1199 / 10000 : ℝ) * ((f7 w) * (f9 w)) + ((113 / 200 : ℝ) * ((f7 w) * (f10 w)) + (567 / 5000 : ℝ) * ((f7 w) * (f16 w)))) + ((599 / 10000 : ℝ) * ((f7 w) * (f18 w)) + ((47 / 2000 : ℝ) * ((f7 w) * (f19 w)) + (113 / 2000 : ℝ) * ((f7 w) * (cut45 w)))))))) + ((((((27 / 1250 : ℝ) * ((f8 w) * (f12 w)) + (877 / 10000 : ℝ) * ((f8 w) * (f16 w))) + ((311 / 2500 : ℝ) * ((f8 w) * (cut45 w)) + ((83 / 1250 : ℝ) * ((f9 w) * (f9 w)) + (519 / 10000 : ℝ) * ((f9 w) * (f16 w))))) + (((673 / 10000 : ℝ) * ((f10 w) * (f19 w)) + (2913 / 10000 : ℝ) * ((f10 w) * ((-(cut0 w))))) + ((359 / 1250 : ℝ) * ((f10 w) * (cut46 w)) + ((1131 / 5000 : ℝ) * ((f10 w) * ((-(cut49 w)))) + (853 / 5000 : ℝ) * ((f12 w) * (cut45 w)))))) + ((((757 / 5000 : ℝ) * ((f12 w) * (cut46 w)) + (2583 / 10000 : ℝ) * ((f12 w) * ((-(cut49 w))))) + ((877 / 10000 : ℝ) * ((f13 w) * (f17 w)) + ((1599 / 10000 : ℝ) * ((f13 w) * (f19 w)) + (721 / 10000 : ℝ) * ((f13 w) * ((-(cut0 w))))))) + (((937 / 10000 : ℝ) * ((f13 w) * ((-(cut49 w)))) + ((1183 / 10000 : ℝ) * ((f14 w) * (f18 w)) + (373 / 1000 : ℝ) * ((f16 w) * (f19 w)))) + ((24 / 625 : ℝ) * ((f16 w) * (cut45 w)) + ((1183 / 10000 : ℝ) * ((f16 w) * (cut46 w)) + (1289 / 10000 : ℝ) * ((f17 w) * (cut46 w))))))) + (((((321 / 10000 : ℝ) * ((f18 w) * (f20 w)) + (913 / 10000 : ℝ) * ((f19 w) * (f19 w))) + ((711 / 5000 : ℝ) * ((f19 w) * (f20 w)) + ((583 / 2000 : ℝ) * ((f19 w) * (cut45 w)) + (783 / 10000 : ℝ) * ((f19 w) * (cut46 w))))) + (((3341 / 10000 : ℝ) * ((f19 w) * ((-(cut49 w)))) + (379 / 5000 : ℝ) * ((f20 w) * (cut45 w))) + ((459 / 10000 : ℝ) * ((f20 w) * (cut46 w)) + ((29 / 2500 : ℝ) * ((f20 w) * ((-(cut48 w)))) + (113 / 400 : ℝ) * (((-(cut0 w))) * ((-(cut0 w)))))))) + ((((29 / 50 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (2967 / 10000 : ℝ) * (((-(cut0 w))) * (cut46 w))) + ((279 / 2500 : ℝ) * (((-(cut0 w))) * ((-(cut49 w)))) + ((881 / 10000 : ℝ) * ((cut46 w) * ((-(cut49 w)))) + (154 / 625 : ℝ) * (((-(cut49 w))) * ((-(cut49 w))))))) + (((117 / 160000 : ℝ) * (w 0 * w 0) + ((117 / 80000 : ℝ) * (w 0 * w 1) + (111 / 80000 : ℝ) * (w 0 * w 2))) + ((111 / 80000 : ℝ) * (w 0 * w 3) + ((53 / 40000 : ℝ) * (w 0 * w 4) + (107 / 80000 : ℝ) * (w 0 * w 5)))))))) + (((((((11 / 8000 : ℝ) * (w 0 * w 6) + (97 / 80000 : ℝ) * (w 0 * w 7)) + ((7 / 5000 : ℝ) * (w 0 * w 8) + ((103 / 80000 : ℝ) * (w 0 * w 9) + (1 / 800 : ℝ) * (w 0 * w 10)))) + (((111 / 80000 : ℝ) * (w 0 * w 11) + (51 / 40000 : ℝ) * (w 0 * w 12)) + ((117 / 160000 : ℝ) * (w 1 * w 1) + ((111 / 80000 : ℝ) * (w 1 * w 2) + (111 / 80000 : ℝ) * (w 1 * w 3))))) + ((((53 / 40000 : ℝ) * (w 1 * w 4) + (107 / 80000 : ℝ) * (w 1 * w 5)) + ((11 / 8000 : ℝ) * (w 1 * w 6) + ((97 / 80000 : ℝ) * (w 1 * w 7) + (13 / 10000 : ℝ) * (w 1 * w 8)))) + (((111 / 80000 : ℝ) * (w 1 * w 9) + ((1 / 800 : ℝ) * (w 1 * w 10) + (111 / 80000 : ℝ) * (w 1 * w 11))) + ((51 / 40000 : ℝ) * (w 1 * w 12) + ((121 / 160000 : ℝ) * (w 2 * w 2) + (121 / 80000 : ℝ) * (w 2 * w 3)))))) + (((((29 / 20000 : ℝ) * (w 2 * w 4) + (109 / 80000 : ℝ) * (w 2 * w 5)) + ((3 / 2500 : ℝ) * (w 2 * w 6) + ((99 / 80000 : ℝ) * (w 2 * w 7) + (53 / 40000 : ℝ) * (w 2 * w 8)))) + (((113 / 80000 : ℝ) * (w 2 * w 9) + (11 / 8000 : ℝ) * (w 2 * w 10)) + ((89 / 80000 : ℝ) * (w 2 * w 11) + ((7 / 5000 : ℝ) * (w 2 * w 12) + (121 / 160000 : ℝ) * (w 3 * w 3))))) + ((((29 / 20000 : ℝ) * (w 3 * w 4) + (101 / 80000 : ℝ) * (w 3 * w 5)) + ((3 / 2500 : ℝ) * (w 3 * w 6) + ((99 / 80000 : ℝ) * (w 3 * w 7) + (53 / 40000 : ℝ) * (w 3 * w 8)))) + (((113 / 80000 : ℝ) * (w 3 * w 9) + ((11 / 8000 : ℝ) * (w 3 * w 10) + (89 / 80000 : ℝ) * (w 3 * w 11))) + ((7 / 5000 : ℝ) * (w 3 * w 12) + ((111 / 160000 : ℝ) * (w 4 * w 4) + (7 / 5000 : ℝ) * (w 4 * w 5))))))) + ((((((107 / 80000 : ℝ) * (w 4 * w 6) + (51 / 40000 : ℝ) * (w 4 * w 7)) + ((117 / 80000 : ℝ) * (w 4 * w 8) + ((27 / 20000 : ℝ) * (w 4 * w 9) + (113 / 80000 : ℝ) * (w 4 * w 10)))) + (((23 / 20000 : ℝ) * (w 4 * w 11) + (107 / 80000 : ℝ) * (w 4 * w 12)) + ((113 / 160000 : ℝ) * (w 5 * w 5) + ((27 / 20000 : ℝ) * (w 5 * w 6) + (119 / 80000 : ℝ) * (w 5 * w 7))))) + ((((11 / 8000 : ℝ) * (w 5 * w 8) + (101 / 80000 : ℝ) * (w 5 * w 9)) + ((57 / 40000 : ℝ) * (w 5 * w 10) + ((109 / 80000 : ℝ) * (w 5 * w 11) + (27 / 20000 : ℝ) * (w 5 * w 12)))) + (((119 / 160000 : ℝ) * (w 6 * w 6) + ((57 / 40000 : ℝ) * (w 6 * w 7) + (113 / 80000 : ℝ) * (w 6 * w 8))) + ((13 / 10000 : ℝ) * (w 6 * w 9) + ((109 / 80000 : ℝ) * (w 6 * w 10) + (3 / 2000 : ℝ) * (w 6 * w 11)))))) + (((((111 / 80000 : ℝ) * (w 6 * w 12) + (1 / 1280 : ℝ) * (w 7 * w 7)) + ((1 / 800 : ℝ) * (w 7 * w 8) + ((107 / 80000 : ℝ) * (w 7 * w 9) + (3 / 2000 : ℝ) * (w 7 * w 10)))) + (((23 / 16000 : ℝ) * (w 7 * w 11) + ((57 / 40000 : ℝ) * (w 7 * w 12) + (107 / 160000 : ℝ) * (w 8 * w 8))) + ((53 / 40000 : ℝ) * (w 8 * w 9) + ((111 / 80000 : ℝ) * (w 8 * w 10) + (57 / 40000 : ℝ) * (w 8 * w 11))))) + ((((113 / 80000 : ℝ) * (w 8 * w 12) + (121 / 160000 : ℝ) * (w 9 * w 9)) + ((11 / 8000 : ℝ) * (w 9 * w 10) + ((21 / 16000 : ℝ) * (w 9 * w 11) + (7 / 5000 : ℝ) * (w 9 * w 12)))) + (((23 / 32000 : ℝ) * (w 10 * w 10) + ((47 / 40000 : ℝ) * (w 10 * w 11) + (109 / 80000 : ℝ) * (w 10 * w 12))) + ((137 / 160000 : ℝ) * (w 11 * w 11) + ((13 / 10000 : ℝ) * (w 11 * w 12) + (103 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (mul_nonneg (by norm_num) (mul_nonneg h1 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h18)) (mul_nonneg (by norm_num) (mul_nonneg h4 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h25)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (mul_nonneg (by norm_num) (mul_nonneg h6 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h33)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h16 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h36)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h22)) (mul_nonneg (by norm_num) (mul_nonneg h22 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h32)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h39)) (mul_nonneg (by norm_num) (mul_nonneg h39 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, take061_0, take061_1, take061_2, take061_3, take061_4, take061_5, take061_6, take061_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take061_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take061_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take061_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take061_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take061_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take061_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take061_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take061_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell061
end E128Session82f0.QFull
