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

def take128_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))
  | _ => 0

def take128_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))

def take128_2 (w : W) : W := fun i => match i.val with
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

def take128_3 (w : W) : W := fun i => match i.val with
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

def take128_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take128_5 (w : W) : W := fun i => match i.val with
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

def take128_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take128_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

theorem cell128 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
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
    (h24 : 0 ≤ f11 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (_h37 : 0 ≤ (-(cut84 w)))
    (_h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ (-(cut121 w)))
    (h41 : 0 ≤ (-(cut127 w)))
    (h42 : 0 ≤ cut128 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9))) := by
    calc
      0 ≤ (((3 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f13 w))) + ((1 / 2 : ℝ) * ((-(cut121 w))) + ((1 / 2 : ℝ) * (cut128 w) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap0 : ∀ i, 0 ≤ take128_0 w i ∧ take128_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take128_0 w) = mass w / 2 := by
    norm_num [mass, take128_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f8 w + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * ((-(cut0 w))) + (1 / 2 : ℝ) * ((-(cut45 w)))) + ((1 / 2 : ℝ) * ((-(cut121 w))) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f16 w)) + ((-(cut121 w)) + (cut128 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap1 : ∀ i, 0 ≤ take128_1 w i ∧ take128_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take128_1 w) = mass w / 2 := by
    norm_num [mass, take128_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f19 w)) + ((-(cut76 w)) + (cut128 w + w 1))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap2 : ∀ i, 0 ≤ take128_2 w i ∧ take128_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass2 : mass (take128_2 w) = mass w / 2 := by
    norm_num [mass, take128_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut76 w)) + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap3 : ∀ i, 0 ≤ take128_3 w i ∧ take128_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take128_3 w) = mass w / 2 := by
    norm_num [mass, take128_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + (w 1 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f16 w)) + ((-(cut121 w)) + (cut128 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap4 : ∀ i, 0 ≤ take128_4 w i ∧ take128_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take128_4 w) = mass w / 2 := by
    norm_num [mass, take128_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi5 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap5 : ∀ i, 0 ≤ take128_5 w i ∧ take128_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take128_5 w) = mass w / 2 := by
    norm_num [mass, take128_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f8 w) + (3 / 2 : ℝ) * (f10 w))) + ((f19 w + (1 / 2 : ℝ) * ((-(cut76 w)))) + ((1 / 2 : ℝ) * (cut128 w) + (1 / 2 : ℝ) * (w 6)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap6 : ∀ i, 0 ≤ take128_6 w i ∧ take128_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take128_6 w) = mass w / 2 := by
    norm_num [mass, take128_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (((3 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f13 w))) + ((1 / 2 : ℝ) * ((-(cut121 w))) + ((1 / 2 : ℝ) * (cut128 w) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128] ; ring
  have cap7 : ∀ i, 0 ≤ take128_7 w i ∧ take128_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take128_7 w) = mass w / 2 := by
    norm_num [mass, take128_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((41 / 1000 : ℝ) * (energy (take128_0 w)) + (38 / 125 : ℝ) * (energy (take128_1 w))) + ((18 / 125 : ℝ) * (energy (take128_2 w)) + (169 / 1000 : ℝ) * (energy (take128_3 w)))) + (((1 / 40 : ℝ) * (energy (take128_4 w)) + (2 / 25 : ℝ) * (energy (take128_5 w))) + ((9 / 100 : ℝ) * (energy (take128_6 w)) + (147 / 1000 : ℝ) * (energy (take128_7 w))))) := by
    calc
      0 ≤ ((((((((159 / 1000 : ℝ) * ((w 1) * (f6 w)) + (41 / 1000 : ℝ) * ((w 2) * (f10 w))) + ((11 / 200 : ℝ) * ((w 4) * (f1 w)) + ((49 / 1000 : ℝ) * ((w 4) * (f6 w)) + (23 / 200 : ℝ) * ((w 4) * (f17 w))))) + (((167 / 500 : ℝ) * ((w 4) * (f19 w)) + (3 / 500 : ℝ) * ((w 4) * ((-(cut127 w))))) + ((39 / 125 : ℝ) * ((w 4) * (cut128 w)) + ((157 / 1000 : ℝ) * ((w 5) * (f2 w)) + (1 / 100 : ℝ) * ((w 5) * ((-(cut45 w)))))))) + ((((117 / 1000 : ℝ) * ((w 6) * (cut128 w)) + (51 / 1000 : ℝ) * ((w 10) * (f13 w))) + ((3 / 25 : ℝ) * ((w 10) * (f17 w)) + ((119 / 1000 : ℝ) * ((w 10) * (cut128 w)) + (67 / 200 : ℝ) * ((w 11) * (f2 w))))) + (((17 / 100 : ℝ) * ((f0 w) * (f20 w)) + (47 / 125 : ℝ) * ((f1 w) * (f10 w))) + ((3 / 200 : ℝ) * ((f1 w) * ((-(cut45 w)))) + ((59 / 500 : ℝ) * ((f2 w) * (f3 w)) + (129 / 1000 : ℝ) * ((f2 w) * (f5 w))))))) + (((((14 / 125 : ℝ) * ((f2 w) * (f10 w)) + (53 / 200 : ℝ) * ((f2 w) * (f12 w))) + ((11 / 25 : ℝ) * ((f2 w) * (f13 w)) + ((157 / 500 : ℝ) * ((f2 w) * (f17 w)) + (241 / 500 : ℝ) * ((f2 w) * (f19 w))))) + (((259 / 1000 : ℝ) * ((f2 w) * (f20 w)) + (7 / 20 : ℝ) * ((f2 w) * ((-(cut0 w))))) + ((569 / 1000 : ℝ) * ((f2 w) * ((-(cut121 w)))) + ((51 / 1000 : ℝ) * ((f3 w) * (f10 w)) + (139 / 1000 : ℝ) * ((f4 w) * (cut128 w)))))) + ((((4 / 125 : ℝ) * ((f6 w) * (f13 w)) + (49 / 1000 : ℝ) * ((f6 w) * (f15 w))) + ((49 / 1000 : ℝ) * ((f6 w) * (f17 w)) + ((2 / 25 : ℝ) * ((f6 w) * (f19 w)) + (31 / 1000 : ℝ) * ((f6 w) * (cut128 w))))) + (((17 / 100 : ℝ) * ((f8 w) * (f12 w)) + ((177 / 1000 : ℝ) * ((f8 w) * (f16 w)) + (2 / 25 : ℝ) * ((f8 w) * (f18 w)))) + ((451 / 1000 : ℝ) * ((f8 w) * (f20 w)) + ((19 / 1000 : ℝ) * ((f8 w) * ((-(cut121 w)))) + (87 / 1000 : ℝ) * ((f9 w) * (f13 w)))))))) + ((((((19 / 100 : ℝ) * ((f9 w) * (cut128 w)) + (61 / 100 : ℝ) * ((f10 w) * (f11 w))) + ((77 / 200 : ℝ) * ((f10 w) * (f13 w)) + ((107 / 500 : ℝ) * ((f10 w) * (f14 w)) + (87 / 250 : ℝ) * ((f10 w) * (f17 w))))) + (((343 / 1000 : ℝ) * ((f10 w) * (f18 w)) + (487 / 1000 : ℝ) * ((f10 w) * (f19 w))) + ((9 / 500 : ℝ) * ((f10 w) * (f20 w)) + ((6 / 125 : ℝ) * ((f10 w) * ((-(cut121 w)))) + (39 / 125 : ℝ) * ((f11 w) * ((-(cut45 w)))))))) + ((((69 / 200 : ℝ) * ((f12 w) * ((-(cut121 w)))) + (8 / 25 : ℝ) * ((f13 w) * (f19 w))) + ((103 / 250 : ℝ) * ((f13 w) * ((-(cut45 w)))) + ((4 / 125 : ℝ) * ((f13 w) * ((-(cut76 w)))) + (9 / 125 : ℝ) * ((f13 w) * ((-(cut121 w))))))) + (((23 / 1000 : ℝ) * ((f15 w) * (f20 w)) + ((9 / 25 : ℝ) * ((f16 w) * ((-(cut45 w)))) + (267 / 500 : ℝ) * ((f16 w) * ((-(cut121 w)))))) + ((279 / 500 : ℝ) * ((f17 w) * (f19 w)) + ((17 / 100 : ℝ) * ((f17 w) * ((-(cut45 w)))) + (2 / 25 : ℝ) * ((f18 w) * ((-(cut45 w))))))))) + (((((87 / 1000 : ℝ) * ((f18 w) * (cut128 w)) + (151 / 500 : ℝ) * ((f19 w) * (f19 w))) + ((6 / 125 : ℝ) * ((f19 w) * ((-(cut45 w)))) + ((13 / 500 : ℝ) * ((f19 w) * (cut128 w)) + (193 / 1000 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((26 / 125 : ℝ) * ((f20 w) * ((-(cut45 w)))) + (271 / 500 : ℝ) * ((f20 w) * ((-(cut121 w))))) + ((267 / 1000 : ℝ) * (((-(cut0 w))) * (cut128 w)) + ((49 / 1000 : ℝ) * (((-(cut76 w))) * ((-(cut127 w)))) + (257 / 500 : ℝ) * (((-(cut121 w))) * ((-(cut121 w)))))))) + ((((3 / 500 : ℝ) * (((-(cut121 w))) * ((-(cut127 w)))) + (319 / 1000 : ℝ) * (((-(cut121 w))) * (cut128 w))) + ((31 / 1000 : ℝ) * (((-(cut127 w))) * (cut128 w)) + ((111 / 32000 : ℝ) * (w 0 * w 0) + (107 / 16000 : ℝ) * (w 0 * w 1)))) + (((101 / 16000 : ℝ) * (w 0 * w 2) + ((119 / 16000 : ℝ) * (w 0 * w 3) + (119 / 16000 : ℝ) * (w 0 * w 4))) + ((101 / 16000 : ℝ) * (w 0 * w 5) + ((131 / 16000 : ℝ) * (w 0 * w 6) + (117 / 16000 : ℝ) * (w 0 * w 7)))))))) + (((((((123 / 16000 : ℝ) * (w 0 * w 8) + (93 / 16000 : ℝ) * (w 0 * w 9)) + ((101 / 16000 : ℝ) * (w 0 * w 10) + ((1 / 128 : ℝ) * (w 0 * w 11) + (93 / 16000 : ℝ) * (w 0 * w 12)))) + (((103 / 32000 : ℝ) * (w 1 * w 1) + (113 / 16000 : ℝ) * (w 1 * w 2)) + ((99 / 16000 : ℝ) * (w 1 * w 3) + ((147 / 16000 : ℝ) * (w 1 * w 4) + (97 / 16000 : ℝ) * (w 1 * w 5))))) + ((((19 / 3200 : ℝ) * (w 1 * w 6) + (29 / 3200 : ℝ) * (w 1 * w 7)) + ((103 / 16000 : ℝ) * (w 1 * w 8) + ((21 / 3200 : ℝ) * (w 1 * w 9) + (113 / 16000 : ℝ) * (w 1 * w 10)))) + (((21 / 3200 : ℝ) * (w 1 * w 11) + (89 / 16000 : ℝ) * (w 1 * w 12)) + ((123 / 32000 : ℝ) * (w 2 * w 2) + ((1 / 128 : ℝ) * (w 2 * w 3) + (109 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((123 / 16000 : ℝ) * (w 2 * w 5) + (89 / 16000 : ℝ) * (w 2 * w 6)) + ((107 / 16000 : ℝ) * (w 2 * w 7) + ((81 / 16000 : ℝ) * (w 2 * w 8) + (99 / 16000 : ℝ) * (w 2 * w 9)))) + (((123 / 16000 : ℝ) * (w 2 * w 10) + (99 / 16000 : ℝ) * (w 2 * w 11)) + ((23 / 3200 : ℝ) * (w 2 * w 12) + ((127 / 32000 : ℝ) * (w 3 * w 3) + (111 / 16000 : ℝ) * (w 3 * w 4))))) + ((((1 / 128 : ℝ) * (w 3 * w 5) + (91 / 16000 : ℝ) * (w 3 * w 6)) + ((109 / 16000 : ℝ) * (w 3 * w 7) + ((83 / 16000 : ℝ) * (w 3 * w 8) + (101 / 16000 : ℝ) * (w 3 * w 9)))) + (((109 / 16000 : ℝ) * (w 3 * w 10) + ((101 / 16000 : ℝ) * (w 3 * w 11) + (117 / 16000 : ℝ) * (w 3 * w 12))) + ((3743 / 32000 : ℝ) * (w 4 * w 4) + ((109 / 16000 : ℝ) * (w 4 * w 5) + (91 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((77 / 16000 : ℝ) * (w 4 * w 7) + (99 / 16000 : ℝ) * (w 4 * w 8)) + ((117 / 16000 : ℝ) * (w 4 * w 9) + ((2029 / 16000 : ℝ) * (w 4 * w 10) + (117 / 16000 : ℝ) * (w 4 * w 11)))) + (((133 / 16000 : ℝ) * (w 4 * w 12) + (91 / 32000 : ℝ) * (w 5 * w 5)) + ((21 / 3200 : ℝ) * (w 5 * w 6) + ((107 / 16000 : ℝ) * (w 5 * w 7) + (113 / 16000 : ℝ) * (w 5 * w 8))))) + ((((131 / 16000 : ℝ) * (w 5 * w 9) + (107 / 16000 : ℝ) * (w 5 * w 10)) + ((23 / 3200 : ℝ) * (w 5 * w 11) + ((23 / 3200 : ℝ) * (w 5 * w 12) + (119 / 32000 : ℝ) * (w 6 * w 6)))) + (((21 / 3200 : ℝ) * (w 6 * w 7) + ((127 / 16000 : ℝ) * (w 6 * w 8) + (129 / 16000 : ℝ) * (w 6 * w 9))) + ((121 / 16000 : ℝ) * (w 6 * w 10) + ((129 / 16000 : ℝ) * (w 6 * w 11) + (113 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((91 / 32000 : ℝ) * (w 7 * w 7) + (113 / 16000 : ℝ) * (w 7 * w 8)) + ((99 / 16000 : ℝ) * (w 7 * w 9) + ((107 / 16000 : ℝ) * (w 7 * w 10) + (23 / 3200 : ℝ) * (w 7 * w 11)))) + (((23 / 3200 : ℝ) * (w 7 * w 12) + (27 / 6400 : ℝ) * (w 8 * w 8)) + ((121 / 16000 : ℝ) * (w 8 * w 9) + ((129 / 16000 : ℝ) * (w 8 * w 10) + (137 / 16000 : ℝ) * (w 8 * w 11))))) + ((((21 / 3200 : ℝ) * (w 8 * w 12) + (3 / 1280 : ℝ) * (w 9 * w 9)) + ((23 / 3200 : ℝ) * (w 9 * w 10) + ((91 / 16000 : ℝ) * (w 9 * w 11) + (139 / 16000 : ℝ) * (w 9 * w 12)))) + (((123 / 32000 : ℝ) * (w 10 * w 10) + ((23 / 3200 : ℝ) * (w 10 * w 11) + (23 / 3200 : ℝ) * (w 10 * w 12))) + ((107 / 32000 : ℝ) * (w 11 * w 11) + ((107 / 16000 : ℝ) * (w 11 * w 12) + (107 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (mul_nonneg (by norm_num) (mul_nonneg h4 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (mul_nonneg (by norm_num) (mul_nonneg h4 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h42)) (mul_nonneg (by norm_num) (mul_nonneg h10 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h42)) (mul_nonneg (by norm_num) (mul_nonneg h11 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h26)) (mul_nonneg (by norm_num) (mul_nonneg h19 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h29)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h24))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h24 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, take128_0, take128_1, take128_2, take128_3, take128_4, take128_5, take128_6, take128_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take128_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take128_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take128_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take128_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take128_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take128_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take128_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take128_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell128
end E128Session82f0.QFull
