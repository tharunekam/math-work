import E128Session82f0.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0

def take007_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take007_1 (w : W) : W := fun i => match i.val with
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

def take007_2 (w : W) : W := fun i => match i.val with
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

def take007_3 (w : W) : W := fun i => match i.val with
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

def take007_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take007_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take007_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take007_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell007 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (_h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (_h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (_h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (_h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut2 w)))
    (_h37 : 0 ≤ (-(cut3 w)))
    (_h38 : 0 ≤ (-(cut4 w)))
    (_h39 : 0 ≤ (-(cut5 w)))
    (_h40 : 0 ≤ (-(cut6 w)))
    (_h41 : 0 ≤ (-(cut7 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut7 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take007_0 w i ∧ take007_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take007_0 w) = mass w / 2 := by
    norm_num [mass, take007_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take007_1 w i ∧ take007_1 w i ≤ w i := by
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
  have mass1 : mass (take007_1 w) = mass w / 2 := by
    norm_num [mass, take007_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take007_2 w i ∧ take007_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take007_2 w) = mass w / 2 := by
    norm_num [mass, take007_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f14 w))) + (((3 / 4 : ℝ) * (f18 w) + (1 / 4 : ℝ) * (f20 w)) + ((1 / 4 : ℝ) * ((-(cut7 w))) + (1 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take007_3 w i ∧ take007_3 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take007_3 w) = mass w / 2 := by
    norm_num [mass, take007_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut7 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take007_4 w i ∧ take007_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take007_4 w) = mass w / 2 := by
    norm_num [mass, take007_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut7 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + (f18 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap5 : ∀ i, 0 ≤ take007_5 w i ∧ take007_5 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take007_5 w) = mass w / 2 := by
    norm_num [mass, take007_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut5 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + (f6 w + ((1 / 2 : ℝ) * (f8 w) + (3 / 2 : ℝ) * (f10 w)))) + (((1 / 2 : ℝ) * (f15 w) + (1 / 4 : ℝ) * (f18 w)) + ((1 / 2 : ℝ) * (f19 w) + ((1 / 4 : ℝ) * (f20 w) + (3 / 4 : ℝ) * ((-(cut7 w))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap6 : ∀ i, 0 ≤ take007_6 w i ∧ take007_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take007_6 w) = mass w / 2 := by
    norm_num [mass, take007_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut4 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap7 : ∀ i, 0 ≤ take007_7 w i ∧ take007_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take007_7 w) = mass w / 2 := by
    norm_num [mass, take007_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((57 / 250 : ℝ) * (energy (take007_0 w)) + (19 / 250 : ℝ) * (energy (take007_1 w))) + ((99 / 1000 : ℝ) * (energy (take007_2 w)) + (87 / 250 : ℝ) * (energy (take007_3 w)))) + (((113 / 1000 : ℝ) * (energy (take007_4 w)) + (3 / 125 : ℝ) * (energy (take007_5 w))) + ((11 / 500 : ℝ) * (energy (take007_6 w)) + (9 / 100 : ℝ) * (energy (take007_7 w))))) := by
    calc
      0 ≤ ((((((((7 / 200 : ℝ) * ((w 0) * (f8 w)) + (9 / 500 : ℝ) * ((w 0) * (f10 w))) + ((11 / 500 : ℝ) * ((w 2) * (f1 w)) + ((7 / 50 : ℝ) * ((w 2) * (f2 w)) + (13 / 250 : ℝ) * ((w 2) * (f7 w))))) + (((17 / 250 : ℝ) * ((w 2) * (f9 w)) + (53 / 1000 : ℝ) * ((w 5) * (f1 w))) + ((27 / 125 : ℝ) * ((w 5) * (f5 w)) + ((13 / 250 : ℝ) * ((w 6) * (f2 w)) + (1 / 10 : ℝ) * ((w 8) * (f2 w)))))) + ((((19 / 250 : ℝ) * ((w 9) * (f10 w)) + (267 / 500 : ℝ) * ((w 12) * (f2 w))) + ((93 / 500 : ℝ) * ((f1 w) * (f6 w)) + ((461 / 1000 : ℝ) * ((f1 w) * (f14 w)) + (73 / 1000 : ℝ) * ((f1 w) * (f15 w))))) + (((63 / 250 : ℝ) * ((f1 w) * (f20 w)) + ((57 / 125 : ℝ) * ((f2 w) * (f7 w)) + (319 / 1000 : ℝ) * ((f2 w) * (f9 w)))) + ((97 / 1000 : ℝ) * ((f2 w) * (f13 w)) + ((102 / 125 : ℝ) * ((f2 w) * (f16 w)) + (59 / 500 : ℝ) * ((f2 w) * (f19 w))))))) + (((((379 / 1000 : ℝ) * ((f2 w) * (f20 w)) + (11 / 100 : ℝ) * ((f2 w) * (cut0 w))) + ((11 / 1000 : ℝ) * ((f2 w) * ((-(cut3 w)))) + ((287 / 500 : ℝ) * ((f2 w) * ((-(cut5 w)))) + (83 / 200 : ℝ) * ((f3 w) * (f6 w))))) + (((519 / 1000 : ℝ) * ((f3 w) * (f19 w)) + ((89 / 1000 : ℝ) * ((f3 w) * ((-(cut7 w)))) + (11 / 500 : ℝ) * ((f4 w) * (f6 w)))) + ((151 / 1000 : ℝ) * ((f4 w) * (f10 w)) + ((3 / 50 : ℝ) * ((f4 w) * (f19 w)) + (16 / 125 : ℝ) * ((f5 w) * (f8 w)))))) + ((((7 / 500 : ℝ) * ((f5 w) * (f10 w)) + (21 / 250 : ℝ) * ((f5 w) * (f13 w))) + ((69 / 1000 : ℝ) * ((f5 w) * (f15 w)) + ((71 / 500 : ℝ) * ((f6 w) * (f6 w)) + (367 / 1000 : ℝ) * ((f6 w) * (f9 w))))) + (((71 / 250 : ℝ) * ((f6 w) * (f16 w)) + ((41 / 250 : ℝ) * ((f6 w) * ((-(cut5 w)))) + (57 / 125 : ℝ) * ((f7 w) * (f7 w)))) + ((1 / 200 : ℝ) * ((f7 w) * (f13 w)) + ((539 / 500 : ℝ) * ((f7 w) * (f19 w)) + (9 / 40 : ℝ) * ((f7 w) * ((-(cut7 w)))))))))) + ((((((233 / 1000 : ℝ) * ((f8 w) * (f11 w)) + (129 / 1000 : ℝ) * ((f8 w) * (f12 w))) + ((23 / 1000 : ℝ) * ((f8 w) * (f17 w)) + ((7 / 40 : ℝ) * ((f8 w) * (f18 w)) + (19 / 200 : ℝ) * ((f8 w) * (f20 w))))) + (((19 / 250 : ℝ) * ((f8 w) * (cut0 w)) + (3 / 200 : ℝ) * ((f8 w) * ((-(cut1 w))))) + ((169 / 1000 : ℝ) * ((f8 w) * ((-(cut2 w)))) + ((747 / 1000 : ℝ) * ((f9 w) * (f10 w)) + (187 / 500 : ℝ) * ((f9 w) * (f13 w)))))) + ((((23 / 250 : ℝ) * ((f9 w) * (f17 w)) + (221 / 500 : ℝ) * ((f9 w) * (f19 w))) + ((51 / 1000 : ℝ) * ((f9 w) * (f20 w)) + ((4 / 125 : ℝ) * ((f9 w) * ((-(cut7 w)))) + (151 / 1000 : ℝ) * ((f10 w) * (f12 w))))) + (((201 / 500 : ℝ) * ((f10 w) * (f16 w)) + ((27 / 250 : ℝ) * ((f10 w) * (f18 w)) + (509 / 1000 : ℝ) * ((f10 w) * (f20 w)))) + ((83 / 1000 : ℝ) * ((f10 w) * ((-(cut4 w)))) + ((359 / 1000 : ℝ) * ((f10 w) * ((-(cut5 w)))) + (17 / 200 : ℝ) * ((f10 w) * ((-(cut7 w))))))))) + (((((7 / 1000 : ℝ) * ((f13 w) * (f17 w)) + (43 / 100 : ℝ) * ((f13 w) * (f18 w))) + ((121 / 500 : ℝ) * ((f13 w) * ((-(cut7 w)))) + ((153 / 1000 : ℝ) * ((f15 w) * (f15 w)) + (19 / 1000 : ℝ) * ((f15 w) * (f18 w))))) + (((7 / 1000 : ℝ) * ((f15 w) * (cut0 w)) + ((3 / 25 : ℝ) * ((f16 w) * (f16 w)) + (11 / 500 : ℝ) * ((f16 w) * (f17 w)))) + ((399 / 1000 : ℝ) * ((f16 w) * (f19 w)) + ((111 / 1000 : ℝ) * ((f16 w) * ((-(cut7 w)))) + (53 / 1000 : ℝ) * ((f17 w) * ((-(cut5 w)))))))) + ((((309 / 1000 : ℝ) * ((f18 w) * (f19 w)) + (23 / 40 : ℝ) * ((f19 w) * (f19 w))) + ((271 / 1000 : ℝ) * ((f19 w) * (f20 w)) + ((257 / 1000 : ℝ) * ((f19 w) * ((-(cut2 w)))) + (83 / 1000 : ℝ) * ((cut0 w) * ((-(cut7 w))))))) + (((79 / 1000 : ℝ) * (((-(cut2 w))) * ((-(cut7 w)))) + ((34 / 125 : ℝ) * (((-(cut5 w))) * ((-(cut7 w)))) + (147 / 62500 : ℝ) * (w 0 * w 0))) + ((513 / 125000 : ℝ) * (w 0 * w 1) + ((46 / 15625 : ℝ) * (w 0 * w 2) + (113 / 125000 : ℝ) * (w 0 * w 3)))))))) + (((((((159 / 62500 : ℝ) * (w 0 * w 4) + (691 / 250000 : ℝ) * (w 0 * w 5)) + ((1051 / 250000 : ℝ) * (w 0 * w 6) + ((443 / 125000 : ℝ) * (w 0 * w 7) + (1501 / 250000 : ℝ) * (w 0 * w 8)))) + (((1011 / 250000 : ℝ) * (w 0 * w 9) + (393 / 125000 : ℝ) * (w 0 * w 10)) + ((117 / 31250 : ℝ) * (w 0 * w 11) + ((239 / 62500 : ℝ) * (w 0 * w 12) + (47 / 62500 : ℝ) * (w 1 * w 1))))) + ((((293 / 125000 : ℝ) * (w 1 * w 2) + (413 / 125000 : ℝ) * (w 1 * w 3)) + ((309 / 62500 : ℝ) * (w 1 * w 4) + ((1291 / 250000 : ℝ) * (w 1 * w 5) + (1151 / 250000 : ℝ) * (w 1 * w 6)))) + (((309 / 62500 : ℝ) * (w 1 * w 7) + ((601 / 250000 : ℝ) * (w 1 * w 8) + (1111 / 250000 : ℝ) * (w 1 * w 9))) + ((693 / 125000 : ℝ) * (w 1 * w 10) + ((393 / 125000 : ℝ) * (w 1 * w 11) + (403 / 125000 : ℝ) * (w 1 * w 12)))))) + (((((81 / 31250 : ℝ) * (w 2 * w 2) + (96 / 15625 : ℝ) * (w 2 * w 3)) + ((723 / 125000 : ℝ) * (w 2 * w 4) + ((1251 / 250000 : ℝ) * (w 2 * w 5) + (611 / 250000 : ℝ) * (w 2 * w 6)))) + (((299 / 62500 : ℝ) * (w 2 * w 7) + ((561 / 250000 : ℝ) * (w 2 * w 8) + (821 / 250000 : ℝ) * (w 2 * w 9))) + ((673 / 125000 : ℝ) * (w 2 * w 10) + ((31 / 15625 : ℝ) * (w 2 * w 11) + (633 / 125000 : ℝ) * (w 2 * w 12))))) + ((((111 / 31250 : ℝ) * (w 3 * w 3) + (359 / 62500 : ℝ) * (w 3 * w 4)) + ((991 / 250000 : ℝ) * (w 3 * w 5) + ((351 / 250000 : ℝ) * (w 3 * w 6) + (593 / 125000 : ℝ) * (w 3 * w 7)))) + (((301 / 250000 : ℝ) * (w 3 * w 8) + ((811 / 250000 : ℝ) * (w 3 * w 9) + (167 / 31250 : ℝ) * (w 3 * w 10))) + ((243 / 125000 : ℝ) * (w 3 * w 11) + ((157 / 31250 : ℝ) * (w 3 * w 12) + (137 / 62500 : ℝ) * (w 4 * w 4))))))) + ((((((651 / 250000 : ℝ) * (w 4 * w 5) + (511 / 250000 : ℝ) * (w 4 * w 6)) + ((137 / 31250 : ℝ) * (w 4 * w 7) + ((461 / 250000 : ℝ) * (w 4 * w 8) + (971 / 250000 : ℝ) * (w 4 * w 9)))) + (((373 / 125000 : ℝ) * (w 4 * w 10) + ((56 / 15625 : ℝ) * (w 4 * w 11) + (229 / 62500 : ℝ) * (w 4 * w 12))) + ((603 / 250000 : ℝ) * (w 5 * w 5) + ((533 / 125000 : ℝ) * (w 5 * w 6) + (651 / 250000 : ℝ) * (w 5 * w 7))))) + ((((383 / 125000 : ℝ) * (w 5 * w 8) + (97 / 31250 : ℝ) * (w 5 * w 9)) + ((801 / 250000 : ℝ) * (w 5 * w 10) + ((951 / 250000 : ℝ) * (w 5 * w 11) + (971 / 250000 : ℝ) * (w 5 * w 12)))) + (((713 / 250000 : ℝ) * (w 6 * w 6) + ((511 / 250000 : ℝ) * (w 6 * w 7) + (813 / 125000 : ℝ) * (w 6 * w 8))) + ((443 / 125000 : ℝ) * (w 6 * w 9) + ((661 / 250000 : ℝ) * (w 6 * w 10) + (1061 / 250000 : ℝ) * (w 6 * w 11)))))) + (((((831 / 250000 : ℝ) * (w 6 * w 12) + (137 / 62500 : ℝ) * (w 7 * w 7)) + ((461 / 250000 : ℝ) * (w 7 * w 8) + ((971 / 250000 : ℝ) * (w 7 * w 9) + (373 / 125000 : ℝ) * (w 7 * w 10)))) + (((573 / 125000 : ℝ) * (w 7 * w 11) + ((333 / 125000 : ℝ) * (w 7 * w 12) + (913 / 250000 : ℝ) * (w 8 * w 8))) + ((209 / 62500 : ℝ) * (w 8 * w 9) + ((861 / 250000 : ℝ) * (w 8 * w 10) + (1011 / 250000 : ℝ) * (w 8 * w 11))))) + ((((1031 / 250000 : ℝ) * (w 8 * w 12) + (423 / 250000 : ℝ) * (w 9 * w 9)) + ((871 / 250000 : ℝ) * (w 9 * w 10) + ((1021 / 250000 : ℝ) * (w 9 * w 11) + (791 / 250000 : ℝ) * (w 9 * w 12)))) + (((28 / 15625 : ℝ) * (w 10 * w 10) + ((199 / 62500 : ℝ) * (w 10 * w 11) + (533 / 125000 : ℝ) * (w 10 * w 12))) + ((299 / 125000 : ℝ) * (w 11 * w 11) + ((179 / 62500 : ℝ) * (w 11 * w 12) + (309 / 125000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take007_0, take007_1, take007_2, take007_3, take007_4, take007_5, take007_6, take007_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take007_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take007_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take007_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take007_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take007_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take007_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take007_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take007_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell007
end E128Session82f0
