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

def take004_0 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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
  | _ => 0

def take004_1 (w : W) : W := fun i => match i.val with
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

def take004_2 (w : W) : W := fun i => match i.val with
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

def take004_3 (w : W) : W := fun i => match i.val with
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

def take004_4 (w : W) : W := fun i => match i.val with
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

def take004_5 (w : W) : W := fun i => match i.val with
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

def take004_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take004_7 (w : W) : W := fun i => match i.val with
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

def take004_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell004 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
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
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ cut3 w)
    (h38 : 0 ≤ (-(cut4 w)))
    (_h39 : 0 ≤ (-(cut5 w)))
    (h40 : 0 ≤ (-(cut6 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi0 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap0 : ∀ i, 0 ≤ take004_0 w i ∧ take004_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take004_0 w) = mass w / 2 := by
    norm_num [mass, take004_0] ; ring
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
  have cap1 : ∀ i, 0 ≤ take004_1 w i ∧ take004_1 w i ≤ w i := by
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
  have mass1 : mass (take004_1 w) = mass w / 2 := by
    norm_num [mass, take004_1] ; ring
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
  have cap2 : ∀ i, 0 ≤ take004_2 w i ∧ take004_2 w i ≤ w i := by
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
  have mass2 : mass (take004_2 w) = mass w / 2 := by
    norm_num [mass, take004_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f10 w)) + (f19 w + (cut0 w + (-(cut6 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap3 : ∀ i, 0 ≤ take004_3 w i ∧ take004_3 w i ≤ w i := by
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
  have mass3 : mass (take004_3 w) = mass w / 2 := by
    norm_num [mass, take004_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f10 w)) + (f19 w + (cut0 w + (-(cut6 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap4 : ∀ i, 0 ≤ take004_4 w i ∧ take004_4 w i ≤ w i := by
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
  have mass4 : mass (take004_4 w) = mass w / 2 := by
    norm_num [mass, take004_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut6 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap5 : ∀ i, 0 ≤ take004_5 w i ∧ take004_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take004_5 w) = mass w / 2 := by
    norm_num [mass, take004_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut6 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f5 w)) + ((1 / 2 : ℝ) * (f7 w) + ((1 / 2 : ℝ) * (f8 w) + (1 / 2 : ℝ) * (cut0 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap6 : ∀ i, 0 ≤ take004_6 w i ∧ take004_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take004_6 w) = mass w / 2 := by
    norm_num [mass, take004_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap7 : ∀ i, 0 ≤ take004_7 w i ∧ take004_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take004_7 w) = mass w / 2 := by
    norm_num [mass, take004_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * ((-(cut6 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6] ; ring
  have cap8 : ∀ i, 0 ≤ take004_8 w i ∧ take004_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take004_8 w) = mass w / 2 := by
    norm_num [mass, take004_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((147 / 10000 : ℝ) * (energy (take004_0 w)) + (111 / 1250 : ℝ) * (energy (take004_1 w))) + ((791 / 10000 : ℝ) * (energy (take004_2 w)) + (693 / 5000 : ℝ) * (energy (take004_3 w)))) + (((1073 / 10000 : ℝ) * (energy (take004_4 w)) + (2639 / 10000 : ℝ) * (energy (take004_5 w))) + ((573 / 10000 : ℝ) * (energy (take004_6 w)) + ((139 / 2000 : ℝ) * (energy (take004_7 w)) + (113 / 625 : ℝ) * (energy (take004_8 w)))))) := by
    calc
      0 ≤ ((((((((33 / 625 : ℝ) * ((w 2) * (f1 w)) + (4183 / 10000 : ℝ) * ((w 2) * (cut1 w))) + ((91 / 2500 : ℝ) * ((w 4) * (f1 w)) + ((31 / 2000 : ℝ) * ((w 4) * (f2 w)) + (1469 / 10000 : ℝ) * ((w 4) * (f9 w))))) + (((1469 / 10000 : ℝ) * ((w 4) * (f16 w)) + (171 / 10000 : ℝ) * ((w 4) * (cut0 w))) + ((174 / 625 : ℝ) * ((w 4) * ((-(cut6 w)))) + ((137 / 2500 : ℝ) * ((w 8) * (f2 w)) + (829 / 5000 : ℝ) * ((w 10) * (f10 w)))))) + ((((171 / 10000 : ℝ) * ((w 10) * (cut0 w)) + (4081 / 10000 : ℝ) * ((f0 w) * (f2 w))) + ((7 / 1000 : ℝ) * ((f0 w) * (f3 w)) + ((79 / 1250 : ℝ) * ((f0 w) * (f4 w)) + (2671 / 5000 : ℝ) * ((f0 w) * (f10 w))))) + (((751 / 2000 : ℝ) * ((f0 w) * (f15 w)) + ((229 / 5000 : ℝ) * ((f0 w) * (f17 w)) + (2081 / 10000 : ℝ) * ((f0 w) * (f19 w)))) + ((1 / 5 : ℝ) * ((f0 w) * (f20 w)) + ((91 / 10000 : ℝ) * ((f1 w) * (f2 w)) + (1897 / 10000 : ℝ) * ((f1 w) * (f7 w))))))) + (((((711 / 10000 : ℝ) * ((f1 w) * (f10 w)) + (2251 / 10000 : ℝ) * ((f1 w) * (f17 w))) + ((347 / 10000 : ℝ) * ((f1 w) * (f19 w)) + ((361 / 2000 : ℝ) * ((f1 w) * (f20 w)) + (837 / 10000 : ℝ) * ((f1 w) * (cut0 w))))) + (((361 / 2000 : ℝ) * ((f1 w) * (cut1 w)) + (31 / 2000 : ℝ) * ((f2 w) * (f2 w))) + ((1869 / 5000 : ℝ) * ((f2 w) * (f3 w)) + ((1167 / 5000 : ℝ) * ((f2 w) * (f4 w)) + (3909 / 10000 : ℝ) * ((f2 w) * (f9 w)))))) + ((((109 / 1000 : ℝ) * ((f2 w) * (f17 w)) + (169 / 5000 : ℝ) * ((f2 w) * (f18 w))) + ((347 / 1000 : ℝ) * ((f2 w) * ((-(cut4 w)))) + ((737 / 10000 : ℝ) * ((f2 w) * ((-(cut6 w)))) + (8843 / 10000 : ℝ) * ((f4 w) * (f10 w))))) + (((253 / 10000 : ℝ) * ((f4 w) * (f14 w)) + ((253 / 10000 : ℝ) * ((f4 w) * (f18 w)) + (693 / 2000 : ℝ) * ((f4 w) * (f19 w)))) + ((171 / 10000 : ℝ) * ((f4 w) * (cut1 w)) + ((1681 / 5000 : ℝ) * ((f4 w) * ((-(cut6 w)))) + (43 / 2500 : ℝ) * ((f5 w) * (f7 w)))))))) + ((((((273 / 10000 : ℝ) * ((f5 w) * (f8 w)) + (153 / 10000 : ℝ) * ((f5 w) * (f16 w))) + ((339 / 10000 : ℝ) * ((f5 w) * (f19 w)) + ((153 / 10000 : ℝ) * ((f5 w) * (cut1 w)) + (43 / 1250 : ℝ) * ((f5 w) * (cut3 w))))) + (((399 / 2000 : ℝ) * ((f8 w) * (f18 w)) + (303 / 1250 : ℝ) * ((f8 w) * (f20 w))) + ((81 / 500 : ℝ) * ((f8 w) * (cut0 w)) + ((303 / 1250 : ℝ) * ((f8 w) * (cut1 w)) + (1 / 625 : ℝ) * ((f9 w) * (f19 w)))))) + ((((291 / 10000 : ℝ) * ((f10 w) * (f14 w)) + (221 / 10000 : ℝ) * ((f10 w) * (f17 w))) + ((123 / 400 : ℝ) * ((f10 w) * (f18 w)) + ((17 / 1250 : ℝ) * ((f10 w) * (f19 w)) + (583 / 10000 : ℝ) * ((f10 w) * (cut1 w))))) + (((1083 / 5000 : ℝ) * ((f10 w) * (cut3 w)) + ((43 / 2500 : ℝ) * ((f14 w) * (f14 w)) + (16 / 625 : ℝ) * ((f14 w) * (f15 w)))) + ((379 / 10000 : ℝ) * ((f14 w) * (f17 w)) + ((13 / 400 : ℝ) * ((f14 w) * (cut0 w)) + (33 / 10000 : ℝ) * ((f15 w) * (f17 w))))))) + (((((1097 / 10000 : ℝ) * ((f15 w) * (f18 w)) + (1003 / 5000 : ℝ) * ((f15 w) * (cut0 w))) + ((109 / 1000 : ℝ) * ((f17 w) * (f17 w)) + ((379 / 10000 : ℝ) * ((f17 w) * (f18 w)) + (1481 / 10000 : ℝ) * ((f17 w) * (f19 w))))) + (((907 / 2000 : ℝ) * ((f17 w) * (cut0 w)) + (31 / 2000 : ℝ) * ((f19 w) * (cut1 w))) + ((122 / 625 : ℝ) * ((f19 w) * (cut3 w)) + ((487 / 2500 : ℝ) * ((f19 w) * ((-(cut4 w)))) + (79 / 2500 : ℝ) * ((f20 w) * (cut3 w)))))) + ((((739 / 10000 : ℝ) * ((cut0 w) * (cut0 w)) + (79 / 2500 : ℝ) * ((cut1 w) * (cut3 w))) + ((433 / 2500 : ℝ) * ((cut3 w) * (cut3 w)) + ((174 / 625 : ℝ) * (((-(cut4 w))) * ((-(cut6 w)))) + (513 / 10000 : ℝ) * (((-(cut6 w))) * ((-(cut6 w))))))) + (((197 / 160000 : ℝ) * (w 0 * w 0) + ((201 / 80000 : ℝ) * (w 0 * w 1) + (11 / 4000 : ℝ) * (w 0 * w 2))) + ((9 / 3200 : ℝ) * (w 0 * w 3) + ((43 / 16000 : ℝ) * (w 0 * w 4) + (213 / 80000 : ℝ) * (w 0 * w 5)))))))) + (((((((49 / 20000 : ℝ) * (w 0 * w 6) + (103 / 40000 : ℝ) * (w 0 * w 7)) + ((49 / 20000 : ℝ) * (w 0 * w 8) + ((217 / 80000 : ℝ) * (w 0 * w 9) + (213 / 80000 : ℝ) * (w 0 * w 10)))) + (((193 / 80000 : ℝ) * (w 0 * w 11) + (211 / 80000 : ℝ) * (w 0 * w 12)) + ((41 / 32000 : ℝ) * (w 1 * w 1) + ((7 / 2500 : ℝ) * (w 1 * w 2) + (221 / 80000 : ℝ) * (w 1 * w 3))))) + ((((219 / 80000 : ℝ) * (w 1 * w 4) + (209 / 80000 : ℝ) * (w 1 * w 5)) + ((1 / 400 : ℝ) * (w 1 * w 6) + ((21 / 8000 : ℝ) * (w 1 * w 7) + (1 / 400 : ℝ) * (w 1 * w 8)))) + (((213 / 80000 : ℝ) * (w 1 * w 9) + ((209 / 80000 : ℝ) * (w 1 * w 10) + (189 / 80000 : ℝ) * (w 1 * w 11))) + ((207 / 80000 : ℝ) * (w 1 * w 12) + ((211 / 160000 : ℝ) * (w 2 * w 2) + (13 / 5000 : ℝ) * (w 2 * w 3)))))) + (((((99 / 40000 : ℝ) * (w 2 * w 4) + (49 / 20000 : ℝ) * (w 2 * w 5)) + ((211 / 80000 : ℝ) * (w 2 * w 6) + ((197 / 80000 : ℝ) * (w 2 * w 7) + (211 / 80000 : ℝ) * (w 2 * w 8)))) + (((27 / 10000 : ℝ) * (w 2 * w 9) + (49 / 20000 : ℝ) * (w 2 * w 10)) + ((13 / 5000 : ℝ) * (w 2 * w 11) + ((101 / 40000 : ℝ) * (w 2 * w 12) + (41 / 32000 : ℝ) * (w 3 * w 3))))) + ((((203 / 80000 : ℝ) * (w 3 * w 4) + (201 / 80000 : ℝ) * (w 3 * w 5)) + ((13 / 5000 : ℝ) * (w 3 * w 6) + ((101 / 40000 : ℝ) * (w 3 * w 7) + (13 / 5000 : ℝ) * (w 3 * w 8)))) + (((213 / 80000 : ℝ) * (w 3 * w 9) + ((201 / 80000 : ℝ) * (w 3 * w 10) + (213 / 80000 : ℝ) * (w 3 * w 11))) + ((199 / 80000 : ℝ) * (w 3 * w 12) + ((201 / 160000 : ℝ) * (w 4 * w 4) + (207 / 80000 : ℝ) * (w 4 * w 5))))))) + ((((((107 / 40000 : ℝ) * (w 4 * w 6) + (13 / 5000 : ℝ) * (w 4 * w 7)) + ((103 / 40000 : ℝ) * (w 4 * w 8) + ((211 / 80000 : ℝ) * (w 4 * w 9) + (207 / 80000 : ℝ) * (w 4 * w 10)))) + (((211 / 80000 : ℝ) * (w 4 * w 11) + (41 / 16000 : ℝ) * (w 4 * w 12)) + ((213 / 160000 : ℝ) * (w 5 * w 5) + ((53 / 20000 : ℝ) * (w 5 * w 6) + (107 / 40000 : ℝ) * (w 5 * w 7))))) + ((((53 / 20000 : ℝ) * (w 5 * w 8) + (201 / 80000 : ℝ) * (w 5 * w 9)) + ((213 / 80000 : ℝ) * (w 5 * w 10) + ((217 / 80000 : ℝ) * (w 5 * w 11) + (211 / 80000 : ℝ) * (w 5 * w 12)))) + (((211 / 160000 : ℝ) * (w 6 * w 6) + ((221 / 80000 : ℝ) * (w 6 * w 7) + (211 / 80000 : ℝ) * (w 6 * w 8))) + ((13 / 5000 : ℝ) * (w 6 * w 9) + ((53 / 20000 : ℝ) * (w 6 * w 10) + (27 / 10000 : ℝ) * (w 6 * w 11)))))) + (((((101 / 40000 : ℝ) * (w 6 * w 12) + (43 / 32000 : ℝ) * (w 7 * w 7)) + ((213 / 80000 : ℝ) * (w 7 * w 8) + ((101 / 40000 : ℝ) * (w 7 * w 9) + (107 / 40000 : ℝ) * (w 7 * w 10)))) + (((109 / 40000 : ℝ) * (w 7 * w 11) + ((51 / 20000 : ℝ) * (w 7 * w 12) + (211 / 160000 : ℝ) * (w 8 * w 8))) + ((13 / 5000 : ℝ) * (w 8 * w 9) + ((53 / 20000 : ℝ) * (w 8 * w 10) + (27 / 10000 : ℝ) * (w 8 * w 11))))) + ((((101 / 40000 : ℝ) * (w 8 * w 12) + (41 / 32000 : ℝ) * (w 9 * w 9)) + ((201 / 80000 : ℝ) * (w 9 * w 10) + ((197 / 80000 : ℝ) * (w 9 * w 11) + (43 / 16000 : ℝ) * (w 9 * w 12)))) + (((213 / 160000 : ℝ) * (w 10 * w 10) + ((217 / 80000 : ℝ) * (w 10 * w 11) + (211 / 80000 : ℝ) * (w 10 * w 12))) + ((41 / 32000 : ℝ) * (w 11 * w 11) + ((223 / 80000 : ℝ) * (w 11 * w 12) + (209 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h14)) (mul_nonneg (by norm_num) (mul_nonneg h2 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h29)) (mul_nonneg (by norm_num) (mul_nonneg h4 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h34)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h17)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h30)) (mul_nonneg (by norm_num) (mul_nonneg h13 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h20))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h31)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h40)) (mul_nonneg (by norm_num) (mul_nonneg h18 h20)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (mul_nonneg (by norm_num) (mul_nonneg h27 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h28 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h34)) (mul_nonneg (by norm_num) (mul_nonneg h35 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, take004_0, take004_1, take004_2, take004_3, take004_4, take004_5, take004_6, take004_7, take004_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take004_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take004_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take004_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take004_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take004_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take004_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take004_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take004_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take004_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell004
end E128Session82f0.QFull
