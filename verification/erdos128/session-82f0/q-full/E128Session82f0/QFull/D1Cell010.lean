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

def take010_0 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take010_1 (w : W) : W := fun i => match i.val with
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

def take010_2 (w : W) : W := fun i => match i.val with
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

def take010_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | _ => w 12

def take010_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take010_5 (w : W) : W := fun i => match i.val with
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

def take010_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take010_7 (w : W) : W := fun i => match i.val with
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

theorem cell010 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (_h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ (-(cut7 w)))
    (h39 : 0 ≤ (-(cut10 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f7 w))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * (cut1 w)) + ((1 / 2 : ℝ) * (w 4) + (1 / 2 : ℝ) * (w 11)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut10 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap0 : ∀ i, 0 ≤ take010_0 w i ∧ take010_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take010_0 w) = mass w / 2 := by
    norm_num [mass, take010_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap1 : ∀ i, 0 ≤ take010_1 w i ∧ take010_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take010_1 w) = mass w / 2 := by
    norm_num [mass, take010_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f7 w))) + (((1 / 2 : ℝ) * (f12 w) + (1 / 2 : ℝ) * (cut0 w)) + ((3 / 2 : ℝ) * (cut1 w) + (1 / 2 : ℝ) * ((-(cut7 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut10 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap2 : ∀ i, 0 ≤ take010_2 w i ∧ take010_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take010_2 w) = mass w / 2 := by
    norm_num [mass, take010_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap3 : ∀ i, 0 ≤ take010_3 w i ∧ take010_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take010_3 w) = mass w / 2 := by
    norm_num [mass, take010_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut10 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f3 w + f9 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap4 : ∀ i, 0 ≤ take010_4 w i ∧ take010_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take010_4 w) = mass w / 2 := by
    norm_num [mass, take010_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut10 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut1 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap5 : ∀ i, 0 ≤ take010_5 w i ∧ take010_5 w i ≤ w i := by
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
  have mass5 : mass (take010_5 w) = mass w / 2 := by
    norm_num [mass, take010_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut7 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f3 w + (f7 w + f10 w)) + (f19 w + (cut1 w + (-(cut10 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap6 : ∀ i, 0 ≤ take010_6 w i ∧ take010_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take010_6 w) = mass w / 2 := by
    norm_num [mass, take010_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10] ; ring
  have cap7 : ∀ i, 0 ≤ take010_7 w i ∧ take010_7 w i ≤ w i := by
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
  have mass7 : mass (take010_7 w) = mass w / 2 := by
    norm_num [mass, take010_7] ; ring
  have square0 : 0 ≤ (213 / 1000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 3 * (w 2))) + ((-(w 3)) + (4 * (w 4) + (-6) * (w 5)))) + ((5 * (w 6) + ((-7) * (w 7) + 8 * (w 8))) + ((6 * (w 9) + 3 * (w 10)) + ((-(w 11)) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (47 / 125000 : ℝ) * (((((3 * (w 0) + (-(w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-(w 5))))) + ((w 6 + 4 * (w 7)) + ((-4) * (w 8) + ((-2) * (w 9) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (207 / 500000 : ℝ) * (((((2 * (w 1) + 2 * (w 2)) + (w 3 + ((-8) * (w 4) + (-4) * (w 5)))) + ((w 8 + 5 * (w 9)) + (5 * (w 10) + ((-4) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (233 / 250000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + ((-4) * (w 3) + ((-2) * (w 5) + 8 * (w 6)))) + ((2 * (w 7) + (-7) * (w 8)) + (w 9 + (w 10 + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (47 / 40000 : ℝ) * (((((4 * (w 2) + (-5) * (w 3)) + ((-(w 5)) + (-2) * (w 7))) + ((2 * (w 8) + 8 * (w 9)) + (3 * (w 10) + ((-6) * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (11 / 62500 : ℝ) * (((((4 * (w 0) + 7 * (w 1)) + ((-5) * (w 2) + ((-3) * (w 3) + (-2) * (w 4)))) + ((6 * (w 7) + ((-8) * (w 8) + w 9)) + (3 * (w 10) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((100961 / 1000000 : ℝ) * (energy (take010_0 w)) + (71883 / 500000 : ℝ) * (energy (take010_1 w))) + ((332691 / 1000000 : ℝ) * (energy (take010_2 w)) + (10063 / 250000 : ℝ) * (energy (take010_3 w)))) + (((18183 / 250000 : ℝ) * (energy (take010_4 w)) + (7121 / 500000 : ℝ) * (energy (take010_5 w))) + ((68473 / 500000 : ℝ) * (energy (take010_6 w)) + (15841 / 100000 : ℝ) * (energy (take010_7 w))))) := by
    calc
      0 ≤ ((((((((9743 / 1000000 : ℝ) * ((w 0) * (f4 w)) + (38777 / 1000000 : ℝ) * ((w 0) * (f8 w))) + ((5687 / 500000 : ℝ) * ((w 0) * ((-(cut10 w)))) + ((2389 / 500000 : ℝ) * ((w 1) * (f1 w)) + (14293 / 1000000 : ℝ) * ((w 1) * (cut0 w))))) + (((3581 / 31250 : ℝ) * ((w 3) * (f4 w)) + (193337 / 1000000 : ℝ) * ((w 3) * (f8 w))) + ((3397 / 500000 : ℝ) * ((w 4) * (f3 w)) + ((5277 / 250000 : ℝ) * ((w 4) * (f7 w)) + (5781 / 200000 : ℝ) * ((w 4) * (f10 w)))))) + ((((26131 / 500000 : ℝ) * ((w 4) * (f20 w)) + (10149 / 50000 : ℝ) * ((w 6) * (f1 w))) + ((12519 / 1000000 : ℝ) * ((w 6) * (f3 w)) + ((68111 / 1000000 : ℝ) * ((w 6) * (f5 w)) + (102599 / 1000000 : ℝ) * ((w 6) * (cut0 w))))) + (((17017 / 1000000 : ℝ) * ((w 6) * (cut1 w)) + ((16767 / 250000 : ℝ) * ((w 7) * (f19 w)) + (91869 / 500000 : ℝ) * ((f0 w) * (f3 w)))) + ((1171 / 125000 : ℝ) * ((f0 w) * (f19 w)) + ((152453 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + (60259 / 250000 : ℝ) * ((f0 w) * ((-(cut10 w))))))))) + (((((14603 / 1000000 : ℝ) * ((f1 w) * (f10 w)) + (29737 / 1000000 : ℝ) * ((f1 w) * (f16 w))) + ((4157 / 200000 : ℝ) * ((f1 w) * (f19 w)) + ((1491 / 500000 : ℝ) * ((f1 w) * ((-(cut10 w)))) + (3179 / 50000 : ℝ) * ((f2 w) * (f10 w))))) + (((14749 / 62500 : ℝ) * ((f2 w) * (f16 w)) + ((10359 / 500000 : ℝ) * ((f3 w) * (f7 w)) + (4013 / 1000000 : ℝ) * ((f3 w) * (f8 w)))) + ((107199 / 200000 : ℝ) * ((f3 w) * (f10 w)) + ((27667 / 200000 : ℝ) * ((f3 w) * (f12 w)) + (317299 / 500000 : ℝ) * ((f3 w) * (f16 w)))))) + ((((5577 / 15625 : ℝ) * ((f3 w) * (f19 w)) + (227517 / 500000 : ℝ) * ((f3 w) * (cut1 w))) + ((14089 / 250000 : ℝ) * ((f4 w) * (f10 w)) + ((89537 / 1000000 : ℝ) * ((f4 w) * (f16 w)) + (10191 / 125000 : ℝ) * ((f4 w) * (f20 w))))) + (((427 / 200000 : ℝ) * ((f4 w) * (cut0 w)) + ((9949 / 250000 : ℝ) * ((f4 w) * ((-(cut7 w)))) + (29453 / 1000000 : ℝ) * ((f5 w) * (f6 w)))) + ((18181 / 1000000 : ℝ) * ((f5 w) * (f17 w)) + ((25463 / 1000000 : ℝ) * ((f5 w) * (f19 w)) + (114491 / 1000000 : ℝ) * ((f5 w) * (f20 w)))))))) + ((((((9 / 250000 : ℝ) * ((f6 w) * (f20 w)) + (7929 / 100000 : ℝ) * ((f7 w) * (f7 w))) + ((20223 / 1000000 : ℝ) * ((f7 w) * (f8 w)) + ((200567 / 500000 : ℝ) * ((f7 w) * (f10 w)) + (346251 / 1000000 : ℝ) * ((f7 w) * (f16 w))))) + (((436183 / 1000000 : ℝ) * ((f7 w) * (f19 w)) + (8079 / 500000 : ℝ) * ((f7 w) * (cut0 w))) + ((227 / 20000 : ℝ) * ((f7 w) * (cut1 w)) + ((55609 / 200000 : ℝ) * ((f7 w) * ((-(cut7 w)))) + (97793 / 1000000 : ℝ) * ((f9 w) * (cut1 w)))))) + ((((24099 / 62500 : ℝ) * ((f10 w) * (f14 w)) + (23349 / 250000 : ℝ) * ((f10 w) * (cut0 w))) + ((921189 / 1000000 : ℝ) * ((f10 w) * (cut1 w)) + ((106559 / 1000000 : ℝ) * ((f12 w) * (f20 w)) + (103059 / 1000000 : ℝ) * ((f12 w) * (cut0 w))))) + (((17103 / 1000000 : ℝ) * ((f13 w) * (f20 w)) + ((45631 / 1000000 : ℝ) * ((f14 w) * (f16 w)) + (39893 / 1000000 : ℝ) * ((f15 w) * (f19 w)))) + ((791217 / 1000000 : ℝ) * ((f16 w) * (cut1 w)) + ((25383 / 1000000 : ℝ) * ((f17 w) * (f19 w)) + (11767 / 500000 : ℝ) * ((f17 w) * (cut0 w))))))) + (((((23791 / 1000000 : ℝ) * ((f17 w) * (cut1 w)) + (983 / 1000000 : ℝ) * ((f18 w) * (cut1 w))) + ((292153 / 1000000 : ℝ) * ((f19 w) * (f19 w)) + ((25283 / 250000 : ℝ) * ((f19 w) * (f20 w)) + (125271 / 1000000 : ℝ) * ((f19 w) * (cut1 w))))) + (((289099 / 1000000 : ℝ) * ((f19 w) * ((-(cut7 w)))) + ((577547 / 1000000 : ℝ) * ((f19 w) * ((-(cut10 w)))) + (254303 / 1000000 : ℝ) * ((f20 w) * ((-(cut7 w)))))) + ((5463 / 62500 : ℝ) * ((f20 w) * ((-(cut10 w)))) + ((86801 / 200000 : ℝ) * ((cut1 w) * (cut1 w)) + (50421 / 200000 : ℝ) * (((-(cut7 w))) * ((-(cut10 w)))))))) + ((((16691 / 50000 : ℝ) * (((-(cut10 w))) * ((-(cut10 w)))) + (213 / 1000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 3 * (w 2))) + ((-(w 3)) + (4 * (w 4) + (-6) * (w 5)))) + ((5 * (w 6) + ((-7) * (w 7) + 8 * (w 8))) + ((6 * (w 9) + 3 * (w 10)) + ((-(w 11)) + (-7) * (w 12)))))) ^ 2)) + ((47 / 125000 : ℝ) * (((((3 * (w 0) + (-(w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-(w 5))))) + ((w 6 + 4 * (w 7)) + ((-4) * (w 8) + ((-2) * (w 9) + 4 * (w 12)))))) ^ 2) + ((207 / 500000 : ℝ) * (((((2 * (w 1) + 2 * (w 2)) + (w 3 + ((-8) * (w 4) + (-4) * (w 5)))) + ((w 8 + 5 * (w 9)) + (5 * (w 10) + ((-4) * (w 11) + (-3) * (w 12)))))) ^ 2) + (233 / 250000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + ((-4) * (w 3) + ((-2) * (w 5) + 8 * (w 6)))) + ((2 * (w 7) + (-7) * (w 8)) + (w 9 + (w 10 + 2 * (w 12)))))) ^ 2)))) + (((47 / 40000 : ℝ) * (((((4 * (w 2) + (-5) * (w 3)) + ((-(w 5)) + (-2) * (w 7))) + ((2 * (w 8) + 8 * (w 9)) + (3 * (w 10) + ((-6) * (w 11) + (-5) * (w 12)))))) ^ 2) + ((11 / 62500 : ℝ) * (((((4 * (w 0) + 7 * (w 1)) + ((-5) * (w 2) + ((-3) * (w 3) + (-2) * (w 4)))) + ((6 * (w 7) + ((-8) * (w 8) + w 9)) + (3 * (w 10) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) + (4651 / 64000000 : ℝ) * (w 0 * w 0))) + ((4739 / 32000000 : ℝ) * (w 0 * w 1) + ((4231 / 32000000 : ℝ) * (w 0 * w 2) + (4267 / 32000000 : ℝ) * (w 0 * w 3)))))))) + (((((((4291 / 32000000 : ℝ) * (w 0 * w 4) + (4447 / 32000000 : ℝ) * (w 0 * w 5)) + ((4511 / 32000000 : ℝ) * (w 0 * w 6) + ((4791 / 32000000 : ℝ) * (w 0 * w 7) + (803 / 6400000 : ℝ) * (w 0 * w 8)))) + (((4471 / 32000000 : ℝ) * (w 0 * w 9) + (183 / 1280000 : ℝ) * (w 0 * w 10)) + ((4231 / 32000000 : ℝ) * (w 0 * w 11) + ((4819 / 32000000 : ℝ) * (w 0 * w 12) + (4763 / 64000000 : ℝ) * (w 1 * w 1))))) + ((((4031 / 32000000 : ℝ) * (w 1 * w 2) + (839 / 6400000 : ℝ) * (w 1 * w 3)) + ((4827 / 32000000 : ℝ) * (w 1 * w 4) + ((4599 / 32000000 : ℝ) * (w 1 * w 5) + (4503 / 32000000 : ℝ) * (w 1 * w 6)))) + (((4751 / 32000000 : ℝ) * (w 1 * w 7) + ((159 / 1280000 : ℝ) * (w 1 * w 8) + (867 / 6400000 : ℝ) * (w 1 * w 9))) + ((7 / 51200 : ℝ) * (w 1 * w 10) + ((851 / 6400000 : ℝ) * (w 1 * w 11) + (4971 / 32000000 : ℝ) * (w 1 * w 12)))))) + (((((4323 / 64000000 : ℝ) * (w 2 * w 2) + (987 / 6400000 : ℝ) * (w 2 * w 3)) + ((5023 / 32000000 : ℝ) * (w 2 * w 4) + ((4827 / 32000000 : ℝ) * (w 2 * w 5) + (4379 / 32000000 : ℝ) * (w 2 * w 6)))) + (((4307 / 32000000 : ℝ) * (w 2 * w 7) + ((4619 / 32000000 : ℝ) * (w 2 * w 8) + (3539 / 32000000 : ℝ) * (w 2 * w 9))) + ((3771 / 32000000 : ℝ) * (w 2 * w 10) + ((5443 / 32000000 : ℝ) * (w 2 * w 11) + (4751 / 32000000 : ℝ) * (w 2 * w 12))))) + ((((4203 / 64000000 : ℝ) * (w 3 * w 3) + (105571 / 32000000 : ℝ) * (w 3 * w 4)) + ((4511 / 32000000 : ℝ) * (w 3 * w 5) + ((4351 / 32000000 : ℝ) * (w 3 * w 6) + (811 / 6400000 : ℝ) * (w 3 * w 7)))) + (((4879 / 32000000 : ℝ) * (w 3 * w 8) + ((4951 / 32000000 : ℝ) * (w 3 * w 9) + (4447 / 32000000 : ℝ) * (w 3 * w 10))) + ((4263 / 32000000 : ℝ) * (w 3 * w 11) + ((791 / 6400000 : ℝ) * (w 3 * w 12) + (2523 / 64000000 : ℝ) * (w 4 * w 4))))))) + ((((((143 / 1280000 : ℝ) * (w 4 * w 5) + (4407 / 32000000 : ℝ) * (w 4 * w 6)) + ((4367 / 32000000 : ℝ) * (w 4 * w 7) + ((4807 / 32000000 : ℝ) * (w 4 * w 8) + (1123 / 6400000 : ℝ) * (w 4 * w 9)))) + (((1131 / 6400000 : ℝ) * (w 4 * w 10) + ((3583 / 32000000 : ℝ) * (w 4 * w 11) + (3627 / 32000000 : ℝ) * (w 4 * w 12))) + ((3923 / 64000000 : ℝ) * (w 5 * w 5) + ((4531 / 32000000 : ℝ) * (w 5 * w 6) + (4331 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((4739 / 32000000 : ℝ) * (w 5 * w 8) + (5291 / 32000000 : ℝ) * (w 5 * w 9)) + ((5203 / 32000000 : ℝ) * (w 5 * w 10) + ((3803 / 32000000 : ℝ) * (w 5 * w 11) + (3847 / 32000000 : ℝ) * (w 5 * w 12)))) + (((4627 / 64000000 : ℝ) * (w 6 * w 6) + ((4619 / 32000000 : ℝ) * (w 6 * w 7) + (4259 / 32000000 : ℝ) * (w 6 * w 8))) + ((879 / 6400000 : ℝ) * (w 6 * w 9) + ((887 / 6400000 : ℝ) * (w 6 * w 10) + (179 / 1280000 : ℝ) * (w 6 * w 11)))))) + (((((4551 / 32000000 : ℝ) * (w 6 * w 12) + (4739 / 64000000 : ℝ) * (w 7 * w 7)) + ((4059 / 32000000 : ℝ) * (w 7 * w 8) + ((4803 / 32000000 : ℝ) * (w 7 * w 9) + (4811 / 32000000 : ℝ) * (w 7 * w 10)))) + (((759 / 6400000 : ℝ) * (w 7 * w 11) + ((4639 / 32000000 : ℝ) * (w 7 * w 12) + (5043 / 64000000 : ℝ) * (w 8 * w 8))) + ((3931 / 32000000 : ℝ) * (w 8 * w 9) + ((31 / 256000 : ℝ) * (w 8 * w 10) + (5387 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((843 / 6400000 : ℝ) * (w 8 * w 12) + (2563 / 64000000 : ℝ) * (w 9 * w 9)) + ((3243 / 32000000 : ℝ) * (w 9 * w 10) + ((5843 / 32000000 : ℝ) * (w 9 * w 11) + (1139 / 6400000 : ℝ) * (w 9 * w 12)))) + (((3667 / 64000000 : ℝ) * (w 10 * w 10) + ((1023 / 6400000 : ℝ) * (w 10 * w 11) + (1083 / 6400000 : ℝ) * (w 10 * w 12))) + ((31 / 512000 : ℝ) * (w 11 * w 11) + ((3151 / 32000000 : ℝ) * (w 11 * w 12) + (831 / 12800000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h17)) (mul_nonneg (by norm_num) (mul_nonneg h0 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h14)) (mul_nonneg (by norm_num) (mul_nonneg h1 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h17)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h20)) (mul_nonneg (by norm_num) (mul_nonneg h4 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h18)) (mul_nonneg (by norm_num) (mul_nonneg h6 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h20)) (mul_nonneg (by norm_num) (mul_nonneg h16 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h25)) (mul_nonneg (by norm_num) (mul_nonneg h16 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h29)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h38)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h38 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 (add_nonneg square5 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, take010_0, take010_1, take010_2, take010_3, take010_4, take010_5, take010_6, take010_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take010_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take010_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take010_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take010_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take010_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take010_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take010_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take010_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell010
end E128Session82f0.QFull
