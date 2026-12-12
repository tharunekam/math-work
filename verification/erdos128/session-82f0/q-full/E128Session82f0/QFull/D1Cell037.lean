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

def take037_0 (w : W) : W := fun i => match i.val with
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

def take037_1 (w : W) : W := fun i => match i.val with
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

def take037_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take037_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take037_4 (w : W) : W := fun i => match i.val with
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

def take037_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take037_6 (w : W) : W := fun i => match i.val with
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

def take037_7 (w : W) : W := fun i => match i.val with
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

theorem cell037 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (_h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (_h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ cut35 w)
    (_h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ (-(cut37 w)))
    (h44 : 0 ≤ cut40 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap0 : ∀ i, 0 ≤ take037_0 w i ∧ take037_0 w i ≤ w i := by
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
  have mass0 : mass (take037_0 w) = mass w / 2 := by
    norm_num [mass, take037_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f12 w + (cut35 w + cut40 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f11 w))) + ((1 / 2 : ℝ) * (f15 w) + ((1 / 2 : ℝ) * ((-(cut37 w))) + cut40 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap1 : ∀ i, 0 ≤ take037_1 w i ∧ take037_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take037_1 w) = mass w / 2 := by
    norm_num [mass, take037_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap2 : ∀ i, 0 ≤ take037_2 w i ∧ take037_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take037_2 w) = mass w / 2 := by
    norm_num [mass, take037_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap3 : ∀ i, 0 ≤ take037_3 w i ∧ take037_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take037_3 w) = mass w / 2 := by
    norm_num [mass, take037_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap4 : ∀ i, 0 ≤ take037_4 w i ∧ take037_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take037_4 w) = mass w / 2 := by
    norm_num [mass, take037_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap5 : ∀ i, 0 ≤ take037_5 w i ∧ take037_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take037_5 w) = mass w / 2 := by
    norm_num [mass, take037_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ ((((2 / 5 : ℝ) * (f0 w) + (1 / 5 : ℝ) * (f2 w)) + ((3 / 5 : ℝ) * (f6 w) + (3 / 5 : ℝ) * (f10 w))) + (((1 / 5 : ℝ) * (f20 w) + (2 / 5 : ℝ) * ((-(cut1 w)))) + ((2 / 5 : ℝ) * ((-(cut30 w))) + ((7 / 5 : ℝ) * (cut40 w) + (1 / 40 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f14 w + (cut35 w + cut40 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap6 : ∀ i, 0 ≤ take037_6 w i ∧ take037_6 w i ≤ w i := by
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
  have mass6 : mass (take037_6 w) = mass w / 2 := by
    norm_num [mass, take037_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + ((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f4 w))) + (((1 / 2 : ℝ) * (f8 w) + (1 / 2 : ℝ) * (f20 w)) + ((1 / 2 : ℝ) * (cut34 w) + (1 / 2 : ℝ) * (cut40 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40] ; ring
  have cap7 : ∀ i, 0 ≤ take037_7 w i ∧ take037_7 w i ≤ w i := by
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
  have mass7 : mass (take037_7 w) = mass w / 2 := by
    norm_num [mass, take037_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((17 / 125 : ℝ) * (energy (take037_0 w)) + (59 / 200 : ℝ) * (energy (take037_1 w))) + ((13 / 200 : ℝ) * (energy (take037_2 w)) + (29 / 250 : ℝ) * (energy (take037_3 w)))) + (((1 / 250 : ℝ) * (energy (take037_4 w)) + (3 / 100 : ℝ) * (energy (take037_5 w))) + ((7 / 100 : ℝ) * (energy (take037_6 w)) + (71 / 250 : ℝ) * (energy (take037_7 w))))) := by
    calc
      0 ≤ ((((((((81 / 500 : ℝ) * ((w 2) * (f6 w)) + (337 / 1000 : ℝ) * ((w 2) * (cut40 w))) + ((203 / 1000 : ℝ) * ((w 4) * (f20 w)) + (19 / 500 : ℝ) * ((w 6) * (f0 w)))) + (((141 / 1000 : ℝ) * ((w 6) * (f1 w)) + (157 / 1000 : ℝ) * ((w 6) * (f2 w))) + ((23 / 1000 : ℝ) * ((w 6) * (f4 w)) + ((179 / 1000 : ℝ) * ((w 6) * (f7 w)) + (42 / 125 : ℝ) * ((w 6) * (f10 w)))))) + ((((23 / 1000 : ℝ) * ((w 6) * (f15 w)) + (7 / 200 : ℝ) * ((w 6) * (cut34 w))) + ((303 / 1000 : ℝ) * ((w 6) * (cut35 w)) + ((52 / 125 : ℝ) * ((w 6) * ((-(cut37 w)))) + (24 / 125 : ℝ) * ((w 10) * ((-(cut30 w))))))) + (((37 / 200 : ℝ) * ((w 11) * (cut40 w)) + (77 / 200 : ℝ) * ((f0 w) * (f2 w))) + ((149 / 1000 : ℝ) * ((f0 w) * (f12 w)) + ((17 / 1000 : ℝ) * ((f0 w) * (f20 w)) + (173 / 500 : ℝ) * ((f2 w) * (f2 w))))))) + (((((63 / 250 : ℝ) * ((f2 w) * (f4 w)) + (12 / 25 : ℝ) * ((f2 w) * (f6 w))) + ((31 / 500 : ℝ) * ((f2 w) * (f7 w)) + (39 / 500 : ℝ) * ((f2 w) * (f12 w)))) + (((11 / 100 : ℝ) * ((f2 w) * (f17 w)) + (313 / 1000 : ℝ) * ((f2 w) * (f19 w))) + ((267 / 500 : ℝ) * ((f2 w) * (f20 w)) + ((819 / 1000 : ℝ) * ((f2 w) * (cut40 w)) + (73 / 1000 : ℝ) * ((f3 w) * (cut40 w)))))) + ((((327 / 1000 : ℝ) * ((f4 w) * (f6 w)) + (7 / 500 : ℝ) * ((f4 w) * (f10 w))) + ((107 / 500 : ℝ) * ((f4 w) * (f12 w)) + ((349 / 1000 : ℝ) * ((f4 w) * (f20 w)) + (91 / 200 : ℝ) * ((f4 w) * (cut40 w))))) + (((203 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (77 / 500 : ℝ) * ((f6 w) * (f10 w))) + ((1 / 20 : ℝ) * ((f6 w) * (f14 w)) + ((19 / 250 : ℝ) * ((f6 w) * (f15 w)) + (267 / 1000 : ℝ) * ((f6 w) * (f19 w)))))))) + ((((((17 / 100 : ℝ) * ((f6 w) * (cut35 w)) + (19 / 250 : ℝ) * ((f6 w) * ((-(cut37 w))))) + ((16 / 125 : ℝ) * ((f7 w) * (cut35 w)) + (47 / 250 : ℝ) * ((f10 w) * (f19 w)))) + (((347 / 1000 : ℝ) * ((f10 w) * ((-(cut30 w)))) + (41 / 200 : ℝ) * ((f12 w) * (f12 w))) + ((253 / 1000 : ℝ) * ((f12 w) * (f19 w)) + ((21 / 1000 : ℝ) * ((f12 w) * (f20 w)) + (139 / 1000 : ℝ) * ((f12 w) * ((-(cut30 w)))))))) + ((((81 / 1000 : ℝ) * ((f12 w) * (cut40 w)) + (1 / 40 : ℝ) * ((f14 w) * (f17 w))) + ((11 / 125 : ℝ) * ((f14 w) * (f20 w)) + ((19 / 500 : ℝ) * ((f14 w) * ((-(cut1 w)))) + (17 / 500 : ℝ) * ((f15 w) * (f20 w))))) + (((3 / 1000 : ℝ) * ((f15 w) * (cut40 w)) + (289 / 1000 : ℝ) * ((f19 w) * (f20 w))) + ((19 / 25 : ℝ) * ((f19 w) * (cut40 w)) + ((17 / 500 : ℝ) * ((f20 w) * ((-(cut37 w)))) + (47 / 1000 : ℝ) * ((cut0 w) * ((-(cut30 w))))))))) + (((((199 / 1000 : ℝ) * (((-(cut30 w))) * (cut40 w)) + (3 / 1000 : ℝ) * ((cut34 w) * (cut40 w))) + ((9 / 500 : ℝ) * ((cut35 w) * (cut35 w)) + (281 / 1000 : ℝ) * ((cut35 w) * (cut40 w)))) + (((43 / 16000 : ℝ) * (w 0 * w 0) + (43 / 8000 : ℝ) * (w 0 * w 1)) + ((27 / 8000 : ℝ) * (w 0 * w 2) + ((27 / 8000 : ℝ) * (w 0 * w 3) + (27 / 8000 : ℝ) * (w 0 * w 4))))) + ((((1 / 200 : ℝ) * (w 0 * w 5) + (31 / 8000 : ℝ) * (w 0 * w 6)) + ((1 / 250 : ℝ) * (w 0 * w 7) + ((49 / 8000 : ℝ) * (w 0 * w 8) + (39 / 8000 : ℝ) * (w 0 * w 9)))) + (((41 / 8000 : ℝ) * (w 0 * w 10) + (11 / 1600 : ℝ) * (w 0 * w 11)) + ((31 / 8000 : ℝ) * (w 0 * w 12) + ((43 / 16000 : ℝ) * (w 1 * w 1) + (27 / 8000 : ℝ) * (w 1 * w 2)))))))) + (((((((507 / 8000 : ℝ) * (w 1 * w 3) + (27 / 8000 : ℝ) * (w 1 * w 4)) + ((1 / 200 : ℝ) * (w 1 * w 5) + (39 / 8000 : ℝ) * (w 1 * w 6))) + (((1 / 250 : ℝ) * (w 1 * w 7) + (49 / 8000 : ℝ) * (w 1 * w 8)) + ((39 / 8000 : ℝ) * (w 1 * w 9) + ((41 / 8000 : ℝ) * (w 1 * w 10) + (11 / 1600 : ℝ) * (w 1 * w 11))))) + ((((31 / 8000 : ℝ) * (w 1 * w 12) + (27 / 16000 : ℝ) * (w 2 * w 2)) + ((43 / 8000 : ℝ) * (w 2 * w 3) + ((43 / 8000 : ℝ) * (w 2 * w 4) + (3 / 500 : ℝ) * (w 2 * w 5)))) + (((11 / 1600 : ℝ) * (w 2 * w 6) + (1 / 200 : ℝ) * (w 2 * w 7)) + ((41 / 8000 : ℝ) * (w 2 * w 8) + ((39 / 8000 : ℝ) * (w 2 * w 9) + (49 / 8000 : ℝ) * (w 2 * w 10)))))) + (((((31 / 8000 : ℝ) * (w 2 * w 11) + (39 / 8000 : ℝ) * (w 2 * w 12)) + ((43 / 16000 : ℝ) * (w 3 * w 3) + (43 / 8000 : ℝ) * (w 3 * w 4))) + (((1 / 200 : ℝ) * (w 3 * w 5) + (47 / 8000 : ℝ) * (w 3 * w 6)) + ((1 / 200 : ℝ) * (w 3 * w 7) + ((33 / 8000 : ℝ) * (w 3 * w 8) + (39 / 8000 : ℝ) * (w 3 * w 9))))) + ((((41 / 8000 : ℝ) * (w 3 * w 10) + (31 / 8000 : ℝ) * (w 3 * w 11)) + ((31 / 8000 : ℝ) * (w 3 * w 12) + ((43 / 16000 : ℝ) * (w 4 * w 4) + (1 / 200 : ℝ) * (w 4 * w 5)))) + (((39 / 8000 : ℝ) * (w 4 * w 6) + (1 / 200 : ℝ) * (w 4 * w 7)) + ((33 / 8000 : ℝ) * (w 4 * w 8) + ((39 / 8000 : ℝ) * (w 4 * w 9) + (41 / 8000 : ℝ) * (w 4 * w 10))))))) + ((((((31 / 8000 : ℝ) * (w 4 * w 11) + (31 / 8000 : ℝ) * (w 4 * w 12)) + ((37 / 16000 : ℝ) * (w 5 * w 5) + (9 / 2000 : ℝ) * (w 5 * w 6))) + (((29 / 8000 : ℝ) * (w 5 * w 7) + (3 / 800 : ℝ) * (w 5 * w 8)) + ((9 / 2000 : ℝ) * (w 5 * w 9) + ((3 / 800 : ℝ) * (w 5 * w 10) + (1 / 400 : ℝ) * (w 5 * w 11))))) + ((((9 / 2000 : ℝ) * (w 5 * w 12) + (7 / 3200 : ℝ) * (w 6 * w 6)) + ((9 / 2000 : ℝ) * (w 6 * w 7) + ((29 / 8000 : ℝ) * (w 6 * w 8) + (7 / 1600 : ℝ) * (w 6 * w 9)))) + (((821 / 8000 : ℝ) * (w 6 * w 10) + (19 / 8000 : ℝ) * (w 6 * w 11)) + ((7 / 1600 : ℝ) * (w 6 * w 12) + ((37 / 16000 : ℝ) * (w 7 * w 7) + (3 / 800 : ℝ) * (w 7 * w 8)))))) + (((((9 / 2000 : ℝ) * (w 7 * w 9) + (19 / 4000 : ℝ) * (w 7 * w 10)) + ((1 / 400 : ℝ) * (w 7 * w 11) + (13 / 2000 : ℝ) * (w 7 * w 12))) + (((39 / 16000 : ℝ) * (w 8 * w 8) + (37 / 8000 : ℝ) * (w 8 * w 9)) + ((3 / 1600 : ℝ) * (w 8 * w 10) + ((37 / 8000 : ℝ) * (w 8 * w 11) + (37 / 8000 : ℝ) * (w 8 * w 12))))) + ((((7 / 3200 : ℝ) * (w 9 * w 9) + (9 / 1600 : ℝ) * (w 9 * w 10)) + ((43 / 8000 : ℝ) * (w 9 * w 11) + ((43 / 8000 : ℝ) * (w 9 * w 12) + (23 / 16000 : ℝ) * (w 10 * w 10)))) + (((37 / 8000 : ℝ) * (w 10 * w 11) + (29 / 8000 : ℝ) * (w 10 * w 12)) + ((7 / 3200 : ℝ) * (w 11 * w 11) + ((51 / 8000 : ℝ) * (w 11 * w 12) + (19 / 16000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h19)) (mul_nonneg (by norm_num) (mul_nonneg h2 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (mul_nonneg (by norm_num) (mul_nonneg h6 h13)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h20)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h28)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h43)) (mul_nonneg (by norm_num) (mul_nonneg h10 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h44)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h25)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h16 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h41)) (mul_nonneg (by norm_num) (mul_nonneg h19 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (mul_nonneg (by norm_num) (mul_nonneg h25 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h44)) (mul_nonneg (by norm_num) (mul_nonneg h27 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h28 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h44)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h44)) (mul_nonneg (by norm_num) (mul_nonneg h40 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h44)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, take037_0, take037_1, take037_2, take037_3, take037_4, take037_5, take037_6, take037_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take037_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take037_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take037_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take037_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take037_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take037_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take037_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take037_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell037
end E128Session82f0.QFull
