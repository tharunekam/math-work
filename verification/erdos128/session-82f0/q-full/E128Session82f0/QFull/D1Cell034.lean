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

def take034_0 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))

def take034_1 (w : W) : W := fun i => match i.val with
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

def take034_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take034_3 (w : W) : W := fun i => match i.val with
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

def take034_4 (w : W) : W := fun i => match i.val with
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

def take034_5 (w : W) : W := fun i => match i.val with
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

def take034_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take034_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell034 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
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
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ cut35 w)
    (h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ cut37 w)
    (h44 : 0 ≤ cut38 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap0 : ∀ i, 0 ≤ take034_0 w i ∧ take034_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take034_0 w) = mass w / 2 := by
    norm_num [mass, take034_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap1 : ∀ i, 0 ≤ take034_1 w i ∧ take034_1 w i ≤ w i := by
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
  have mass1 : mass (take034_1 w) = mass w / 2 := by
    norm_num [mass, take034_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((2 / 5 : ℝ) * (f6 w) + (2 / 5 : ℝ) * (f10 w)) + ((1 / 5 : ℝ) * (f18 w) + ((1 / 5 : ℝ) * ((-(cut1 w))) + (1 / 5 : ℝ) * ((-(cut13 w)))))) + (((1 / 5 : ℝ) * ((-(cut30 w))) + (1 / 5 : ℝ) * (cut34 w)) + ((1 / 5 : ℝ) * (cut37 w) + ((4 / 5 : ℝ) * (cut38 w) + (1 / 40 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut36 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap2 : ∀ i, 0 ≤ take034_2 w i ∧ take034_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take034_2 w) = mass w / 2 := by
    norm_num [mass, take034_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap3 : ∀ i, 0 ≤ take034_3 w i ∧ take034_3 w i ≤ w i := by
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
  have mass3 : mass (take034_3 w) = mass w / 2 := by
    norm_num [mass, take034_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap4 : ∀ i, 0 ≤ take034_4 w i ∧ take034_4 w i ≤ w i := by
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
  have mass4 : mass (take034_4 w) = mass w / 2 := by
    norm_num [mass, take034_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap5 : ∀ i, 0 ≤ take034_5 w i ∧ take034_5 w i ≤ w i := by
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
  have mass5 : mass (take034_5 w) = mass w / 2 := by
    norm_num [mass, take034_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut38 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap6 : ∀ i, 0 ≤ take034_6 w i ∧ take034_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take034_6 w) = mass w / 2 := by
    norm_num [mass, take034_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut36 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut37 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38] ; ring
  have cap7 : ∀ i, 0 ≤ take034_7 w i ∧ take034_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take034_7 w) = mass w / 2 := by
    norm_num [mass, take034_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((69 / 1000 : ℝ) * (energy (take034_0 w)) + (9 / 1000 : ℝ) * (energy (take034_1 w))) + ((139 / 1000 : ℝ) * (energy (take034_2 w)) + (173 / 1000 : ℝ) * (energy (take034_3 w)))) + (((3 / 25 : ℝ) * (energy (take034_4 w)) + (41 / 250 : ℝ) * (energy (take034_5 w))) + ((39 / 125 : ℝ) * (energy (take034_6 w)) + (7 / 500 : ℝ) * (energy (take034_7 w))))) := by
    calc
      0 ≤ ((((((((523 / 1000 : ℝ) * ((w 3) * (f8 w)) + (1 / 1000 : ℝ) * ((w 3) * (f15 w))) + ((57 / 1000 : ℝ) * ((w 3) * ((-(cut30 w)))) + ((13 / 500 : ℝ) * ((w 3) * (cut37 w)) + (157 / 1000 : ℝ) * ((w 4) * (cut38 w))))) + (((293 / 500 : ℝ) * ((w 7) * (cut38 w)) + (27 / 1000 : ℝ) * ((w 10) * (cut0 w))) + ((7 / 25 : ℝ) * ((w 10) * ((-(cut13 w)))) + ((217 / 1000 : ℝ) * ((f0 w) * (f2 w)) + (27 / 500 : ℝ) * ((f0 w) * (f18 w)))))) + ((((33 / 125 : ℝ) * ((f0 w) * (f19 w)) + (37 / 1000 : ℝ) * ((f0 w) * (cut0 w))) + ((1 / 1000 : ℝ) * ((f0 w) * ((-(cut13 w)))) + ((9 / 250 : ℝ) * ((f0 w) * ((-(cut30 w)))) + (28 / 125 : ℝ) * ((f2 w) * (f5 w))))) + (((99 / 1000 : ℝ) * ((f2 w) * (f7 w)) + ((3 / 500 : ℝ) * ((f2 w) * (f10 w)) + (17 / 125 : ℝ) * ((f2 w) * (f11 w)))) + ((139 / 250 : ℝ) * ((f2 w) * (f16 w)) + ((2 / 25 : ℝ) * ((f2 w) * (f18 w)) + (26 / 125 : ℝ) * ((f2 w) * (f19 w))))))) + (((((7 / 200 : ℝ) * ((f2 w) * (cut0 w)) + (3 / 200 : ℝ) * ((f2 w) * ((-(cut33 w))))) + ((2 / 25 : ℝ) * ((f2 w) * (cut34 w)) + ((47 / 1000 : ℝ) * ((f2 w) * (cut37 w)) + (77 / 1000 : ℝ) * ((f3 w) * (f19 w))))) + (((51 / 200 : ℝ) * ((f3 w) * (cut38 w)) + (23 / 1000 : ℝ) * ((f5 w) * (f19 w))) + ((7 / 100 : ℝ) * ((f6 w) * (f6 w)) + ((37 / 500 : ℝ) * ((f6 w) * (f9 w)) + (1 / 200 : ℝ) * ((f6 w) * (f10 w)))))) + ((((581 / 1000 : ℝ) * ((f7 w) * (f16 w)) + (261 / 1000 : ℝ) * ((f7 w) * ((-(cut13 w))))) + ((13 / 500 : ℝ) * ((f7 w) * (cut38 w)) + ((37 / 1000 : ℝ) * ((f8 w) * (f16 w)) + (31 / 500 : ℝ) * ((f8 w) * (f19 w))))) + (((9 / 125 : ℝ) * ((f8 w) * (cut38 w)) + ((51 / 200 : ℝ) * ((f9 w) * (f9 w)) + (263 / 500 : ℝ) * ((f9 w) * (f16 w)))) + ((8 / 125 : ℝ) * ((f9 w) * (f17 w)) + ((51 / 250 : ℝ) * ((f9 w) * (f19 w)) + (49 / 500 : ℝ) * ((f9 w) * (cut0 w)))))))) + ((((((149 / 500 : ℝ) * ((f9 w) * ((-(cut30 w)))) + (199 / 250 : ℝ) * ((f9 w) * (cut38 w))) + ((24 / 125 : ℝ) * ((f10 w) * (f12 w)) + ((3 / 250 : ℝ) * ((f10 w) * ((-(cut13 w)))) + (53 / 1000 : ℝ) * ((f10 w) * ((-(cut30 w))))))) + (((91 / 1000 : ℝ) * ((f10 w) * (cut38 w)) + (29 / 1000 : ℝ) * ((f12 w) * (cut0 w))) + ((133 / 1000 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((13 / 500 : ℝ) * ((f12 w) * ((-(cut13 w)))) + (19 / 1000 : ℝ) * ((f13 w) * (f17 w)))))) + ((((19 / 1000 : ℝ) * ((f15 w) * (f18 w)) + (21 / 200 : ℝ) * ((f16 w) * (cut35 w))) + ((1 / 200 : ℝ) * ((f16 w) * (cut38 w)) + ((37 / 1000 : ℝ) * ((f17 w) * ((-(cut13 w)))) + (31 / 500 : ℝ) * ((f17 w) * ((-(cut36 w))))))) + (((12 / 125 : ℝ) * ((f18 w) * (f18 w)) + ((53 / 1000 : ℝ) * ((f18 w) * (cut0 w)) + (83 / 1000 : ℝ) * ((f18 w) * ((-(cut1 w)))))) + ((12 / 125 : ℝ) * ((f18 w) * ((-(cut13 w)))) + ((81 / 1000 : ℝ) * ((f18 w) * ((-(cut30 w)))) + (197 / 1000 : ℝ) * ((f19 w) * (f19 w))))))) + (((((221 / 500 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (81 / 1000 : ℝ) * ((f19 w) * (cut34 w))) + ((61 / 500 : ℝ) * ((f20 w) * ((-(cut1 w)))) + ((3 / 125 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + (9 / 40 : ℝ) * (((-(cut1 w))) * ((-(cut13 w))))))) + (((119 / 1000 : ℝ) * (((-(cut1 w))) * (cut37 w)) + (69 / 500 : ℝ) * (((-(cut13 w))) * (cut34 w))) + ((1 / 200 : ℝ) * ((cut34 w) * (cut34 w)) + ((1 / 100 : ℝ) * ((cut34 w) * (cut37 w)) + (37 / 250 : ℝ) * ((cut34 w) * (cut38 w)))))) + ((((11 / 1000 : ℝ) * ((cut35 w) * (cut35 w)) + (37 / 1000 : ℝ) * ((cut35 w) * (cut38 w))) + ((1 / 200 : ℝ) * ((cut37 w) * (cut37 w)) + ((47 / 500 : ℝ) * ((cut37 w) * (cut38 w)) + (7 / 20 : ℝ) * ((cut38 w) * (cut38 w))))) + (((167 / 64000 : ℝ) * (w 0 * w 0) + ((151 / 32000 : ℝ) * (w 0 * w 1) + (127 / 32000 : ℝ) * (w 0 * w 2))) + ((147 / 32000 : ℝ) * (w 0 * w 3) + ((147 / 32000 : ℝ) * (w 0 * w 4) + (27 / 6400 : ℝ) * (w 0 * w 5)))))))) + (((((((107 / 32000 : ℝ) * (w 0 * w 6) + (51 / 32000 : ℝ) * (w 0 * w 7)) + ((131 / 32000 : ℝ) * (w 0 * w 8) + ((87 / 32000 : ℝ) * (w 0 * w 9) + (27 / 6400 : ℝ) * (w 0 * w 10)))) + (((23 / 6400 : ℝ) * (w 0 * w 11) + (163 / 32000 : ℝ) * (w 0 * w 12)) + ((27 / 12800 : ℝ) * (w 1 * w 1) + ((143 / 32000 : ℝ) * (w 1 * w 2) + (131 / 32000 : ℝ) * (w 1 * w 3))))) + ((((163 / 32000 : ℝ) * (w 1 * w 4) + (119 / 32000 : ℝ) * (w 1 * w 5)) + ((123 / 32000 : ℝ) * (w 1 * w 6) + ((67 / 32000 : ℝ) * (w 1 * w 7) + (23 / 6400 : ℝ) * (w 1 * w 8)))) + (((103 / 32000 : ℝ) * (w 1 * w 9) + ((119 / 32000 : ℝ) * (w 1 * w 10) + (131 / 32000 : ℝ) * (w 1 * w 11))) + ((147 / 32000 : ℝ) * (w 1 * w 12) + ((151 / 64000 : ℝ) * (w 2 * w 2) + (171 / 32000 : ℝ) * (w 2 * w 3)))))) + (((((171 / 32000 : ℝ) * (w 2 * w 4) + (19 / 6400 : ℝ) * (w 2 * w 5)) + ((99 / 32000 : ℝ) * (w 2 * w 6) + ((139 / 32000 : ℝ) * (w 2 * w 7) + (31 / 6400 : ℝ) * (w 2 * w 8)))) + (((143 / 32000 : ℝ) * (w 2 * w 9) + (127 / 32000 : ℝ) * (w 2 * w 10)) + ((107 / 32000 : ℝ) * (w 2 * w 11) + ((123 / 32000 : ℝ) * (w 2 * w 12) + (191 / 64000 : ℝ) * (w 3 * w 3))))) + ((((159 / 32000 : ℝ) * (w 3 * w 4) + (83 / 32000 : ℝ) * (w 3 * w 5)) + ((87 / 32000 : ℝ) * (w 3 * w 6) + ((159 / 32000 : ℝ) * (w 3 * w 7) + (143 / 32000 : ℝ) * (w 3 * w 8)))) + (((163 / 32000 : ℝ) * (w 3 * w 9) + ((23 / 6400 : ℝ) * (w 3 * w 10) + (19 / 6400 : ℝ) * (w 3 * w 11))) + ((111 / 32000 : ℝ) * (w 3 * w 12) + ((127 / 64000 : ℝ) * (w 4 * w 4) + (83 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((87 / 32000 : ℝ) * (w 4 * w 6) + (159 / 32000 : ℝ) * (w 4 * w 7)) + ((143 / 32000 : ℝ) * (w 4 * w 8) + ((39 / 6400 : ℝ) * (w 4 * w 9) + (23 / 6400 : ℝ) * (w 4 * w 10)))) + (((127 / 32000 : ℝ) * (w 4 * w 11) + (79 / 32000 : ℝ) * (w 4 * w 12)) + ((167 / 64000 : ℝ) * (w 5 * w 5) + ((171 / 32000 : ℝ) * (w 5 * w 6) + (147 / 32000 : ℝ) * (w 5 * w 7))))) + ((((99 / 32000 : ℝ) * (w 5 * w 8) + (119 / 32000 : ℝ) * (w 5 * w 9)) + ((27 / 6400 : ℝ) * (w 5 * w 10) + ((23 / 6400 : ℝ) * (w 5 * w 11) + (131 / 32000 : ℝ) * (w 5 * w 12)))) + (((7 / 2560 : ℝ) * (w 6 * w 6) + ((119 / 32000 : ℝ) * (w 6 * w 7) + (103 / 32000 : ℝ) * (w 6 * w 8))) + ((91 / 32000 : ℝ) * (w 6 * w 9) + ((139 / 32000 : ℝ) * (w 6 * w 10) + (119 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((27 / 6400 : ℝ) * (w 6 * w 12) + (191 / 64000 : ℝ) * (w 7 * w 7)) + ((111 / 32000 : ℝ) * (w 7 * w 8) + ((163 / 32000 : ℝ) * (w 7 * w 9) + (147 / 32000 : ℝ) * (w 7 * w 10)))) + (((159 / 32000 : ℝ) * (w 7 * w 11) + ((79 / 32000 : ℝ) * (w 7 * w 12) + (19 / 12800 : ℝ) * (w 8 * w 8))) + ((23 / 6400 : ℝ) * (w 8 * w 9) + ((131 / 32000 : ℝ) * (w 8 * w 10) + (79 / 32000 : ℝ) * (w 8 * w 11))))) + ((((159 / 32000 : ℝ) * (w 8 * w 12) + (27 / 12800 : ℝ) * (w 9 * w 9)) + ((151 / 32000 : ℝ) * (w 9 * w 10) + ((131 / 32000 : ℝ) * (w 9 * w 11) + (147 / 32000 : ℝ) * (w 9 * w 12)))) + (((103 / 64000 : ℝ) * (w 10 * w 10) + ((147 / 32000 : ℝ) * (w 10 * w 11) + (99 / 32000 : ℝ) * (w 10 * w 12))) + ((127 / 64000 : ℝ) * (w 11 * w 11) + ((143 / 32000 : ℝ) * (w 11 * w 12) + (19 / 12800 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h43)) (mul_nonneg (by norm_num) (mul_nonneg h4 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h44)) (mul_nonneg (by norm_num) (mul_nonneg h10 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h31)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h24)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h44)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h29)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h22)) (mul_nonneg (by norm_num) (mul_nonneg h22 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h22 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h29 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (mul_nonneg (by norm_num) (mul_nonneg h30 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h43)) (mul_nonneg (by norm_num) (mul_nonneg h40 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h44)) (mul_nonneg (by norm_num) (mul_nonneg h44 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, take034_0, take034_1, take034_2, take034_3, take034_4, take034_5, take034_6, take034_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take034_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take034_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take034_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take034_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take034_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take034_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take034_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take034_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell034
end E128Session82f0.QFull
