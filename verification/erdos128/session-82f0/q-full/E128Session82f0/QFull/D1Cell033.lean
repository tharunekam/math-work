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

def take033_0 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))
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
  | _ => 0

def take033_1 (w : W) : W := fun i => match i.val with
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

def take033_2 (w : W) : W := fun i => match i.val with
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

def take033_3 (w : W) : W := fun i => match i.val with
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

def take033_4 (w : W) : W := fun i => match i.val with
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

def take033_5 (w : W) : W := fun i => match i.val with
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

def take033_6 (w : W) : W := fun i => match i.val with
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

def take033_7 (w : W) : W := fun i => match i.val with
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

def take033_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take033_9 (w : W) : W := fun i => match i.val with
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

def take033_10 (w : W) : W := fun i => match i.val with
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

def take033_11 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

theorem cell033 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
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
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ cut35 w)
    (h42 : 0 ≤ cut36 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi0 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f19 w + (cut0 w + cut36 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap0 : ∀ i, 0 ≤ take033_0 w i ∧ take033_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take033_0 w) = mass w / 2 := by
    norm_num [mass, take033_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap1 : ∀ i, 0 ≤ take033_1 w i ∧ take033_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take033_1 w) = mass w / 2 := by
    norm_num [mass, take033_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap2 : ∀ i, 0 ≤ take033_2 w i ∧ take033_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take033_2 w) = mass w / 2 := by
    norm_num [mass, take033_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut36 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap3 : ∀ i, 0 ≤ take033_3 w i ∧ take033_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take033_3 w) = mass w / 2 := by
    norm_num [mass, take033_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap4 : ∀ i, 0 ≤ take033_4 w i ∧ take033_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take033_4 w) = mass w / 2 := by
    norm_num [mass, take033_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap5 : ∀ i, 0 ≤ take033_5 w i ∧ take033_5 w i ≤ w i := by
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
  have mass5 : mass (take033_5 w) = mass w / 2 := by
    norm_num [mass, take033_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f8 w)) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * ((-(cut30 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi6 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut36 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap6 : ∀ i, 0 ≤ take033_6 w i ∧ take033_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take033_6 w) = mass w / 2 := by
    norm_num [mass, take033_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap7 : ∀ i, 0 ≤ take033_7 w i ∧ take033_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take033_7 w) = mass w / 2 := by
    norm_num [mass, take033_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi8 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + (1 / 2 : ℝ) * (f9 w)) + ((1 / 2 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (cut36 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap8 : ∀ i, 0 ≤ take033_8 w i ∧ take033_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take033_8 w) = mass w / 2 := by
    norm_num [mass, take033_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi9 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (cut34 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap9 : ∀ i, 0 ≤ take033_9 w i ∧ take033_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take033_9 w) = mass w / 2 := by
    norm_num [mass, take033_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi10 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f9 w)) + (f19 w + ((-(cut1 w)) + cut36 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap10 : ∀ i, 0 ≤ take033_10 w i ∧ take033_10 w i ≤ w i := by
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
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take033_10 w) = mass w / 2 := by
    norm_num [mass, take033_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f19 w + (cut0 w + cut36 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have hi11 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36] ; ring
  have cap11 : ∀ i, 0 ≤ take033_11 w i ∧ take033_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take033_11 w) = mass w / 2 := by
    norm_num [mass, take033_11] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((7 / 250 : ℝ) * (energy (take033_0 w)) + ((13 / 1000 : ℝ) * (energy (take033_1 w)) + (101 / 1000 : ℝ) * (energy (take033_2 w)))) + ((1 / 20 : ℝ) * (energy (take033_3 w)) + ((23 / 250 : ℝ) * (energy (take033_4 w)) + (9 / 500 : ℝ) * (energy (take033_5 w))))) + (((14 / 125 : ℝ) * (energy (take033_6 w)) + ((131 / 500 : ℝ) * (energy (take033_7 w)) + (1 / 500 : ℝ) * (energy (take033_8 w)))) + ((201 / 1000 : ℝ) * (energy (take033_9 w)) + ((3 / 250 : ℝ) * (energy (take033_10 w)) + (109 / 1000 : ℝ) * (energy (take033_11 w)))))) := by
    calc
      0 ≤ ((((((((47 / 125 : ℝ) * ((w 1) * (f2 w)) + (169 / 1000 : ℝ) * ((w 1) * (cut36 w))) + ((9 / 200 : ℝ) * ((w 4) * (cut34 w)) + ((71 / 500 : ℝ) * ((w 4) * (cut36 w)) + (29 / 125 : ℝ) * ((w 6) * (f1 w))))) + (((26 / 125 : ℝ) * ((w 6) * (f9 w)) + (31 / 250 : ℝ) * ((w 6) * ((-(cut13 w))))) + ((21 / 200 : ℝ) * ((w 7) * (cut36 w)) + ((117 / 1000 : ℝ) * ((w 10) * ((-(cut13 w)))) + (157 / 1000 : ℝ) * ((w 10) * ((-(cut30 w)))))))) + ((((9 / 40 : ℝ) * ((f0 w) * (f2 w)) + (47 / 250 : ℝ) * ((f0 w) * (f16 w))) + ((49 / 1000 : ℝ) * ((f0 w) * (f19 w)) + ((73 / 500 : ℝ) * ((f0 w) * (f20 w)) + (33 / 50 : ℝ) * ((f0 w) * (cut0 w))))) + (((243 / 1000 : ℝ) * ((f0 w) * (cut36 w)) + (369 / 1000 : ℝ) * ((f1 w) * (f17 w))) + ((163 / 1000 : ℝ) * ((f1 w) * (f19 w)) + ((23 / 500 : ℝ) * ((f1 w) * (cut0 w)) + (69 / 500 : ℝ) * ((f1 w) * (cut36 w))))))) + (((((33 / 500 : ℝ) * ((f2 w) * (f2 w)) + (33 / 500 : ℝ) * ((f2 w) * (f6 w))) + ((431 / 1000 : ℝ) * ((f2 w) * (f9 w)) + ((357 / 1000 : ℝ) * ((f2 w) * (f10 w)) + (67 / 500 : ℝ) * ((f2 w) * (f12 w))))) + (((23 / 500 : ℝ) * ((f2 w) * (f13 w)) + (49 / 250 : ℝ) * ((f2 w) * (f16 w))) + ((127 / 250 : ℝ) * ((f2 w) * (f19 w)) + ((659 / 1000 : ℝ) * ((f2 w) * (cut34 w)) + (23 / 500 : ℝ) * ((f4 w) * (f13 w)))))) + ((((67 / 500 : ℝ) * ((f4 w) * (f16 w)) + (11 / 500 : ℝ) * ((f4 w) * (f17 w))) + ((69 / 500 : ℝ) * ((f4 w) * (f20 w)) + ((9 / 250 : ℝ) * ((f4 w) * (cut0 w)) + (1 / 25 : ℝ) * ((f4 w) * (cut36 w))))) + (((1 / 4 : ℝ) * ((f6 w) * (f9 w)) + ((131 / 1000 : ℝ) * ((f6 w) * (cut36 w)) + (239 / 1000 : ℝ) * ((f7 w) * (f7 w)))) + ((169 / 1000 : ℝ) * ((f7 w) * (f9 w)) + ((161 / 1000 : ℝ) * ((f7 w) * (f16 w)) + (21 / 500 : ℝ) * ((f7 w) * (f17 w)))))))) + ((((((3 / 100 : ℝ) * ((f7 w) * (f19 w)) + (161 / 1000 : ℝ) * ((f7 w) * (f20 w))) + ((21 / 500 : ℝ) * ((f7 w) * (cut0 w)) + ((193 / 1000 : ℝ) * ((f7 w) * (cut34 w)) + (17 / 125 : ℝ) * ((f8 w) * (f16 w))))) + (((7 / 500 : ℝ) * ((f8 w) * (f19 w)) + (57 / 500 : ℝ) * ((f8 w) * (f20 w))) + ((19 / 500 : ℝ) * ((f8 w) * (cut0 w)) + ((1 / 8 : ℝ) * ((f8 w) * (cut36 w)) + (29 / 500 : ℝ) * ((f9 w) * (f10 w)))))) + ((((21 / 1000 : ℝ) * ((f9 w) * (f14 w)) + (39 / 200 : ℝ) * ((f9 w) * (f19 w))) + ((21 / 1000 : ℝ) * ((f9 w) * (cut35 w)) + ((179 / 1000 : ℝ) * ((f10 w) * (f19 w)) + (117 / 1000 : ℝ) * ((f14 w) * ((-(cut13 w))))))) + (((1 / 50 : ℝ) * ((f15 w) * (cut34 w)) + (7 / 25 : ℝ) * ((f16 w) * (f19 w))) + ((7 / 250 : ℝ) * ((f17 w) * ((-(cut13 w)))) + ((3 / 50 : ℝ) * ((f17 w) * (cut35 w)) + (117 / 1000 : ℝ) * ((f18 w) * (f18 w))))))) + (((((117 / 1000 : ℝ) * ((f18 w) * ((-(cut13 w)))) + (163 / 1000 : ℝ) * ((f18 w) * ((-(cut30 w))))) + ((221 / 500 : ℝ) * ((f19 w) * (f19 w)) + ((71 / 1000 : ℝ) * ((f19 w) * (cut0 w)) + (123 / 500 : ℝ) * ((f19 w) * (cut34 w))))) + (((73 / 250 : ℝ) * ((f19 w) * (cut36 w)) + (3 / 1000 : ℝ) * ((f20 w) * (cut34 w))) + ((1 / 50 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + ((1 / 125 : ℝ) * ((cut0 w) * ((-(cut33 w)))) + (9 / 125 : ℝ) * (((-(cut13 w))) * (cut34 w)))))) + ((((1 / 200 : ℝ) * (((-(cut30 w))) * ((-(cut30 w)))) + (1 / 50 : ℝ) * ((cut34 w) * (cut34 w))) + ((379 / 1000 : ℝ) * ((cut34 w) * (cut36 w)) + ((111 / 64000 : ℝ) * (w 0 * w 0) + (111 / 32000 : ℝ) * (w 0 * w 1)))) + (((87 / 32000 : ℝ) * (w 0 * w 2) + ((131 / 32000 : ℝ) * (w 0 * w 3) + (131 / 32000 : ℝ) * (w 0 * w 4))) + ((119 / 32000 : ℝ) * (w 0 * w 5) + ((167 / 32000 : ℝ) * (w 0 * w 6) + (87 / 32000 : ℝ) * (w 0 * w 7)))))))) + (((((((183 / 32000 : ℝ) * (w 0 * w 8) + (71 / 32000 : ℝ) * (w 0 * w 9)) + ((119 / 32000 : ℝ) * (w 0 * w 10) + ((107 / 32000 : ℝ) * (w 0 * w 11) + (147 / 32000 : ℝ) * (w 0 * w 12)))) + (((111 / 64000 : ℝ) * (w 1 * w 1) + (87 / 32000 : ℝ) * (w 1 * w 2)) + ((131 / 32000 : ℝ) * (w 1 * w 3) + ((99 / 32000 : ℝ) * (w 1 * w 4) + (119 / 32000 : ℝ) * (w 1 * w 5))))) + ((((27 / 6400 : ℝ) * (w 1 * w 6) + (119 / 32000 : ℝ) * (w 1 * w 7)) + ((183 / 32000 : ℝ) * (w 1 * w 8) + ((103 / 32000 : ℝ) * (w 1 * w 9) + (87 / 32000 : ℝ) * (w 1 * w 10)))) + (((139 / 32000 : ℝ) * (w 1 * w 11) + (23 / 6400 : ℝ) * (w 1 * w 12)) + ((127 / 64000 : ℝ) * (w 2 * w 2) + ((171 / 32000 : ℝ) * (w 2 * w 3) + (171 / 32000 : ℝ) * (w 2 * w 4)))))) + (((((19 / 6400 : ℝ) * (w 2 * w 5) + (111 / 32000 : ℝ) * (w 2 * w 6)) + ((159 / 32000 : ℝ) * (w 2 * w 7) + ((127 / 32000 : ℝ) * (w 2 * w 8) + (111 / 32000 : ℝ) * (w 2 * w 9)))) + (((159 / 32000 : ℝ) * (w 2 * w 10) + (23 / 6400 : ℝ) * (w 2 * w 11)) + ((31 / 6400 : ℝ) * (w 2 * w 12) + ((87 / 64000 : ℝ) * (w 3 * w 3) + (87 / 32000 : ℝ) * (w 3 * w 4))))) + ((((3 / 1280 : ℝ) * (w 3 * w 5) + (123 / 32000 : ℝ) * (w 3 * w 6)) + ((139 / 32000 : ℝ) * (w 3 * w 7) + ((139 / 32000 : ℝ) * (w 3 * w 8) + (31 / 6400 : ℝ) * (w 3 * w 9)))) + (((107 / 32000 : ℝ) * (w 3 * w 10) + ((159 / 32000 : ℝ) * (w 3 * w 11) + (103 / 32000 : ℝ) * (w 3 * w 12))) + ((87 / 64000 : ℝ) * (w 4 * w 4) + ((3 / 1280 : ℝ) * (w 4 * w 5) + (91 / 32000 : ℝ) * (w 4 * w 6))))))) + ((((((139 / 32000 : ℝ) * (w 4 * w 7) + (139 / 32000 : ℝ) * (w 4 * w 8)) + ((31 / 6400 : ℝ) * (w 4 * w 9) + ((107 / 32000 : ℝ) * (w 4 * w 10) + (159 / 32000 : ℝ) * (w 4 * w 11)))) + (((103 / 32000 : ℝ) * (w 4 * w 12) + (127 / 64000 : ℝ) * (w 5 * w 5)) + ((111 / 32000 : ℝ) * (w 5 * w 6) + ((19 / 6400 : ℝ) * (w 5 * w 7) + (19 / 6400 : ℝ) * (w 5 * w 8))))) + ((((111 / 32000 : ℝ) * (w 5 * w 9) + (19 / 6400 : ℝ) * (w 5 * w 10)) + ((147 / 32000 : ℝ) * (w 5 * w 11) + ((123 / 32000 : ℝ) * (w 5 * w 12) + (19 / 12800 : ℝ) * (w 6 * w 6)))) + (((79 / 32000 : ℝ) * (w 6 * w 7) + ((79 / 32000 : ℝ) * (w 6 * w 8) + (127 / 32000 : ℝ) * (w 6 * w 9))) + ((79 / 32000 : ℝ) * (w 6 * w 10) + ((131 / 32000 : ℝ) * (w 6 * w 11) + (107 / 32000 : ℝ) * (w 6 * w 12)))))) + (((((127 / 64000 : ℝ) * (w 7 * w 7) + (127 / 32000 : ℝ) * (w 7 * w 8)) + ((143 / 32000 : ℝ) * (w 7 * w 9) + ((159 / 32000 : ℝ) * (w 7 * w 10) + (51 / 32000 : ℝ) * (w 7 * w 11)))) + (((31 / 6400 : ℝ) * (w 7 * w 12) + (63 / 64000 : ℝ) * (w 8 * w 8)) + ((143 / 32000 : ℝ) * (w 8 * w 9) + ((63 / 32000 : ℝ) * (w 8 * w 10) + (23 / 6400 : ℝ) * (w 8 * w 11))))) + ((((91 / 32000 : ℝ) * (w 8 * w 12) + (19 / 12800 : ℝ) * (w 9 * w 9)) + ((143 / 32000 : ℝ) * (w 9 * w 10) + ((99 / 32000 : ℝ) * (w 9 * w 11) + (171 / 32000 : ℝ) * (w 9 * w 12)))) + (((127 / 64000 : ℝ) * (w 10 * w 10) + ((147 / 32000 : ℝ) * (w 10 * w 11) + (91 / 32000 : ℝ) * (w 10 * w 12))) + ((39 / 64000 : ℝ) * (w 11 * w 11) + ((111 / 32000 : ℝ) * (w 11 * w 12) + (11 / 12800 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h42)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h22)) (mul_nonneg (by norm_num) (mul_nonneg h6 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h37)) (mul_nonneg (by norm_num) (mul_nonneg h10 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h34)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h29)) (mul_nonneg (by norm_num) (mul_nonneg h17 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h42)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h40)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h41)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, take033_0, take033_1, take033_2, take033_3, take033_4, take033_5, take033_6, take033_7, take033_8, take033_9, take033_10, take033_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take033_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take033_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take033_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take033_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take033_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take033_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take033_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take033_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take033_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take033_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take033_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take033_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell033
end E128Session82f0.QFull
