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

def take038_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take038_1 (w : W) : W := fun i => match i.val with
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

def take038_2 (w : W) : W := fun i => match i.val with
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

def take038_3 (w : W) : W := fun i => match i.val with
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

def take038_4 (w : W) : W := fun i => match i.val with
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

def take038_5 (w : W) : W := fun i => match i.val with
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

def take038_6 (w : W) : W := fun i => match i.val with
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

def take038_7 (w : W) : W := fun i => match i.val with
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

def take038_8 (w : W) : W := fun i => match i.val with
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

def take038_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take038_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take038_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take038_12 (w : W) : W := fun i => match i.val with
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

theorem cell038 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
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
    (_h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ (-(cut37 w)))
    (_h44 : 0 ≤ (-(cut40 w)))
    (h45 : 0 ≤ cut41 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap0 : ∀ i, 0 ≤ take038_0 w i ∧ take038_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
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
  have mass0 : mass (take038_0 w) = mass w / 2 := by
    norm_num [mass, take038_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap1 : ∀ i, 0 ≤ take038_1 w i ∧ take038_1 w i ≤ w i := by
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
  have mass1 : mass (take038_1 w) = mass w / 2 := by
    norm_num [mass, take038_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut40 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f8 w)) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut37 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap2 : ∀ i, 0 ≤ take038_2 w i ∧ take038_2 w i ≤ w i := by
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
  have mass2 : mass (take038_2 w) = mass w / 2 := by
    norm_num [mass, take038_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap3 : ∀ i, 0 ≤ take038_3 w i ∧ take038_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take038_3 w) = mass w / 2 := by
    norm_num [mass, take038_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap4 : ∀ i, 0 ≤ take038_4 w i ∧ take038_4 w i ≤ w i := by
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
  have mass4 : mass (take038_4 w) = mass w / 2 := by
    norm_num [mass, take038_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap5 : ∀ i, 0 ≤ take038_5 w i ∧ take038_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take038_5 w) = mass w / 2 := by
    norm_num [mass, take038_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap6 : ∀ i, 0 ≤ take038_6 w i ∧ take038_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take038_6 w) = mass w / 2 := by
    norm_num [mass, take038_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap7 : ∀ i, 0 ≤ take038_7 w i ∧ take038_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take038_7 w) = mass w / 2 := by
    norm_num [mass, take038_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap8 : ∀ i, 0 ≤ take038_8 w i ∧ take038_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take038_8 w) = mass w / 2 := by
    norm_num [mass, take038_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut37 w)) + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut40 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap9 : ∀ i, 0 ≤ take038_9 w i ∧ take038_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
  have mass9 : mass (take038_9 w) = mass w / 2 := by
    norm_num [mass, take038_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap10 : ∀ i, 0 ≤ take038_10 w i ∧ take038_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take038_10 w) = mass w / 2 := by
    norm_num [mass, take038_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi11 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap11 : ∀ i, 0 ≤ take038_11 w i ∧ take038_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take038_11 w) = mass w / 2 := by
    norm_num [mass, take038_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi12 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (cut34 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap12 : ∀ i, 0 ≤ take038_12 w i ∧ take038_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take038_12 w) = mass w / 2 := by
    norm_num [mass, take038_12] ; ring
  have square0 : 0 ≤ (699 / 2500000 : ℝ) * (((((4 * (w 1) + (-(w 2))) + (w 3 + ((-3) * (w 4) + (-(w 5))))) + (((-4) * (w 6) + 2 * (w 8)) + (2 * (w 9) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (2331 / 20000000 : ℝ) * (((((w 0 + 2 * (w 2)) + (2 * (w 3) + (2 * (w 4) + 2 * (w 5)))) + ((w 6 + ((-3) * (w 7) + (-3) * (w 8))) + ((-2) * (w 9) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (97979 / 100000000 : ℝ) * (((((2 * (w 0) + (5 * (w 1) + 2 * (w 2))) + (w 3 + ((-3) * (w 4) + (-3) * (w 5)))) + (((-8) * (w 6) + (w 8 + (-2) * (w 9))) + ((-2) * (w 10) + (4 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (132409 / 100000000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + 3 * (w 2))) + ((-3) * (w 3) + ((-5) * (w 4) + (-8) * (w 5)))) + (((-5) * (w 6) + (3 * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (104793 / 100000000 : ℝ) * (((((3 * (w 0) + 7 * (w 1)) + (3 * (w 2) + (3 * (w 3) + (-(w 5))))) + (((-3) * (w 6) + ((-3) * (w 7) + (-5) * (w 8))) + ((-(w 9)) + ((-7) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (32429 / 50000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (w 2 + w 3)) + (((-(w 6)) + (-(w 7))) + ((-2) * (w 8) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (15303 / 100000000 : ℝ) * (((((5 * (w 0) + (w 1 + 2 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-5) * (w 5)))) + (((-5) * (w 6) + ((-(w 8)) + (-(w 9)))) + ((-3) * (w 10) + (8 * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (2283 / 25000000 : ℝ) * (((((w 0 + ((-6) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + w 9)) + (2 * (w 10) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (1017 / 400000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (2 * (w 2) + ((-(w 3)) + (-(w 4))))) + (((-3) * (w 5) + ((-3) * (w 6) + (-(w 7)))) + ((-(w 10)) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (20241 / 50000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (3 * (w 4) + ((-2) * (w 5) + 4 * (w 6)))) + (((-4) * (w 7) + ((-3) * (w 8) + (-(w 9)))) + ((-2) * (w 10) + ((-6) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (73481 / 50000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + w 2)) + (w 3 + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-2) * (w 10) + ((-7) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (3731 / 20000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + w 2)) + (w 3 + ((-3) * (w 4) + (-6) * (w 5)))) + (((-4) * (w 6) + ((-2) * (w 7) + 8 * (w 8))) + ((4 * (w 9) + 2 * (w 10)) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (56781 / 50000000 : ℝ) * (((((8 * (w 0) + (7 * (w 1) + 4 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + (-7) * (w 5)))) + (((-7) * (w 6) + ((-(w 7)) + (-6) * (w 8))) + (((-(w 9)) + (-7) * (w 10)) + (3 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (2861 / 25000000 : ℝ) * (((((4 * (w 1) + w 3) + ((-2) * (w 4) + ((-(w 5)) + (-6) * (w 6)))) + (((-(w 7)) + (4 * (w 8) + w 9)) + (w 10 + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (53383 / 100000000 : ℝ) * (((((8 * (w 0) + 5 * (w 1)) + (6 * (w 2) + ((-8) * (w 5) + (-(w 6))))) + (((-5) * (w 7) + ((-2) * (w 8) + (-2) * (w 9))) + ((-7) * (w 10) + ((-4) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (12069 / 50000000 : ℝ) * (((((4 * (w 0) + (6 * (w 1) + 3 * (w 2))) + (2 * (w 3) + ((-(w 4)) + (-5) * (w 5)))) + (((-3) * (w 6) + ((-4) * (w 7) + 2 * (w 8))) + ((2 * (w 9) + w 10) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (7 / 125000 : ℝ) * (((((4 * (w 0) + (8 * (w 1) + w 2)) + ((-4) * (w 4) + ((-3) * (w 5) + (-8) * (w 6)))) + ((2 * (w 7) + ((-7) * (w 8) + (-3) * (w 9))) + ((-5) * (w 10) + (7 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (919 / 100000000 : ℝ) * (((((4 * (w 0) + (-3) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + (-5) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + 3 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square18 : 0 ≤ (66873 / 100000000 : ℝ) * (((((w 0 + (-3) * (w 3)) + ((-(w 4)) + ((-2) * (w 5) + (-2) * (w 6)))) + ((w 7 + (6 * (w 8) + w 9)) + ((-2) * (w 10) + (5 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square19 : 0 ≤ (116161 / 100000000 : ℝ) * (((((8 * (w 0) + 7 * (w 1)) + (6 * (w 2) + ((-3) * (w 4) + (-8) * (w 5)))) + (((-7) * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-3) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square20 : 0 ≤ (18863 / 50000000 : ℝ) * (((((w 0 + ((-(w 2)) + (-4) * (w 3))) + ((-2) * (w 4) + ((-2) * (w 5) + (-3) * (w 6)))) + ((2 * (w 7) + (3 * (w 8) + 2 * (w 9))) + ((-(w 10)) + (7 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((27209 / 10000000 : ℝ) * (energy (take038_0 w)) + ((4267409 / 100000000 : ℝ) * (energy (take038_1 w)) + (8403611 / 100000000 : ℝ) * (energy (take038_2 w)))) + ((3109757 / 100000000 : ℝ) * (energy (take038_3 w)) + ((10303229 / 100000000 : ℝ) * (energy (take038_4 w)) + (2678801 / 100000000 : ℝ) * (energy (take038_5 w))))) + (((22726611 / 100000000 : ℝ) * (energy (take038_6 w)) + ((329039 / 100000000 : ℝ) * (energy (take038_7 w)) + (8659919 / 50000000 : ℝ) * (energy (take038_8 w)))) + (((1605737 / 25000000 : ℝ) * (energy (take038_9 w)) + (78867 / 2500000 : ℝ) * (energy (take038_10 w))) + ((26887 / 100000000 : ℝ) * (energy (take038_11 w)) + (209851 / 1000000 : ℝ) * (energy (take038_12 w)))))) := by
    calc
      0 ≤ ((((((((535043 / 12500000 : ℝ) * ((w 0) * (f2 w)) + (2115027 / 25000000 : ℝ) * ((w 1) * (f2 w))) + ((4147 / 20000000 : ℝ) * ((w 1) * ((-(cut37 w)))) + ((2863 / 250000 : ℝ) * ((w 3) * (f8 w)) + (17843 / 3125000 : ℝ) * ((w 3) * (f15 w))))) + (((1414999 / 25000000 : ℝ) * ((w 4) * (f2 w)) + (547981 / 25000000 : ℝ) * ((w 6) * (f0 w))) + ((2391533 / 20000000 : ℝ) * ((w 6) * (f1 w)) + ((271663 / 1562500 : ℝ) * ((w 6) * (f2 w)) + (9866659 / 100000000 : ℝ) * ((w 6) * (f9 w)))))) + ((((3937677 / 25000000 : ℝ) * ((w 6) * (f10 w)) + (7308943 / 100000000 : ℝ) * ((w 6) * (cut0 w))) + ((2846787 / 25000000 : ℝ) * ((w 6) * ((-(cut13 w)))) + ((1340919 / 4000000 : ℝ) * ((w 6) * ((-(cut37 w)))) + (362799 / 2000000 : ℝ) * ((w 8) * (f2 w))))) + (((2495333 / 25000000 : ℝ) * ((f0 w) * (f2 w)) + ((11859633 / 50000000 : ℝ) * ((f0 w) * (f20 w)) + (5894833 / 100000000 : ℝ) * ((f0 w) * (cut0 w)))) + ((7171327 / 50000000 : ℝ) * ((f2 w) * (f9 w)) + ((7416357 / 50000000 : ℝ) * ((f2 w) * (f11 w)) + (17706769 / 100000000 : ℝ) * ((f2 w) * (f16 w))))))) + (((((64496 / 390625 : ℝ) * ((f2 w) * (f17 w)) + (7267319 / 100000000 : ℝ) * ((f2 w) * (f20 w))) + ((4896411 / 50000000 : ℝ) * ((f2 w) * (cut34 w)) + ((598797 / 6250000 : ℝ) * ((f2 w) * (cut41 w)) + (20262593 / 100000000 : ℝ) * ((f4 w) * (f9 w))))) + (((551651 / 5000000 : ℝ) * ((f4 w) * (f12 w)) + (11004883 / 50000000 : ℝ) * ((f4 w) * (f20 w))) + ((117211 / 20000000 : ℝ) * ((f5 w) * (f20 w)) + ((5133389 / 100000000 : ℝ) * ((f6 w) * (f10 w)) + (3165901 / 100000000 : ℝ) * ((f6 w) * (f17 w)))))) + ((((138461 / 20000000 : ℝ) * ((f6 w) * ((-(cut1 w)))) + (5022941 / 100000000 : ℝ) * ((f6 w) * ((-(cut37 w))))) + ((2130943 / 50000000 : ℝ) * ((f6 w) * (cut41 w)) + ((10266009 / 100000000 : ℝ) * ((f7 w) * (f20 w)) + (86643 / 20000000 : ℝ) * ((f8 w) * (f20 w))))) + (((5212943 / 100000000 : ℝ) * ((f8 w) * (cut41 w)) + ((10351243 / 100000000 : ℝ) * ((f9 w) * (f14 w)) + (1506829 / 20000000 : ℝ) * ((f10 w) * (f12 w)))) + ((3011061 / 100000000 : ℝ) * ((f10 w) * (f19 w)) + ((284491 / 5000000 : ℝ) * ((f10 w) * (f20 w)) + (22219669 / 100000000 : ℝ) * ((f10 w) * (cut0 w)))))))) + ((((((1655663 / 100000000 : ℝ) * ((f10 w) * (cut35 w)) + (7524521 / 100000000 : ℝ) * ((f12 w) * (f15 w))) + ((7190967 / 100000000 : ℝ) * ((f12 w) * ((-(cut30 w)))) + ((3346583 / 25000000 : ℝ) * ((f14 w) * (f16 w)) + (15446661 / 100000000 : ℝ) * ((f19 w) * ((-(cut1 w))))))) + (((4418029 / 100000000 : ℝ) * ((f20 w) * ((-(cut1 w)))) + (289069 / 4000000 : ℝ) * ((f20 w) * ((-(cut33 w))))) + ((999513 / 50000000 : ℝ) * ((f20 w) * ((-(cut37 w)))) + ((358081 / 10000000 : ℝ) * ((cut0 w) * ((-(cut33 w)))) + (2315249 / 100000000 : ℝ) * ((cut0 w) * (cut41 w)))))) + ((((5237761 / 100000000 : ℝ) * (((-(cut1 w))) * ((-(cut13 w)))) + (1339207 / 12500000 : ℝ) * (((-(cut1 w))) * (cut41 w))) + ((135863 / 1562500 : ℝ) * (((-(cut13 w))) * ((-(cut37 w)))) + ((1503909 / 20000000 : ℝ) * (((-(cut13 w))) * (cut41 w)) + (699 / 2500000 : ℝ) * (((((4 * (w 1) + (-(w 2))) + (w 3 + ((-3) * (w 4) + (-(w 5))))) + (((-4) * (w 6) + 2 * (w 8)) + (2 * (w 9) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2)))) + (((2331 / 20000000 : ℝ) * (((((w 0 + 2 * (w 2)) + (2 * (w 3) + (2 * (w 4) + 2 * (w 5)))) + ((w 6 + ((-3) * (w 7) + (-3) * (w 8))) + ((-2) * (w 9) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) + ((97979 / 100000000 : ℝ) * (((((2 * (w 0) + (5 * (w 1) + 2 * (w 2))) + (w 3 + ((-3) * (w 4) + (-3) * (w 5)))) + (((-8) * (w 6) + (w 8 + (-2) * (w 9))) + ((-2) * (w 10) + (4 * (w 11) + (-3) * (w 12)))))) ^ 2) + (132409 / 100000000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + 3 * (w 2))) + ((-3) * (w 3) + ((-5) * (w 4) + (-8) * (w 5)))) + (((-5) * (w 6) + (3 * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-4) * (w 12)))))) ^ 2))) + ((104793 / 100000000 : ℝ) * (((((3 * (w 0) + 7 * (w 1)) + (3 * (w 2) + (3 * (w 3) + (-(w 5))))) + (((-3) * (w 6) + ((-3) * (w 7) + (-5) * (w 8))) + ((-(w 9)) + ((-7) * (w 11) + 8 * (w 12)))))) ^ 2) + ((32429 / 50000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (w 2 + w 3)) + (((-(w 6)) + (-(w 7))) + ((-2) * (w 8) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + (15303 / 100000000 : ℝ) * (((((5 * (w 0) + (w 1 + 2 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-5) * (w 5)))) + (((-5) * (w 6) + ((-(w 8)) + (-(w 9)))) + ((-3) * (w 10) + (8 * (w 11) + (-5) * (w 12)))))) ^ 2)))))) + (((((2283 / 25000000 : ℝ) * (((((w 0 + ((-6) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + w 9)) + (2 * (w 10) + ((-(w 11)) + w 12))))) ^ 2) + (1017 / 400000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (2 * (w 2) + ((-(w 3)) + (-(w 4))))) + (((-3) * (w 5) + ((-3) * (w 6) + (-(w 7)))) + ((-(w 10)) + (w 11 + (-(w 12))))))) ^ 2)) + ((20241 / 50000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (3 * (w 4) + ((-2) * (w 5) + 4 * (w 6)))) + (((-4) * (w 7) + ((-3) * (w 8) + (-(w 9)))) + ((-2) * (w 10) + ((-6) * (w 11) + 8 * (w 12)))))) ^ 2) + ((73481 / 50000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + w 2)) + (w 3 + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-2) * (w 10) + ((-7) * (w 11) + 8 * (w 12)))))) ^ 2) + (3731 / 20000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + w 2)) + (w 3 + ((-3) * (w 4) + (-6) * (w 5)))) + (((-4) * (w 6) + ((-2) * (w 7) + 8 * (w 8))) + ((4 * (w 9) + 2 * (w 10)) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2)))) + (((56781 / 50000000 : ℝ) * (((((8 * (w 0) + (7 * (w 1) + 4 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + (-7) * (w 5)))) + (((-7) * (w 6) + ((-(w 7)) + (-6) * (w 8))) + (((-(w 9)) + (-7) * (w 10)) + (3 * (w 11) + w 12))))) ^ 2) + (2861 / 25000000 : ℝ) * (((((4 * (w 1) + w 3) + ((-2) * (w 4) + ((-(w 5)) + (-6) * (w 6)))) + (((-(w 7)) + (4 * (w 8) + w 9)) + (w 10 + (w 11 + (-3) * (w 12)))))) ^ 2)) + ((53383 / 100000000 : ℝ) * (((((8 * (w 0) + 5 * (w 1)) + (6 * (w 2) + ((-8) * (w 5) + (-(w 6))))) + (((-5) * (w 7) + ((-2) * (w 8) + (-2) * (w 9))) + ((-7) * (w 10) + ((-4) * (w 11) + 7 * (w 12)))))) ^ 2) + ((12069 / 50000000 : ℝ) * (((((4 * (w 0) + (6 * (w 1) + 3 * (w 2))) + (2 * (w 3) + ((-(w 4)) + (-5) * (w 5)))) + (((-3) * (w 6) + ((-4) * (w 7) + 2 * (w 8))) + ((2 * (w 9) + w 10) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2) + (7 / 125000 : ℝ) * (((((4 * (w 0) + (8 * (w 1) + w 2)) + ((-4) * (w 4) + ((-3) * (w 5) + (-8) * (w 6)))) + ((2 * (w 7) + ((-7) * (w 8) + (-3) * (w 9))) + ((-5) * (w 10) + (7 * (w 11) + (-2) * (w 12)))))) ^ 2))))) + ((((919 / 100000000 : ℝ) * (((((4 * (w 0) + (-3) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + (-5) * (w 5)))) + ((3 * (w 6) + ((-(w 7)) + 3 * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + (66873 / 100000000 : ℝ) * (((((w 0 + (-3) * (w 3)) + ((-(w 4)) + ((-2) * (w 5) + (-2) * (w 6)))) + ((w 7 + (6 * (w 8) + w 9)) + ((-2) * (w 10) + (5 * (w 11) + (-8) * (w 12)))))) ^ 2)) + ((116161 / 100000000 : ℝ) * (((((8 * (w 0) + 7 * (w 1)) + (6 * (w 2) + ((-3) * (w 4) + (-8) * (w 5)))) + (((-7) * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-3) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((18863 / 50000000 : ℝ) * (((((w 0 + ((-(w 2)) + (-4) * (w 3))) + ((-2) * (w 4) + ((-2) * (w 5) + (-3) * (w 6)))) + ((2 * (w 7) + (3 * (w 8) + 2 * (w 9))) + ((-(w 10)) + (7 * (w 11) + (-8) * (w 12)))))) ^ 2) + (1119 / 3200000000 : ℝ) * (w 0 * w 0)))) + (((327 / 320000000 : ℝ) * (w 0 * w 1) + ((1529 / 1600000000 : ℝ) * (w 0 * w 2) + (2753 / 1600000000 : ℝ) * (w 0 * w 3))) + ((2879 / 1600000000 : ℝ) * (w 0 * w 4) + ((831 / 320000000 : ℝ) * (w 0 * w 5) + (3003 / 1600000000 : ℝ) * (w 0 * w 6)))))))) + (((((((3079 / 1600000000 : ℝ) * (w 0 * w 7) + (471 / 320000000 : ℝ) * (w 0 * w 8)) + ((2467 / 1600000000 : ℝ) * (w 0 * w 9) + ((659 / 320000000 : ℝ) * (w 0 * w 10) + (3127 / 1600000000 : ℝ) * (w 0 * w 11)))) + (((1859 / 1600000000 : ℝ) * (w 0 * w 12) + (1351 / 3200000000 : ℝ) * (w 1 * w 1)) + ((2109 / 1600000000 : ℝ) * (w 1 * w 2) + ((386986917 / 1600000000 : ℝ) * (w 1 * w 3) + (3187 / 1600000000 : ℝ) * (w 1 * w 4))))) + ((((3583 / 1600000000 : ℝ) * (w 1 * w 5) + (3631 / 1600000000 : ℝ) * (w 1 * w 6)) + ((2459 / 1600000000 : ℝ) * (w 1 * w 7) + ((2423 / 1600000000 : ℝ) * (w 1 * w 8) + (2727 / 1600000000 : ℝ) * (w 1 * w 9)))) + (((3427 / 1600000000 : ℝ) * (w 1 * w 10) + ((367 / 320000000 : ℝ) * (w 1 * w 11) + (2999 / 1600000000 : ℝ) * (w 1 * w 12))) + ((1779 / 3200000000 : ℝ) * (w 2 * w 2) + ((2763 / 1600000000 : ℝ) * (w 2 * w 3) + (2697 / 1600000000 : ℝ) * (w 2 * w 4)))))) + (((((3717 / 1600000000 : ℝ) * (w 2 * w 5) + (2709 / 1600000000 : ℝ) * (w 2 * w 6)) + ((2977 / 1600000000 : ℝ) * (w 2 * w 7) + ((2269 / 1600000000 : ℝ) * (w 2 * w 8) + (2397 / 1600000000 : ℝ) * (w 2 * w 9)))) + (((3033 / 1600000000 : ℝ) * (w 2 * w 10) + (2961 / 1600000000 : ℝ) * (w 2 * w 11)) + ((2109 / 1600000000 : ℝ) * (w 2 * w 12) + ((2403 / 3200000000 : ℝ) * (w 3 * w 3) + (2529 / 1600000000 : ℝ) * (w 3 * w 4))))) + ((((2253 / 1600000000 : ℝ) * (w 3 * w 5) + (2637 / 1600000000 : ℝ) * (w 3 * w 6)) + ((2361 / 1600000000 : ℝ) * (w 3 * w 7) + ((2357 / 1600000000 : ℝ) * (w 3 * w 8) + (529 / 320000000 : ℝ) * (w 3 * w 9)))) + (((2577 / 1600000000 : ℝ) * (w 3 * w 10) + ((1993 / 1600000000 : ℝ) * (w 3 * w 11) + (3013 / 1600000000 : ℝ) * (w 3 * w 12))) + ((87 / 128000000 : ℝ) * (w 4 * w 4) + ((2107 / 1600000000 : ℝ) * (w 4 * w 5) + (1979 / 1600000000 : ℝ) * (w 4 * w 6))))))) + ((((((2583 / 1600000000 : ℝ) * (w 4 * w 7) + (2451 / 1600000000 : ℝ) * (w 4 * w 8)) + ((2467 / 1600000000 : ℝ) * (w 4 * w 9) + ((2287 / 1600000000 : ℝ) * (w 4 * w 10) + (507 / 320000000 : ℝ) * (w 4 * w 11)))) + (((2499 / 1600000000 : ℝ) * (w 4 * w 12) + (663 / 3200000000 : ℝ) * (w 5 * w 5)) + ((1959 / 1600000000 : ℝ) * (w 5 * w 6) + ((359 / 320000000 : ℝ) * (w 5 * w 7) + (2607 / 1600000000 : ℝ) * (w 5 * w 8))))) + ((((2639 / 1600000000 : ℝ) * (w 5 * w 9) + (351 / 320000000 : ℝ) * (w 5 * w 10)) + ((1571 / 1600000000 : ℝ) * (w 5 * w 11) + ((691 / 320000000 : ℝ) * (w 5 * w 12) + (331 / 640000000 : ℝ) * (w 6 * w 6)))) + (((107 / 64000000 : ℝ) * (w 6 * w 7) + ((2399 / 1600000000 : ℝ) * (w 6 * w 8) + (483 / 320000000 : ℝ) * (w 6 * w 9))) + ((2059 / 1600000000 : ℝ) * (w 6 * w 10) + ((2707 / 1600000000 : ℝ) * (w 6 * w 11) + (2383 / 1600000000 : ℝ) * (w 6 * w 12)))))) + (((((419 / 640000000 : ℝ) * (w 7 * w 7) + (2923 / 1600000000 : ℝ) * (w 7 * w 8)) + ((2603 / 1600000000 : ℝ) * (w 7 * w 9) + ((2247 / 1600000000 : ℝ) * (w 7 * w 10) + (2079 / 1600000000 : ℝ) * (w 7 * w 11)))) + (((2843 / 1600000000 : ℝ) * (w 7 * w 12) + (2407 / 3200000000 : ℝ) * (w 8 * w 8)) + ((2279 / 1600000000 : ℝ) * (w 8 * w 9) + ((2179 / 1600000000 : ℝ) * (w 8 * w 10) + (3563 / 1600000000 : ℝ) * (w 8 * w 11))))) + ((((1767 / 1600000000 : ℝ) * (w 8 * w 12) + (2279 / 3200000000 : ℝ) * (w 9 * w 9)) + ((2291 / 1600000000 : ℝ) * (w 9 * w 10) + ((559 / 320000000 : ℝ) * (w 9 * w 11) + (2487 / 1600000000 : ℝ) * (w 9 * w 12)))) + (((1823 / 3200000000 : ℝ) * (w 10 * w 10) + ((2279 / 1600000000 : ℝ) * (w 10 * w 11) + (3043 / 1600000000 : ℝ) * (w 10 * w 12))) + ((2671 / 3200000000 : ℝ) * (w 11 * w 11) + ((2107 / 1600000000 : ℝ) * (w 11 * w 12) + (2919 / 3200000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h13))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h43)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h45)) square0))) (add_nonneg (add_nonneg square1 (add_nonneg square2 square3)) (add_nonneg square4 (add_nonneg square5 square6))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11))) (add_nonneg (add_nonneg square12 square13) (add_nonneg square14 (add_nonneg square15 square16)))) (add_nonneg (add_nonneg (add_nonneg square17 square18) (add_nonneg square19 (add_nonneg square20 (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41, take038_0, take038_1, take038_2, take038_3, take038_4, take038_5, take038_6, take038_7, take038_8, take038_9, take038_10, take038_11, take038_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take038_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take038_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take038_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take038_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take038_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take038_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take038_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take038_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take038_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take038_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take038_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take038_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take038_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell038
end E128Session82f0.QFull
