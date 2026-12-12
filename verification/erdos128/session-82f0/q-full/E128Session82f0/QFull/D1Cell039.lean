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

def take039_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take039_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take039_2 (w : W) : W := fun i => match i.val with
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

def take039_3 (w : W) : W := fun i => match i.val with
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

def take039_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take039_5 (w : W) : W := fun i => match i.val with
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

def take039_6 (w : W) : W := fun i => match i.val with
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

def take039_7 (w : W) : W := fun i => match i.val with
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

def take039_8 (w : W) : W := fun i => match i.val with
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

def take039_9 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))

def take039_10 (w : W) : W := fun i => match i.val with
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

def take039_11 (w : W) : W := fun i => match i.val with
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

def take039_12 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take039_13 (w : W) : W := fun i => match i.val with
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

def take039_14 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => mass w / 2 - (((w 1 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take039_15 (w : W) : W := fun i => match i.val with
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

theorem cell039 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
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
    (_h40 : 0 ≤ cut34 w)
    (_h41 : 0 ≤ cut35 w)
    (_h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ (-(cut37 w)))
    (_h44 : 0 ≤ (-(cut40 w)))
    (h45 : 0 ≤ (-(cut41 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut41 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap0 : ∀ i, 0 ≤ take039_0 w i ∧ take039_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take039_0 w) = mass w / 2 := by
    norm_num [mass, take039_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut41 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap1 : ∀ i, 0 ≤ take039_1 w i ∧ take039_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take039_1 w) = mass w / 2 := by
    norm_num [mass, take039_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap2 : ∀ i, 0 ≤ take039_2 w i ∧ take039_2 w i ≤ w i := by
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
  have mass2 : mass (take039_2 w) = mass w / 2 := by
    norm_num [mass, take039_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut40 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f8 w)) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut37 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap3 : ∀ i, 0 ≤ take039_3 w i ∧ take039_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take039_3 w) = mass w / 2 := by
    norm_num [mass, take039_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f17 w + (cut0 w + cut35 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi4 : 0 ≤ w 5 - (mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut41 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap4 : ∀ i, 0 ≤ take039_4 w i ∧ take039_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take039_4 w) = mass w / 2 := by
    norm_num [mass, take039_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut41 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap5 : ∀ i, 0 ≤ take039_5 w i ∧ take039_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take039_5 w) = mass w / 2 := by
    norm_num [mass, take039_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap6 : ∀ i, 0 ≤ take039_6 w i ∧ take039_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take039_6 w) = mass w / 2 := by
    norm_num [mass, take039_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap7 : ∀ i, 0 ≤ take039_7 w i ∧ take039_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass7 : mass (take039_7 w) = mass w / 2 := by
    norm_num [mass, take039_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap8 : ∀ i, 0 ≤ take039_8 w i ∧ take039_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass8 : mass (take039_8 w) = mass w / 2 := by
    norm_num [mass, take039_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi9 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + (f2 w + (1 / 2 : ℝ) * (f10 w))) + ((1 / 2 : ℝ) * ((-(cut1 w))) + ((1 / 2 : ℝ) * ((-(cut33 w))) + (1 / 2 : ℝ) * ((-(cut37 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap9 : ∀ i, 0 ≤ take039_9 w i ∧ take039_9 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
  have mass9 : mass (take039_9 w) = mass w / 2 := by
    norm_num [mass, take039_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi10 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap10 : ∀ i, 0 ≤ take039_10 w i ∧ take039_10 w i ≤ w i := by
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
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take039_10 w) = mass w / 2 := by
    norm_num [mass, take039_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi11 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap11 : ∀ i, 0 ≤ take039_11 w i ∧ take039_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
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
  have mass11 : mass (take039_11 w) = mass w / 2 := by
    norm_num [mass, take039_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut41 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi12 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f17 w + (cut0 w + cut35 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap12 : ∀ i, 0 ≤ take039_12 w i ∧ take039_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take039_12 w) = mass w / 2 := by
    norm_num [mass, take039_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f8 w)) + ((1 / 2 : ℝ) * (f17 w) + ((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut37 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi13 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut40 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap13 : ∀ i, 0 ≤ take039_13 w i ∧ take039_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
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
  have mass13 : mass (take039_13 w) = mass w / 2 := by
    norm_num [mass, take039_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - (((w 1 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut37 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi14 : 0 ≤ w 2 - (mass w / 2 - (((w 1 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut40 w)) + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap14 : ∀ i, 0 ≤ take039_14 w i ∧ take039_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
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
  have mass14 : mass (take039_14 w) = mass w / 2 := by
    norm_num [mass, take039_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have hi15 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f19 w + ((-(cut1 w)) + cut35 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41] ; ring
  have cap15 : ∀ i, 0 ≤ take039_15 w i ∧ take039_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass15 : mass (take039_15 w) = mass w / 2 := by
    norm_num [mass, take039_15] ; ring
  have square0 : 0 ≤ (89 / 125000 : ℝ) * (((((3 * (w 1) + w 4) + (5 * (w 5) + w 6)) + ((2 * (w 7) + (-8) * (w 8)) + ((-2) * (w 9) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1233 / 1000000 : ℝ) * (((((2 * (w 0) + 3 * (w 2)) + ((-6) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((2 * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (6 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (379 / 1000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (3 * (w 2) + ((-6) * (w 4) + (-2) * (w 5)))) + ((4 * (w 7) + ((-2) * (w 8) + (-(w 9)))) + (6 * (w 10) + (4 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (369 / 1000000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 7) + (-(w 8))) + (3 * (w 10) + (2 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (223 / 250000 : ℝ) * (((((w 1 + (-(w 3))) + ((-(w 4)) + (-4) * (w 5))) + ((6 * (w 8) + 2 * (w 9)) + ((-2) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (23489 / 1000000 : ℝ) * ((((w 5 + (-2) * (w 8)) + ((-(w 9)) + (w 10 + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (13 / 62500 : ℝ) * (((((w 2 + w 3) + (2 * (w 4) + (2 * (w 5) + 2 * (w 7)))) + (((-3) * (w 8) + (-8) * (w 9)) + ((-8) * (w 10) + (4 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (499 / 50000 : ℝ) * (((((2 * (w 0) + (w 1 + 2 * (w 2))) + (w 3 + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-(w 10)) + ((-4) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((6451 / 250000 : ℝ) * (energy (take039_0 w)) + (15217 / 500000 : ℝ) * (energy (take039_1 w))) + ((1607 / 100000 : ℝ) * (energy (take039_2 w)) + (86609 / 1000000 : ℝ) * (energy (take039_3 w)))) + (((5497 / 500000 : ℝ) * (energy (take039_4 w)) + (69459 / 1000000 : ℝ) * (energy (take039_5 w))) + ((249 / 3125 : ℝ) * (energy (take039_6 w)) + (1173 / 250000 : ℝ) * (energy (take039_7 w))))) + ((((2011 / 1000000 : ℝ) * (energy (take039_8 w)) + (49149 / 500000 : ℝ) * (energy (take039_9 w))) + ((37869 / 200000 : ℝ) * (energy (take039_10 w)) + (46079 / 250000 : ℝ) * (energy (take039_11 w)))) + (((6047 / 250000 : ℝ) * (energy (take039_12 w)) + (37339 / 1000000 : ℝ) * (energy (take039_13 w))) + ((10417 / 1000000 : ℝ) * (energy (take039_14 w)) + (16293 / 125000 : ℝ) * (energy (take039_15 w)))))) := by
    calc
      0 ≤ ((((((((4739 / 500000 : ℝ) * ((w 0) * (f2 w)) + (21383 / 500000 : ℝ) * ((w 1) * (f9 w))) + ((271 / 10000 : ℝ) * ((w 1) * ((-(cut37 w)))) + ((669 / 500000 : ℝ) * ((w 3) * (f4 w)) + (38259 / 500000 : ℝ) * ((w 3) * (f8 w))))) + (((12881 / 1000000 : ℝ) * ((w 3) * (f10 w)) + (5493 / 250000 : ℝ) * ((w 3) * ((-(cut33 w))))) + ((43161 / 500000 : ℝ) * ((w 3) * ((-(cut41 w)))) + ((18019 / 1000000 : ℝ) * ((w 6) * (f0 w)) + (183829 / 500000 : ℝ) * ((w 6) * (f2 w)))))) + ((((7989 / 50000 : ℝ) * ((w 6) * (f9 w)) + (523381 / 1000000 : ℝ) * ((w 6) * (f10 w))) + ((204397 / 1000000 : ℝ) * ((w 6) * (f12 w)) + ((10313 / 250000 : ℝ) * ((w 6) * (f16 w)) + (63869 / 250000 : ℝ) * ((w 6) * ((-(cut37 w))))))) + (((124321 / 500000 : ℝ) * ((w 6) * ((-(cut41 w)))) + (245239 / 1000000 : ℝ) * ((w 7) * (f2 w))) + ((139 / 12500 : ℝ) * ((w 10) * (f4 w)) + ((250661 / 1000000 : ℝ) * ((f0 w) * (f2 w)) + (118839 / 1000000 : ℝ) * ((f0 w) * (f20 w))))))) + (((((106143 / 500000 : ℝ) * ((f0 w) * (cut0 w)) + (14941 / 200000 : ℝ) * ((f2 w) * (f2 w))) + ((49233 / 250000 : ℝ) * ((f2 w) * (f4 w)) + ((62653 / 1000000 : ℝ) * ((f2 w) * (f5 w)) + (150677 / 1000000 : ℝ) * ((f2 w) * (f6 w))))) + (((8521 / 250000 : ℝ) * ((f2 w) * (f12 w)) + (80179 / 250000 : ℝ) * ((f2 w) * (f16 w))) + ((42983 / 250000 : ℝ) * ((f2 w) * (f17 w)) + ((6481 / 50000 : ℝ) * ((f2 w) * (f19 w)) + (212083 / 1000000 : ℝ) * ((f2 w) * (f20 w)))))) + ((((22317 / 250000 : ℝ) * ((f4 w) * (f9 w)) + (55193 / 1000000 : ℝ) * ((f4 w) * (f12 w))) + ((85831 / 1000000 : ℝ) * ((f4 w) * (f19 w)) + ((1597 / 100000 : ℝ) * ((f4 w) * (f20 w)) + (183 / 5000 : ℝ) * ((f6 w) * (f6 w))))) + (((13209 / 500000 : ℝ) * ((f6 w) * (f8 w)) + ((31319 / 500000 : ℝ) * ((f6 w) * (f17 w)) + (44361 / 500000 : ℝ) * ((f6 w) * (f18 w)))) + ((12261 / 500000 : ℝ) * ((f7 w) * (f10 w)) + ((5787 / 125000 : ℝ) * ((f7 w) * (f20 w)) + (32669 / 1000000 : ℝ) * ((f7 w) * ((-(cut13 w)))))))))) + ((((((689 / 50000 : ℝ) * ((f8 w) * (f19 w)) + (10207 / 100000 : ℝ) * ((f9 w) * (f14 w))) + ((3311 / 1000000 : ℝ) * ((f9 w) * (f20 w)) + ((22507 / 1000000 : ℝ) * ((f9 w) * ((-(cut30 w)))) + (17049 / 125000 : ℝ) * ((f10 w) * (f16 w))))) + (((14727 / 250000 : ℝ) * ((f10 w) * (f17 w)) + (72123 / 1000000 : ℝ) * ((f10 w) * (f20 w))) + ((140459 / 1000000 : ℝ) * ((f10 w) * (cut0 w)) + ((14141 / 250000 : ℝ) * ((f12 w) * (f14 w)) + (2407 / 250000 : ℝ) * ((f12 w) * ((-(cut37 w)))))))) + ((((47403 / 1000000 : ℝ) * ((f12 w) * ((-(cut41 w)))) + (87877 / 500000 : ℝ) * ((f14 w) * (f16 w))) + ((12393 / 1000000 : ℝ) * ((f14 w) * ((-(cut41 w)))) + ((12713 / 1000000 : ℝ) * ((f17 w) * (f18 w)) + (101919 / 500000 : ℝ) * ((f17 w) * (f19 w))))) + (((27637 / 1000000 : ℝ) * ((f18 w) * (f18 w)) + (30377 / 1000000 : ℝ) * ((f18 w) * (f19 w))) + ((289209 / 1000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + ((1264 / 15625 : ℝ) * ((f19 w) * ((-(cut37 w)))) + (9889 / 125000 : ℝ) * ((f20 w) * ((-(cut33 w))))))))) + (((((38301 / 1000000 : ℝ) * ((f20 w) * ((-(cut37 w)))) + (3543 / 500000 : ℝ) * ((f20 w) * ((-(cut41 w))))) + ((17893 / 250000 : ℝ) * (((-(cut1 w))) * ((-(cut13 w)))) + ((817 / 25000 : ℝ) * (((-(cut13 w))) * ((-(cut37 w)))) + (89 / 125000 : ℝ) * (((((3 * (w 1) + w 4) + (5 * (w 5) + w 6)) + ((2 * (w 7) + (-8) * (w 8)) + ((-2) * (w 9) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2)))) + (((1233 / 1000000 : ℝ) * (((((2 * (w 0) + 3 * (w 2)) + ((-6) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((2 * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (6 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) + (379 / 1000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (3 * (w 2) + ((-6) * (w 4) + (-2) * (w 5)))) + ((4 * (w 7) + ((-2) * (w 8) + (-(w 9)))) + (6 * (w 10) + (4 * (w 11) + (-3) * (w 12)))))) ^ 2)) + ((369 / 1000000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 7) + (-(w 8))) + (3 * (w 10) + (2 * (w 11) + (-2) * (w 12)))))) ^ 2) + ((223 / 250000 : ℝ) * (((((w 1 + (-(w 3))) + ((-(w 4)) + (-4) * (w 5))) + ((6 * (w 8) + 2 * (w 9)) + ((-2) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2) + (23489 / 1000000 : ℝ) * ((((w 5 + (-2) * (w 8)) + ((-(w 9)) + (w 10 + w 12)))) ^ 2))))) + ((((13 / 62500 : ℝ) * (((((w 2 + w 3) + (2 * (w 4) + (2 * (w 5) + 2 * (w 7)))) + (((-3) * (w 8) + (-8) * (w 9)) + ((-8) * (w 10) + (4 * (w 11) + w 12))))) ^ 2) + (499 / 50000 : ℝ) * (((((2 * (w 0) + (w 1 + 2 * (w 2))) + (w 3 + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + ((-3) * (w 7) + (-(w 8)))) + ((-(w 10)) + ((-4) * (w 11) + 4 * (w 12)))))) ^ 2)) + ((3099 / 64000000 : ℝ) * (w 0 * w 0) + ((3091 / 32000000 : ℝ) * (w 0 * w 1) + (3187 / 32000000 : ℝ) * (w 0 * w 2)))) + (((3039 / 32000000 : ℝ) * (w 0 * w 3) + ((3299 / 32000000 : ℝ) * (w 0 * w 4) + (3047 / 32000000 : ℝ) * (w 0 * w 5))) + ((3131 / 32000000 : ℝ) * (w 0 * w 6) + ((2947 / 32000000 : ℝ) * (w 0 * w 7) + (3003 / 32000000 : ℝ) * (w 0 * w 8)))))))) + (((((((3187 / 32000000 : ℝ) * (w 0 * w 9) + (3063 / 32000000 : ℝ) * (w 0 * w 10)) + ((2791 / 32000000 : ℝ) * (w 0 * w 11) + ((3263 / 32000000 : ℝ) * (w 0 * w 12) + (3147 / 64000000 : ℝ) * (w 1 * w 1)))) + (((3243 / 32000000 : ℝ) * (w 1 * w 2) + (7877207 / 32000000 : ℝ) * (w 1 * w 3)) + ((2971 / 32000000 : ℝ) * (w 1 * w 4) + ((3359 / 32000000 : ℝ) * (w 1 * w 5) + (3187 / 32000000 : ℝ) * (w 1 * w 6))))) + ((((671 / 6400000 : ℝ) * (w 1 * w 7) + (2419 / 32000000 : ℝ) * (w 1 * w 8)) + ((591 / 6400000 : ℝ) * (w 1 * w 9) + ((3279 / 32000000 : ℝ) * (w 1 * w 10) + (2943 / 32000000 : ℝ) * (w 1 * w 11)))) + (((3223 / 32000000 : ℝ) * (w 1 * w 12) + (3083 / 64000000 : ℝ) * (w 2 * w 2)) + ((587 / 6400000 : ℝ) * (w 2 * w 3) + ((3387 / 32000000 : ℝ) * (w 2 * w 4) + (3039 / 32000000 : ℝ) * (w 2 * w 5)))))) + (((((631 / 6400000 : ℝ) * (w 2 * w 6) + (2779 / 32000000 : ℝ) * (w 2 * w 7)) + ((3123 / 32000000 : ℝ) * (w 2 * w 8) + ((3339 / 32000000 : ℝ) * (w 2 * w 9) + (611 / 6400000 : ℝ) * (w 2 * w 10)))) + (((2559 / 32000000 : ℝ) * (w 2 * w 11) + (3351 / 32000000 : ℝ) * (w 2 * w 12)) + ((3427 / 64000000 : ℝ) * (w 3 * w 3) + ((3111 / 32000000 : ℝ) * (w 3 * w 4) + (623 / 6400000 : ℝ) * (w 3 * w 5))))) + ((((3103 / 32000000 : ℝ) * (w 3 * w 6) + (571 / 6400000 : ℝ) * (w 3 * w 7)) + ((3231 / 32000000 : ℝ) * (w 3 * w 8) + ((619 / 6400000 : ℝ) * (w 3 * w 9) + (2811 / 32000000 : ℝ) * (w 3 * w 10)))) + (((3083 / 32000000 : ℝ) * (w 3 * w 11) + ((3299 / 32000000 : ℝ) * (w 3 * w 12) + (99 / 2560000 : ℝ) * (w 4 * w 4))) + ((2863 / 32000000 : ℝ) * (w 4 * w 5) + ((3203 / 32000000 : ℝ) * (w 4 * w 6) + (3339 / 32000000 : ℝ) * (w 4 * w 7))))))) + ((((((551 / 6400000 : ℝ) * (w 4 * w 8) + (3163 / 32000000 : ℝ) * (w 4 * w 9)) + ((3903 / 32000000 : ℝ) * (w 4 * w 10) + ((643 / 6400000 : ℝ) * (w 4 * w 11) + (2983 / 32000000 : ℝ) * (w 4 * w 12)))) + (((3571 / 64000000 : ℝ) * (w 5 * w 5) + (127 / 1280000 : ℝ) * (w 5 * w 6)) + ((3407 / 32000000 : ℝ) * (w 5 * w 7) + ((2279 / 32000000 : ℝ) * (w 5 * w 8) + (3039 / 32000000 : ℝ) * (w 5 * w 9))))) + ((((3523 / 32000000 : ℝ) * (w 5 * w 10) + (2867 / 32000000 : ℝ) * (w 5 * w 11)) + ((3243 / 32000000 : ℝ) * (w 5 * w 12) + ((9834971 / 64000000 : ℝ) * (w 6 * w 6) + (3011 / 32000000 : ℝ) * (w 6 * w 7)))) + (((2843 / 32000000 : ℝ) * (w 6 * w 8) + (3059 / 32000000 : ℝ) * (w 6 * w 9)) + ((3063 / 32000000 : ℝ) * (w 6 * w 10) + ((571 / 6400000 : ℝ) * (w 6 * w 11) + (659 / 6400000 : ℝ) * (w 6 * w 12)))))) + (((((2987 / 64000000 : ℝ) * (w 7 * w 7) + (2979 / 32000000 : ℝ) * (w 7 * w 8)) + ((3323 / 32000000 : ℝ) * (w 7 * w 9) + ((3103 / 32000000 : ℝ) * (w 7 * w 10) + (2703 / 32000000 : ℝ) * (w 7 * w 11)))) + (((3143 / 32000000 : ℝ) * (w 7 * w 12) + (4443 / 64000000 : ℝ) * (w 8 * w 8)) + ((599 / 6400000 : ℝ) * (w 8 * w 9) + ((2807 / 32000000 : ℝ) * (w 8 * w 10) + (4103 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((2399 / 32000000 : ℝ) * (w 8 * w 12) + (2123 / 64000000 : ℝ) * (w 9 * w 9)) + ((2191 / 32000000 : ℝ) * (w 9 * w 10) + ((151 / 1280000 : ℝ) * (w 9 * w 11) + (2999 / 32000000 : ℝ) * (w 9 * w 12)))) + (((1747 / 64000000 : ℝ) * (w 10 * w 10) + ((3107 / 32000000 : ℝ) * (w 10 * w 11) + (3323 / 32000000 : ℝ) * (w 10 * w 12))) + ((3123 / 64000000 : ℝ) * (w 11 * w 11) + ((2763 / 32000000 : ℝ) * (w 11 * w 12) + (3427 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h17)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h13)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h22)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h29)) (mul_nonneg (by norm_num) (mul_nonneg h6 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h45)) (mul_nonneg (by norm_num) (mul_nonneg h7 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h23 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (mul_nonneg (by norm_num) (mul_nonneg h25 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h45)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h43)) square0))) (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5)))) (add_nonneg (add_nonneg (add_nonneg square6 square7) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut40, cut41, take039_0, take039_1, take039_2, take039_3, take039_4, take039_5, take039_6, take039_7, take039_8, take039_9, take039_10, take039_11, take039_12, take039_13, take039_14, take039_15] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take039_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take039_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take039_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take039_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take039_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take039_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take039_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take039_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take039_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take039_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take039_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take039_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take039_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take039_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take039_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take039_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15]
#print axioms cell039
end E128Session82f0.QFull
