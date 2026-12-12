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

def take059_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take059_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take059_2 (w : W) : W := fun i => match i.val with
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

def take059_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))

def take059_4 (w : W) : W := fun i => match i.val with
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

def take059_5 (w : W) : W := fun i => match i.val with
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

def take059_6 (w : W) : W := fun i => match i.val with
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

def take059_7 (w : W) : W := fun i => match i.val with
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

def take059_8 (w : W) : W := fun i => match i.val with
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

def take059_9 (w : W) : W := fun i => match i.val with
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

def take059_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell059 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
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
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ (-(cut50 w)))
    (h41 : 0 ≤ (-(cut59 w)))
    (h42 : 0 ≤ cut62 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut62 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi0 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut59 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap0 : ∀ i, 0 ≤ take059_0 w i ∧ take059_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take059_0 w) = mass w / 2 := by
    norm_num [mass, take059_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut62 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut59 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap1 : ∀ i, 0 ≤ take059_1 w i ∧ take059_1 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take059_1 w) = mass w / 2 := by
    norm_num [mass, take059_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap2 : ∀ i, 0 ≤ take059_2 w i ∧ take059_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take059_2 w) = mass w / 2 := by
    norm_num [mass, take059_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap3 : ∀ i, 0 ≤ take059_3 w i ∧ take059_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take059_3 w) = mass w / 2 := by
    norm_num [mass, take059_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap4 : ∀ i, 0 ≤ take059_4 w i ∧ take059_4 w i ≤ w i := by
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
  have mass4 : mass (take059_4 w) = mass w / 2 := by
    norm_num [mass, take059_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi5 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut48 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap5 : ∀ i, 0 ≤ take059_5 w i ∧ take059_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
  have mass5 : mass (take059_5 w) = mass w / 2 := by
    norm_num [mass, take059_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap6 : ∀ i, 0 ≤ take059_6 w i ∧ take059_6 w i ≤ w i := by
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
  have mass6 : mass (take059_6 w) = mass w / 2 := by
    norm_num [mass, take059_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f4 w) + (1 / 4 : ℝ) * (f6 w)) + ((1 / 4 : ℝ) * (f13 w) + ((1 / 4 : ℝ) * (f14 w) + (1 / 4 : ℝ) * (f15 w)))) + (((3 / 4 : ℝ) * (cut45 w) + ((1 / 2 : ℝ) * (cut46 w) + (1 / 4 : ℝ) * ((-(cut48 w))))) + ((1 / 4 : ℝ) * ((-(cut50 w))) + ((1 / 4 : ℝ) * ((-(cut59 w))) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap7 : ∀ i, 0 ≤ take059_7 w i ∧ take059_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take059_7 w) = mass w / 2 := by
    norm_num [mass, take059_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi8 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap8 : ∀ i, 0 ≤ take059_8 w i ∧ take059_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take059_8 w) = mass w / 2 := by
    norm_num [mass, take059_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap9 : ∀ i, 0 ≤ take059_9 w i ∧ take059_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take059_9 w) = mass w / 2 := by
    norm_num [mass, take059_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut59 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi10 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut62 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap10 : ∀ i, 0 ≤ take059_10 w i ∧ take059_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take059_10 w) = mass w / 2 := by
    norm_num [mass, take059_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1329 / 20000 : ℝ) * (energy (take059_0 w)) + (851 / 12500 : ℝ) * (energy (take059_1 w))) + ((8613 / 100000 : ℝ) * (energy (take059_2 w)) + ((631 / 5000 : ℝ) * (energy (take059_3 w)) + (2433 / 25000 : ℝ) * (energy (take059_4 w))))) + (((14 / 625 : ℝ) * (energy (take059_5 w)) + ((1001 / 10000 : ℝ) * (energy (take059_6 w)) + (6971 / 100000 : ℝ) * (energy (take059_7 w)))) + ((56 / 625 : ℝ) * (energy (take059_8 w)) + ((10633 / 50000 : ℝ) * (energy (take059_9 w)) + (1227 / 20000 : ℝ) * (energy (take059_10 w)))))) := by
    calc
      0 ≤ ((((((((11513 / 50000 : ℝ) * ((w 1) * ((-(cut59 w)))) + (10143 / 100000 : ℝ) * ((w 2) * (f19 w))) + ((431 / 6250 : ℝ) * ((w 6) * (f4 w)) + ((31 / 500 : ℝ) * ((w 6) * (f13 w)) + (87 / 1250 : ℝ) * ((w 6) * (f17 w))))) + (((4449 / 20000 : ℝ) * ((w 6) * (cut45 w)) + (13857 / 100000 : ℝ) * ((w 6) * ((-(cut59 w))))) + ((35567 / 100000 : ℝ) * ((w 10) * (f17 w)) + ((18263 / 100000 : ℝ) * ((f2 w) * (f3 w)) + (9959 / 100000 : ℝ) * ((f2 w) * (f6 w)))))) + ((((29783 / 100000 : ℝ) * ((f2 w) * (f7 w)) + (6343 / 100000 : ℝ) * ((f2 w) * (f9 w))) + ((22923 / 100000 : ℝ) * ((f2 w) * (f16 w)) + ((457 / 12500 : ℝ) * ((f2 w) * (f20 w)) + (3181 / 12500 : ℝ) * ((f2 w) * ((-(cut0 w))))))) + (((1873 / 4000 : ℝ) * ((f2 w) * (cut45 w)) + (22971 / 100000 : ℝ) * ((f2 w) * ((-(cut47 w))))) + ((15311 / 50000 : ℝ) * ((f2 w) * (cut62 w)) + ((4153 / 20000 : ℝ) * ((f3 w) * (f19 w)) + (441 / 6250 : ℝ) * ((f3 w) * ((-(cut50 w))))))))) + (((((17749 / 100000 : ℝ) * ((f4 w) * (f19 w)) + (1147 / 4000 : ℝ) * ((f4 w) * ((-(cut0 w))))) + ((2289 / 25000 : ℝ) * ((f6 w) * (f6 w)) + ((87 / 10000 : ℝ) * ((f6 w) * (f9 w)) + (12587 / 100000 : ℝ) * ((f7 w) * (f7 w))))) + (((10999 / 50000 : ℝ) * ((f7 w) * (cut45 w)) + (1241 / 25000 : ℝ) * ((f7 w) * ((-(cut50 w))))) + ((143 / 25000 : ℝ) * ((f8 w) * (f9 w)) + ((5569 / 100000 : ℝ) * ((f8 w) * (f19 w)) + (24371 / 100000 : ℝ) * ((f8 w) * ((-(cut59 w)))))))) + ((((18969 / 50000 : ℝ) * ((f8 w) * (cut62 w)) + (143 / 25000 : ℝ) * ((f9 w) * (f13 w))) + ((4463 / 20000 : ℝ) * ((f9 w) * (f17 w)) + ((7071 / 100000 : ℝ) * ((f9 w) * (f20 w)) + (27099 / 100000 : ℝ) * ((f10 w) * (f10 w))))) + (((16821 / 100000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (1053 / 6250 : ℝ) * ((f10 w) * (cut46 w))) + ((30617 / 100000 : ℝ) * ((f10 w) * ((-(cut50 w)))) + ((29437 / 100000 : ℝ) * ((f12 w) * (cut46 w)) + (8703 / 50000 : ℝ) * ((f12 w) * ((-(cut50 w)))))))))) + ((((((5569 / 100000 : ℝ) * ((f13 w) * (f19 w)) + (539 / 20000 : ℝ) * ((f14 w) * ((-(cut0 w))))) + ((2131 / 50000 : ℝ) * ((f14 w) * (cut46 w)) + ((2811 / 100000 : ℝ) * ((f15 w) * ((-(cut59 w)))) + (2659 / 50000 : ℝ) * ((f16 w) * (f16 w))))) + (((307 / 4000 : ℝ) * ((f16 w) * (f17 w)) + (321 / 50000 : ℝ) * ((f16 w) * (f20 w))) + ((12267 / 100000 : ℝ) * ((f16 w) * (cut46 w)) + ((16271 / 100000 : ℝ) * ((f16 w) * ((-(cut50 w)))) + (8383 / 100000 : ℝ) * ((f16 w) * (cut62 w)))))) + ((((307 / 4000 : ℝ) * ((f17 w) * (f20 w)) + (13793 / 100000 : ℝ) * ((f17 w) * (cut46 w))) + ((2381 / 100000 : ℝ) * ((f18 w) * (f20 w)) + ((7389 / 20000 : ℝ) * ((f19 w) * (cut45 w)) + (8819 / 50000 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((6971 / 100000 : ℝ) * ((f20 w) * ((-(cut48 w)))) + (187 / 4000 : ℝ) * ((f20 w) * (cut62 w))) + ((20287 / 100000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((12693 / 50000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (431 / 6250 : ℝ) * (((-(cut0 w))) * ((-(cut50 w))))))))) + (((((533 / 4000 : ℝ) * (((-(cut0 w))) * ((-(cut59 w)))) + (5339 / 50000 : ℝ) * ((cut45 w) * (cut49 w))) + ((423 / 20000 : ℝ) * ((cut46 w) * (cut46 w)) + ((12871 / 100000 : ℝ) * ((cut46 w) * ((-(cut48 w)))) + (2343 / 50000 : ℝ) * ((cut46 w) * ((-(cut50 w))))))) + (((881 / 50000 : ℝ) * ((cut46 w) * ((-(cut59 w)))) + (5997 / 25000 : ℝ) * (((-(cut48 w))) * ((-(cut50 w))))) + ((1573 / 100000 : ℝ) * (((-(cut50 w))) * (cut62 w)) + ((4143 / 100000 : ℝ) * ((cut62 w) * (cut62 w)) + (533 / 6400000 : ℝ) * (w 0 * w 0))))) + ((((533 / 3200000 : ℝ) * (w 0 * w 1) + (477 / 3200000 : ℝ) * (w 0 * w 2)) + ((381 / 3200000 : ℝ) * (w 0 * w 3) + ((317 / 3200000 : ℝ) * (w 0 * w 4) + (89 / 640000 : ℝ) * (w 0 * w 5)))) + (((473 / 3200000 : ℝ) * (w 0 * w 6) + (421 / 3200000 : ℝ) * (w 0 * w 7)) + ((97 / 640000 : ℝ) * (w 0 * w 8) + ((457 / 3200000 : ℝ) * (w 0 * w 9) + (453 / 3200000 : ℝ) * (w 0 * w 10)))))))) + (((((((21 / 128000 : ℝ) * (w 0 * w 11) + (109 / 640000 : ℝ) * (w 0 * w 12)) + ((533 / 6400000 : ℝ) * (w 1 * w 1) + ((477 / 3200000 : ℝ) * (w 1 * w 2) + (89 / 640000 : ℝ) * (w 1 * w 3)))) + (((317 / 3200000 : ℝ) * (w 1 * w 4) + (89 / 640000 : ℝ) * (w 1 * w 5)) + ((473 / 3200000 : ℝ) * (w 1 * w 6) + ((421 / 3200000 : ℝ) * (w 1 * w 7) + (97 / 640000 : ℝ) * (w 1 * w 8))))) + ((((457 / 3200000 : ℝ) * (w 1 * w 9) + (453 / 3200000 : ℝ) * (w 1 * w 10)) + ((21 / 128000 : ℝ) * (w 1 * w 11) + ((109 / 640000 : ℝ) * (w 1 * w 12) + (97 / 1280000 : ℝ) * (w 2 * w 2)))) + (((97 / 640000 : ℝ) * (w 2 * w 3) + (517 / 3200000 : ℝ) * (w 2 * w 4)) + ((97 / 640000 : ℝ) * (w 2 * w 5) + ((481 / 3200000 : ℝ) * (w 2 * w 6) + (21 / 128000 : ℝ) * (w 2 * w 7)))))) + (((((461 / 3200000 : ℝ) * (w 2 * w 8) + (93 / 640000 : ℝ) * (w 2 * w 9)) + ((493 / 3200000 : ℝ) * (w 2 * w 10) + ((469 / 3200000 : ℝ) * (w 2 * w 11) + (489 / 3200000 : ℝ) * (w 2 * w 12)))) + (((97 / 1280000 : ℝ) * (w 3 * w 3) + (517 / 3200000 : ℝ) * (w 3 * w 4)) + ((97 / 640000 : ℝ) * (w 3 * w 5) + ((449 / 3200000 : ℝ) * (w 3 * w 6) + (21 / 128000 : ℝ) * (w 3 * w 7))))) + ((((461 / 3200000 : ℝ) * (w 3 * w 8) + (93 / 640000 : ℝ) * (w 3 * w 9)) + ((493 / 3200000 : ℝ) * (w 3 * w 10) + ((469 / 3200000 : ℝ) * (w 3 * w 11) + (489 / 3200000 : ℝ) * (w 3 * w 12)))) + (((613 / 6400000 : ℝ) * (w 4 * w 4) + (517 / 3200000 : ℝ) * (w 4 * w 5)) + ((449 / 3200000 : ℝ) * (w 4 * w 6) + ((589 / 3200000 : ℝ) * (w 4 * w 7) + (429 / 3200000 : ℝ) * (w 4 * w 8))))))) + ((((((93 / 640000 : ℝ) * (w 4 * w 9) + (21 / 128000 : ℝ) * (w 4 * w 10)) + ((81 / 640000 : ℝ) * (w 4 * w 11) + ((489 / 3200000 : ℝ) * (w 4 * w 12) + (97 / 1280000 : ℝ) * (w 5 * w 5)))) + (((481 / 3200000 : ℝ) * (w 5 * w 6) + (493 / 3200000 : ℝ) * (w 5 * w 7)) + ((493 / 3200000 : ℝ) * (w 5 * w 8) + ((93 / 640000 : ℝ) * (w 5 * w 9) + (493 / 3200000 : ℝ) * (w 5 * w 10))))) + ((((437 / 3200000 : ℝ) * (w 5 * w 11) + (457 / 3200000 : ℝ) * (w 5 * w 12)) + ((541 / 6400000 : ℝ) * (w 6 * w 6) + ((17 / 128000 : ℝ) * (w 6 * w 7) + (521 / 3200000 : ℝ) * (w 6 * w 8)))) + (((493 / 3200000 : ℝ) * (w 6 * w 9) + (489 / 3200000 : ℝ) * (w 6 * w 10)) + ((93 / 640000 : ℝ) * (w 6 * w 11) + ((97 / 640000 : ℝ) * (w 6 * w 12) + (113 / 1280000 : ℝ) * (w 7 * w 7)))))) + (((((437 / 3200000 : ℝ) * (w 7 * w 8) + (101 / 640000 : ℝ) * (w 7 * w 9)) + ((533 / 3200000 : ℝ) * (w 7 * w 10) + ((413 / 3200000 : ℝ) * (w 7 * w 11) + (401 / 3200000 : ℝ) * (w 7 * w 12)))) + (((501 / 6400000 : ℝ) * (w 8 * w 8) + (441 / 3200000 : ℝ) * (w 8 * w 9)) + ((501 / 3200000 : ℝ) * (w 8 * w 10) + ((477 / 3200000 : ℝ) * (w 8 * w 11) + (497 / 3200000 : ℝ) * (w 8 * w 12))))) + ((((509 / 6400000 : ℝ) * (w 9 * w 9) + (473 / 3200000 : ℝ) * (w 9 * w 10)) + ((513 / 3200000 : ℝ) * (w 9 * w 11) + ((81 / 640000 : ℝ) * (w 9 * w 12) + (501 / 6400000 : ℝ) * (w 10 * w 10)))) + (((413 / 3200000 : ℝ) * (w 10 * w 11) + (433 / 3200000 : ℝ) * (w 10 * w 12)) + ((517 / 6400000 : ℝ) * (w 11 * w 11) + ((409 / 3200000 : ℝ) * (w 11 * w 12) + (621 / 6400000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h41)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (mul_nonneg (by norm_num) (mul_nonneg h6 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h42)) (mul_nonneg (by norm_num) (mul_nonneg h22 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (mul_nonneg (by norm_num) (mul_nonneg h25 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h32)) (mul_nonneg (by norm_num) (mul_nonneg h27 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h30)) (mul_nonneg (by norm_num) (mul_nonneg h29 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (mul_nonneg (by norm_num) (mul_nonneg h29 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h33)) (mul_nonneg (by norm_num) (mul_nonneg h30 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h41)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (mul_nonneg (by norm_num) (mul_nonneg h36 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h41)) (mul_nonneg (by norm_num) (mul_nonneg h38 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62, take059_0, take059_1, take059_2, take059_3, take059_4, take059_5, take059_6, take059_7, take059_8, take059_9, take059_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take059_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take059_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take059_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take059_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take059_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take059_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take059_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take059_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take059_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take059_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take059_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell059
end E128Session82f0.QFull
