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

def take053_0 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))

def take053_1 (w : W) : W := fun i => match i.val with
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

def take053_2 (w : W) : W := fun i => match i.val with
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

def take053_3 (w : W) : W := fun i => match i.val with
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

def take053_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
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
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take053_5 (w : W) : W := fun i => match i.val with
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

def take053_6 (w : W) : W := fun i => match i.val with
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

def take053_7 (w : W) : W := fun i => match i.val with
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

def take053_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take053_9 (w : W) : W := fun i => match i.val with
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

def take053_10 (w : W) : W := fun i => match i.val with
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

def take053_11 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell053 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ (-(cut51 w)))
    (_h42 : 0 ≤ (-(cut56 w)))
    (h43 : 0 ≤ cut57 w)
    (h44 : 0 ≤ cut58 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f3 w) + (1 / 2 : ℝ) * (f6 w)) + ((1 / 2 : ℝ) * (f7 w) + (3 / 4 : ℝ) * (cut45 w))) + (((1 / 4 : ℝ) * ((-(cut48 w))) + (1 / 4 : ℝ) * ((-(cut51 w)))) + ((1 / 4 : ℝ) * (cut57 w) + (1 / 32 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap0 : ∀ i, 0 ≤ take053_0 w i ∧ take053_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take053_0 w) = mass w / 2 := by
    norm_num [mass, take053_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut58 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut51 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap1 : ∀ i, 0 ≤ take053_1 w i ∧ take053_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take053_1 w) = mass w / 2 := by
    norm_num [mass, take053_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut58 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut51 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap2 : ∀ i, 0 ≤ take053_2 w i ∧ take053_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take053_2 w) = mass w / 2 := by
    norm_num [mass, take053_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap3 : ∀ i, 0 ≤ take053_3 w i ∧ take053_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take053_3 w) = mass w / 2 := by
    norm_num [mass, take053_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((-(cut0 w)) + cut45 w) + ((-(cut48 w)) + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap4 : ∀ i, 0 ≤ take053_4 w i ∧ take053_4 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take053_4 w) = mass w / 2 := by
    norm_num [mass, take053_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut48 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap5 : ∀ i, 0 ≤ take053_5 w i ∧ take053_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take053_5 w) = mass w / 2 := by
    norm_num [mass, take053_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap6 : ∀ i, 0 ≤ take053_6 w i ∧ take053_6 w i ≤ w i := by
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
  have mass6 : mass (take053_6 w) = mass w / 2 := by
    norm_num [mass, take053_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((((1 / 5 : ℝ) * (f4 w) + (1 / 5 : ℝ) * (f6 w)) + ((1 / 5 : ℝ) * (f10 w) + ((2 / 5 : ℝ) * (f13 w) + (1 / 5 : ℝ) * (f14 w)))) + (((2 / 5 : ℝ) * (f15 w) + ((3 / 5 : ℝ) * (cut45 w) + (2 / 5 : ℝ) * (cut46 w))) + ((1 / 5 : ℝ) * ((-(cut48 w))) + ((1 / 5 : ℝ) * ((-(cut51 w))) + (1 / 5 : ℝ) * (w 11))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap7 : ∀ i, 0 ≤ take053_7 w i ∧ take053_7 w i ≤ w i := by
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
  have mass7 : mass (take053_7 w) = mass w / 2 := by
    norm_num [mass, take053_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut51 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f4 w)) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f17 w))) + (((1 / 2 : ℝ) * ((-(cut0 w))) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * (cut46 w) + (1 / 2 : ℝ) * (w 4)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap8 : ∀ i, 0 ≤ take053_8 w i ∧ take053_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take053_8 w) = mass w / 2 := by
    norm_num [mass, take053_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap9 : ∀ i, 0 ≤ take053_9 w i ∧ take053_9 w i ≤ w i := by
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
  have mass9 : mass (take053_9 w) = mass w / 2 := by
    norm_num [mass, take053_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut51 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi10 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut58 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap10 : ∀ i, 0 ≤ take053_10 w i ∧ take053_10 w i ≤ w i := by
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
  have mass10 : mass (take053_10 w) = mass w / 2 := by
    norm_num [mass, take053_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi11 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f14 w + ((-(cut0 w)) + (-(cut51 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap11 : ∀ i, 0 ≤ take053_11 w i ∧ take053_11 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take053_11 w) = mass w / 2 := by
    norm_num [mass, take053_11] ; ring
  have square0 : 0 ≤ (9 / 20000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-(w 3)) + (w 4 + (-(w 5))))) + ((2 * (w 6) + (-2) * (w 7)) + ((-4) * (w 8) + (w 9 + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (3 / 20000 : ℝ) * (((((4 * (w 0) + w 1) + ((-4) * (w 3) + w 4)) + ((w 5 + 4 * (w 7)) + (w 8 + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (519 / 250000 : ℝ) * (((((w 1 + (-2) * (w 2)) + (2 * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-(w 6)) + (w 7 + 8 * (w 8))) + (w 9 + (w 10 + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (101 / 250000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (5 * (w 2) + ((-8) * (w 3) + (-3) * (w 4)))) + ((7 * (w 6) + 8 * (w 7)) + ((-(w 9)) + (2 * (w 10) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (283 / 500000 : ℝ) * (((((w 0 + ((-7) * (w 1) + 3 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-6) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + 4 * (w 8))) + (4 * (w 9) + (5 * (w 10) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (1067 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 2))) + ((-4) * (w 3) + (2 * (w 4) + 3 * (w 6)))) + ((3 * (w 7) + 5 * (w 8)) + (4 * (w 9) + (5 * (w 10) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (71 / 500000 : ℝ) * (((((5 * (w 0) + ((-4) * (w 1) + w 2)) + ((-4) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-5) * (w 7) + (-3) * (w 8))) + ((6 * (w 9) + 2 * (w 10)) + ((-5) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (1217 / 40000 : ℝ) * ((((w 3 + ((-(w 6)) + (-(w 7)))) + (((-(w 8)) + (-(w 9))) + ((-(w 10)) + 2 * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((49811 / 1000000 : ℝ) * (energy (take053_0 w)) + ((152499 / 1000000 : ℝ) * (energy (take053_1 w)) + (1111 / 200000 : ℝ) * (energy (take053_2 w)))) + ((179181 / 1000000 : ℝ) * (energy (take053_3 w)) + ((7131 / 250000 : ℝ) * (energy (take053_4 w)) + (9093 / 100000 : ℝ) * (energy (take053_5 w))))) + (((1304 / 15625 : ℝ) * (energy (take053_6 w)) + ((41361 / 1000000 : ℝ) * (energy (take053_7 w)) + (669 / 15625 : ℝ) * (energy (take053_8 w)))) + ((203829 / 1000000 : ℝ) * (energy (take053_9 w)) + ((3097 / 50000 : ℝ) * (energy (take053_10 w)) + (30049 / 500000 : ℝ) * (energy (take053_11 w)))))) := by
    calc
      0 ≤ ((((((((20761 / 1000000 : ℝ) * ((w 1) * (f6 w)) + (76793 / 1000000 : ℝ) * ((w 1) * (f13 w))) + ((8003 / 500000 : ℝ) * ((w 1) * (cut45 w)) + ((113 / 6250 : ℝ) * ((w 1) * (cut46 w)) + (203957 / 1000000 : ℝ) * ((w 1) * ((-(cut51 w))))))) + (((1159 / 250000 : ℝ) * ((w 2) * (f9 w)) + (80711 / 500000 : ℝ) * ((w 2) * ((-(cut0 w))))) + ((180869 / 1000000 : ℝ) * ((w 4) * (cut45 w)) + ((55343 / 500000 : ℝ) * ((w 4) * (cut50 w)) + (733 / 12500 : ℝ) * ((w 4) * ((-(cut51 w)))))))) + ((((17069 / 1000000 : ℝ) * ((w 6) * (f2 w)) + (26153 / 250000 : ℝ) * ((w 6) * (f6 w))) + ((54881 / 1000000 : ℝ) * ((w 6) * (f13 w)) + ((282141 / 1000000 : ℝ) * ((w 6) * (cut45 w)) + (30597 / 250000 : ℝ) * ((w 6) * ((-(cut51 w))))))) + (((67827 / 250000 : ℝ) * ((w 10) * (f2 w)) + ((47761 / 1000000 : ℝ) * ((w 10) * (f4 w)) + (29363 / 200000 : ℝ) * ((w 10) * ((-(cut51 w)))))) + ((4573 / 100000 : ℝ) * ((w 12) * (f2 w)) + ((1797 / 12500 : ℝ) * ((f0 w) * (f2 w)) + (40029 / 500000 : ℝ) * ((f2 w) * (f3 w))))))) + (((((65083 / 500000 : ℝ) * ((f2 w) * (f5 w)) + (72351 / 500000 : ℝ) * ((f2 w) * (f6 w))) + ((193023 / 1000000 : ℝ) * ((f2 w) * (f10 w)) + ((4859 / 50000 : ℝ) * ((f2 w) * (f11 w)) + (7379 / 250000 : ℝ) * ((f2 w) * (f13 w))))) + (((142311 / 500000 : ℝ) * ((f2 w) * (f16 w)) + (104201 / 500000 : ℝ) * ((f2 w) * (f17 w))) + ((167 / 25000 : ℝ) * ((f2 w) * ((-(cut51 w)))) + ((73229 / 500000 : ℝ) * ((f3 w) * (f19 w)) + (168401 / 1000000 : ℝ) * ((f4 w) * (f9 w)))))) + ((((16623 / 1000000 : ℝ) * ((f4 w) * (f19 w)) + (25613 / 500000 : ℝ) * ((f4 w) * ((-(cut0 w))))) + ((29451 / 500000 : ℝ) * ((f4 w) * (cut58 w)) + ((32231 / 200000 : ℝ) * ((f6 w) * (f9 w)) + (21963 / 1000000 : ℝ) * ((f6 w) * (f10 w))))) + (((51277 / 500000 : ℝ) * ((f6 w) * (f20 w)) + ((2039 / 25000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (44477 / 500000 : ℝ) * ((f7 w) * (f10 w)))) + ((5467 / 500000 : ℝ) * ((f8 w) * (cut46 w)) + ((72361 / 250000 : ℝ) * ((f8 w) * (cut58 w)) + (100671 / 1000000 : ℝ) * ((f9 w) * (f20 w)))))))) + ((((((101453 / 1000000 : ℝ) * ((f9 w) * (cut45 w)) + (59589 / 500000 : ℝ) * ((f10 w) * (f10 w))) + ((134343 / 1000000 : ℝ) * ((f10 w) * (f14 w)) + ((99523 / 1000000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (1109 / 500000 : ℝ) * ((f10 w) * (cut45 w))))) + (((649 / 8000 : ℝ) * ((f10 w) * (cut46 w)) + (9773 / 250000 : ℝ) * ((f10 w) * (cut49 w))) + ((4653 / 250000 : ℝ) * ((f10 w) * ((-(cut51 w)))) + ((40409 / 1000000 : ℝ) * ((f12 w) * (f20 w)) + (7323 / 1000000 : ℝ) * ((f12 w) * ((-(cut51 w)))))))) + ((((5987 / 200000 : ℝ) * ((f13 w) * (f20 w)) + (15077 / 500000 : ℝ) * ((f13 w) * ((-(cut0 w))))) + ((15033 / 1000000 : ℝ) * ((f14 w) * (f14 w)) + ((13251 / 500000 : ℝ) * ((f15 w) * (cut46 w)) + (64807 / 500000 : ℝ) * ((f15 w) * ((-(cut51 w))))))) + (((7663 / 200000 : ℝ) * ((f16 w) * (f20 w)) + ((2593 / 62500 : ℝ) * ((f17 w) * (f17 w)) + (170851 / 1000000 : ℝ) * ((f17 w) * (f19 w)))) + ((82633 / 1000000 : ℝ) * ((f17 w) * (f20 w)) + ((14441 / 500000 : ℝ) * ((f17 w) * (cut46 w)) + (17101 / 250000 : ℝ) * ((f17 w) * (cut58 w))))))) + (((((64767 / 250000 : ℝ) * ((f19 w) * ((-(cut48 w)))) + (5187 / 100000 : ℝ) * ((f19 w) * (cut57 w))) + ((11513 / 50000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((1407 / 500000 : ℝ) * ((f20 w) * ((-(cut47 w)))) + (6103 / 1000000 : ℝ) * ((f20 w) * ((-(cut48 w))))))) + (((1797 / 1000000 : ℝ) * ((f20 w) * ((-(cut51 w)))) + (59603 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut48 w))))) + ((9 / 20000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-(w 3)) + (w 4 + (-(w 5))))) + ((2 * (w 6) + (-2) * (w 7)) + ((-4) * (w 8) + (w 9 + 3 * (w 12)))))) ^ 2) + ((3 / 20000 : ℝ) * (((((4 * (w 0) + w 1) + ((-4) * (w 3) + w 4)) + ((w 5 + 4 * (w 7)) + (w 8 + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + (519 / 250000 : ℝ) * (((((w 1 + (-2) * (w 2)) + (2 * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-(w 6)) + (w 7 + 8 * (w 8))) + (w 9 + (w 10 + (-5) * (w 12)))))) ^ 2))))) + ((((101 / 250000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (5 * (w 2) + ((-8) * (w 3) + (-3) * (w 4)))) + ((7 * (w 6) + 8 * (w 7)) + ((-(w 9)) + (2 * (w 10) + (-6) * (w 12)))))) ^ 2) + (283 / 500000 : ℝ) * (((((w 0 + ((-7) * (w 1) + 3 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-6) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + 4 * (w 8))) + (4 * (w 9) + (5 * (w 10) + (-2) * (w 12)))))) ^ 2)) + ((1067 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 2))) + ((-4) * (w 3) + (2 * (w 4) + 3 * (w 6)))) + ((3 * (w 7) + 5 * (w 8)) + (4 * (w 9) + (5 * (w 10) + (-8) * (w 12)))))) ^ 2) + ((71 / 500000 : ℝ) * (((((5 * (w 0) + ((-4) * (w 1) + w 2)) + ((-4) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + ((-5) * (w 7) + (-3) * (w 8))) + ((6 * (w 9) + 2 * (w 10)) + ((-5) * (w 11) + 5 * (w 12)))))) ^ 2) + (1217 / 40000 : ℝ) * ((((w 3 + ((-(w 6)) + (-(w 7)))) + (((-(w 8)) + (-(w 9))) + ((-(w 10)) + 2 * (w 12))))) ^ 2)))) + (((1481 / 8000000 : ℝ) * (w 0 * w 0) + ((361 / 1000000 : ℝ) * (w 0 * w 1) + (3069 / 8000000 : ℝ) * (w 0 * w 2))) + ((2939 / 8000000 : ℝ) * (w 0 * w 3) + ((29 / 80000 : ℝ) * (w 0 * w 4) + (583 / 1600000 : ℝ) * (w 0 * w 5)))))))) + (((((((3117 / 8000000 : ℝ) * (w 0 * w 6) + (737 / 2000000 : ℝ) * (w 0 * w 7)) + ((91 / 250000 : ℝ) * (w 0 * w 8) + ((2983 / 8000000 : ℝ) * (w 0 * w 9) + (1497 / 4000000 : ℝ) * (w 0 * w 10)))) + (((3033 / 8000000 : ℝ) * (w 0 * w 11) + (3019 / 8000000 : ℝ) * (w 0 * w 12)) + ((1591 / 8000000 : ℝ) * (w 1 * w 1) + ((23 / 64000 : ℝ) * (w 1 * w 2) + (621 / 1600000 : ℝ) * (w 1 * w 3))))) + ((((1513 / 4000000 : ℝ) * (w 1 * w 4) + (3113 / 8000000 : ℝ) * (w 1 * w 5)) + ((2723 / 8000000 : ℝ) * (w 1 * w 6) + ((293 / 800000 : ℝ) * (w 1 * w 7) + (287 / 800000 : ℝ) * (w 1 * w 8)))) + (((2877 / 8000000 : ℝ) * (w 1 * w 9) + ((177 / 500000 : ℝ) * (w 1 * w 10) + (603 / 1600000 : ℝ) * (w 1 * w 11))) + ((621 / 1600000 : ℝ) * (w 1 * w 12) + ((387 / 2000000 : ℝ) * (w 2 * w 2) + (279 / 800000 : ℝ) * (w 2 * w 3)))))) + (((((2879 / 8000000 : ℝ) * (w 2 * w 4) + (1443 / 4000000 : ℝ) * (w 2 * w 5)) + ((761 / 100000 : ℝ) * (w 2 * w 6) + ((3191 / 8000000 : ℝ) * (w 2 * w 7) + (3147 / 8000000 : ℝ) * (w 2 * w 8)))) + (((1513 / 4000000 : ℝ) * (w 2 * w 9) + (3109 / 8000000 : ℝ) * (w 2 * w 10)) + ((149 / 400000 : ℝ) * (w 2 * w 11) + ((271 / 800000 : ℝ) * (w 2 * w 12) + (157 / 800000 : ℝ) * (w 3 * w 3))))) + ((((3149 / 8000000 : ℝ) * (w 3 * w 4) + (763 / 2000000 : ℝ) * (w 3 * w 5)) + ((1351 / 4000000 : ℝ) * (w 3 * w 6) + ((2797 / 8000000 : ℝ) * (w 3 * w 7) + (2937 / 8000000 : ℝ) * (w 3 * w 8)))) + (((377 / 1000000 : ℝ) * (w 3 * w 9) + ((583 / 1600000 : ℝ) * (w 3 * w 10) + (293 / 800000 : ℝ) * (w 3 * w 11))) + ((787 / 2000000 : ℝ) * (w 3 * w 12) + ((1507 / 8000000 : ℝ) * (w 4 * w 4) + (2981 / 8000000 : ℝ) * (w 4 * w 5))))))) + ((((((2807 / 8000000 : ℝ) * (w 4 * w 6) + (1407 / 4000000 : ℝ) * (w 4 * w 7)) + ((297 / 800000 : ℝ) * (w 4 * w 8) + ((2969 / 8000000 : ℝ) * (w 4 * w 9) + (29 / 80000 : ℝ) * (w 4 * w 10)))) + (((599 / 1600000 : ℝ) * (w 4 * w 11) + (3117 / 8000000 : ℝ) * (w 4 * w 12)) + ((153 / 800000 : ℝ) * (w 5 * w 5) + ((1407 / 4000000 : ℝ) * (w 5 * w 6) + (3013 / 8000000 : ℝ) * (w 5 * w 7))))) + ((((3041 / 8000000 : ℝ) * (w 5 * w 8) + (363 / 1000000 : ℝ) * (w 5 * w 9)) + ((2907 / 8000000 : ℝ) * (w 5 * w 10) + ((1501 / 4000000 : ℝ) * (w 5 * w 11) + (731 / 2000000 : ℝ) * (w 5 * w 12)))) + (((427 / 2000000 : ℝ) * (w 6 * w 6) + ((3159 / 8000000 : ℝ) * (w 6 * w 7) + (123 / 320000 : ℝ) * (w 6 * w 8))) + ((1509 / 4000000 : ℝ) * (w 6 * w 9) + ((3141 / 8000000 : ℝ) * (w 6 * w 10) + (741 / 2000000 : ℝ) * (w 6 * w 11)))))) + (((((1383 / 4000000 : ℝ) * (w 6 * w 12) + (1603 / 8000000 : ℝ) * (w 7 * w 7)) + ((1429 / 4000000 : ℝ) * (w 7 * w 8) + ((2849 / 8000000 : ℝ) * (w 7 * w 9) + (743 / 2000000 : ℝ) * (w 7 * w 10)))) + (((3059 / 8000000 : ℝ) * (w 7 * w 11) + ((2869 / 8000000 : ℝ) * (w 7 * w 12) + (1247 / 8000000 : ℝ) * (w 8 * w 8))) + ((2869 / 8000000 : ℝ) * (w 8 * w 9) + ((181 / 500000 : ℝ) * (w 8 * w 10) + (3007 / 8000000 : ℝ) * (w 8 * w 11))))) + ((((669 / 1600000 : ℝ) * (w 8 * w 12) + (151 / 800000 : ℝ) * (w 9 * w 9)) + ((2967 / 8000000 : ℝ) * (w 9 * w 10) + ((1479 / 4000000 : ℝ) * (w 9 * w 11) + (393 / 1000000 : ℝ) * (w 9 * w 12)))) + (((1497 / 8000000 : ℝ) * (w 10 * w 10) + ((2977 / 8000000 : ℝ) * (w 10 * w 11) + (607 / 1600000 : ℝ) * (w 10 * w 12))) + ((183 / 1000000 : ℝ) * (w 11 * w 11) + ((293 / 800000 : ℝ) * (w 11 * w 12) + (701 / 4000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h1 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h36)) (mul_nonneg (by norm_num) (mul_nonneg h1 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (mul_nonneg (by norm_num) (mul_nonneg h2 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (mul_nonneg (by norm_num) (mul_nonneg h4 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h17)) (mul_nonneg (by norm_num) (mul_nonneg h10 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h36)) (mul_nonneg (by norm_num) (mul_nonneg h28 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h44))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38))) (add_nonneg square0 (add_nonneg square1 square2)))) (add_nonneg (add_nonneg (add_nonneg square3 square4) (add_nonneg square5 (add_nonneg square6 square7))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58, take053_0, take053_1, take053_2, take053_3, take053_4, take053_5, take053_6, take053_7, take053_8, take053_9, take053_10, take053_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take053_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take053_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take053_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take053_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take053_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take053_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take053_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take053_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take053_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take053_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take053_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take053_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell053
end E128Session82f0.QFull
