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

def take054_0 (w : W) : W := fun i => match i.val with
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

def take054_1 (w : W) : W := fun i => match i.val with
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

def take054_2 (w : W) : W := fun i => match i.val with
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

def take054_3 (w : W) : W := fun i => match i.val with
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

def take054_4 (w : W) : W := fun i => match i.val with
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

def take054_5 (w : W) : W := fun i => match i.val with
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

def take054_6 (w : W) : W := fun i => match i.val with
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

def take054_7 (w : W) : W := fun i => match i.val with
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

def take054_8 (w : W) : W := fun i => match i.val with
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

def take054_9 (w : W) : W := fun i => match i.val with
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

def take054_10 (w : W) : W := fun i => match i.val with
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

def take054_11 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take054_12 (w : W) : W := fun i => match i.val with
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

theorem cell054 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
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
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ (-(cut51 w)))
    (h42 : 0 ≤ (-(cut56 w)))
    (h43 : 0 ≤ cut57 w)
    (h44 : 0 ≤ (-(cut58 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut56 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi0 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap0 : ∀ i, 0 ≤ take054_0 w i ∧ take054_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take054_0 w) = mass w / 2 := by
    norm_num [mass, take054_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (2 * (f10 w) + (cut46 w + (-(cut58 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap1 : ∀ i, 0 ≤ take054_1 w i ∧ take054_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take054_1 w) = mass w / 2 := by
    norm_num [mass, take054_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap2 : ∀ i, 0 ≤ take054_2 w i ∧ take054_2 w i ≤ w i := by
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
  have mass2 : mass (take054_2 w) = mass w / 2 := by
    norm_num [mass, take054_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap3 : ∀ i, 0 ≤ take054_3 w i ∧ take054_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take054_3 w) = mass w / 2 := by
    norm_num [mass, take054_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut48 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap4 : ∀ i, 0 ≤ take054_4 w i ∧ take054_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take054_4 w) = mass w / 2 := by
    norm_num [mass, take054_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap5 : ∀ i, 0 ≤ take054_5 w i ∧ take054_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take054_5 w) = mass w / 2 := by
    norm_num [mass, take054_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f10 w)) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f15 w))) + (((1 / 2 : ℝ) * (cut45 w) + (1 / 2 : ℝ) * (cut46 w)) + ((1 / 2 : ℝ) * ((-(cut58 w))) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap6 : ∀ i, 0 ≤ take054_6 w i ∧ take054_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take054_6 w) = mass w / 2 := by
    norm_num [mass, take054_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut51 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f4 w)) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f17 w))) + (((1 / 2 : ℝ) * ((-(cut0 w))) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * (cut46 w) + (1 / 2 : ℝ) * (w 4)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap7 : ∀ i, 0 ≤ take054_7 w i ∧ take054_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take054_7 w) = mass w / 2 := by
    norm_num [mass, take054_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap8 : ∀ i, 0 ≤ take054_8 w i ∧ take054_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take054_8 w) = mass w / 2 := by
    norm_num [mass, take054_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut58 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap9 : ∀ i, 0 ≤ take054_9 w i ∧ take054_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take054_9 w) = mass w / 2 := by
    norm_num [mass, take054_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi10 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (2 * (f10 w) + (cut46 w + (-(cut58 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap10 : ∀ i, 0 ≤ take054_10 w i ∧ take054_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take054_10 w) = mass w / 2 := by
    norm_num [mass, take054_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut56 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap11 : ∀ i, 0 ≤ take054_11 w i ∧ take054_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take054_11 w) = mass w / 2 := by
    norm_num [mass, take054_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut57 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have hi12 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f6 w)) + (f10 w + (cut46 w + (-(cut58 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58] ; ring
  have cap12 : ∀ i, 0 ≤ take054_12 w i ∧ take054_12 w i ≤ w i := by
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
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take054_12 w) = mass w / 2 := by
    norm_num [mass, take054_12] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((79 / 5000 : ℝ) * (energy (take054_0 w)) + ((453 / 2000 : ℝ) * (energy (take054_1 w)) + (263 / 10000 : ℝ) * (energy (take054_2 w)))) + ((757 / 5000 : ℝ) * (energy (take054_3 w)) + ((93 / 2000 : ℝ) * (energy (take054_4 w)) + (57 / 1000 : ℝ) * (energy (take054_5 w))))) + (((427 / 10000 : ℝ) * (energy (take054_6 w)) + ((19 / 200 : ℝ) * (energy (take054_7 w)) + (1143 / 5000 : ℝ) * (energy (take054_8 w)))) + (((121 / 2000 : ℝ) * (energy (take054_9 w)) + (87 / 10000 : ℝ) * (energy (take054_10 w))) + ((313 / 10000 : ℝ) * (energy (take054_11 w)) + (97 / 10000 : ℝ) * (energy (take054_12 w)))))) := by
    calc
      0 ≤ ((((((((937 / 10000 : ℝ) * ((w 0) * (f2 w)) + (177 / 1000 : ℝ) * ((w 0) * (f10 w))) + ((3279 / 10000 : ℝ) * ((w 0) * ((-(cut58 w)))) + ((39 / 400 : ℝ) * ((w 1) * (f10 w)) + (159 / 2000 : ℝ) * ((w 1) * (cut45 w))))) + (((493 / 10000 : ℝ) * ((w 1) * ((-(cut51 w)))) + (3033 / 10000 : ℝ) * ((w 3) * (f2 w))) + ((1527 / 10000 : ℝ) * ((w 6) * (f6 w)) + ((1343 / 5000 : ℝ) * ((w 6) * (f10 w)) + (667 / 5000 : ℝ) * ((w 6) * ((-(cut58 w)))))))) + ((((503 / 1250 : ℝ) * ((w 10) * (f2 w)) + (159 / 2000 : ℝ) * ((w 10) * (f13 w))) + ((5611 / 10000 : ℝ) * ((w 10) * (f17 w)) + ((159 / 400 : ℝ) * ((w 10) * (cut45 w)) + (89 / 10000 : ℝ) * ((w 10) * ((-(cut48 w))))))) + (((37 / 200 : ℝ) * ((f0 w) * (f2 w)) + (823 / 10000 : ℝ) * ((f2 w) * (f6 w))) + ((29 / 2000 : ℝ) * ((f2 w) * (f8 w)) + ((661 / 10000 : ℝ) * ((f2 w) * (f9 w)) + (261 / 5000 : ℝ) * ((f2 w) * (f11 w))))))) + (((((99 / 1250 : ℝ) * ((f2 w) * (f15 w)) + (577 / 2000 : ℝ) * ((f2 w) * (f16 w))) + ((6989 / 10000 : ℝ) * ((f2 w) * (cut49 w)) + ((1441 / 10000 : ℝ) * ((f2 w) * ((-(cut58 w)))) + (16 / 625 : ℝ) * ((f4 w) * (f20 w))))) + (((359 / 5000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (333 / 10000 : ℝ) * ((f5 w) * ((-(cut0 w))))) + ((6423 / 10000 : ℝ) * ((f6 w) * (f9 w)) + ((3 / 200 : ℝ) * ((f6 w) * (f12 w)) + (167 / 2000 : ℝ) * ((f6 w) * (f16 w)))))) + ((((261 / 1250 : ℝ) * ((f6 w) * (f20 w)) + (1687 / 5000 : ℝ) * ((f6 w) * (cut50 w))) + ((67 / 1000 : ℝ) * ((f6 w) * ((-(cut56 w)))) + ((967 / 10000 : ℝ) * ((f8 w) * ((-(cut51 w)))) + (1403 / 5000 : ℝ) * ((f9 w) * (f10 w))))) + (((2953 / 10000 : ℝ) * ((f9 w) * (cut45 w)) + (393 / 625 : ℝ) * ((f9 w) * (cut46 w))) + ((1 / 2 : ℝ) * ((f9 w) * ((-(cut58 w)))) + ((847 / 10000 : ℝ) * ((f10 w) * (f10 w)) + (657 / 2500 : ℝ) * ((f10 w) * (f19 w)))))))) + ((((((9 / 1250 : ℝ) * ((f10 w) * (f20 w)) + (679 / 5000 : ℝ) * ((f10 w) * ((-(cut0 w))))) + ((154 / 625 : ℝ) * ((f10 w) * (cut45 w)) + ((431 / 5000 : ℝ) * ((f10 w) * (cut49 w)) + (689 / 2500 : ℝ) * ((f10 w) * (cut50 w))))) + (((253 / 2500 : ℝ) * ((f10 w) * ((-(cut51 w)))) + (747 / 2500 : ℝ) * ((f10 w) * ((-(cut58 w))))) + ((1047 / 5000 : ℝ) * ((f12 w) * (f12 w)) + ((159 / 2000 : ℝ) * ((f12 w) * (f15 w)) + (64 / 625 : ℝ) * ((f15 w) * ((-(cut51 w)))))))) + ((((3213 / 10000 : ℝ) * ((f16 w) * (cut46 w)) + (489 / 10000 : ℝ) * ((f17 w) * (f19 w))) + ((11 / 625 : ℝ) * ((f17 w) * (f20 w)) + ((33 / 5000 : ℝ) * ((f18 w) * (cut46 w)) + (769 / 2000 : ℝ) * ((f19 w) * (cut46 w))))) + (((3703 / 10000 : ℝ) * ((f19 w) * ((-(cut58 w)))) + (269 / 10000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((221 / 2500 : ℝ) * ((f20 w) * ((-(cut48 w)))) + ((19 / 2000 : ℝ) * ((f20 w) * ((-(cut58 w)))) + (2543 / 10000 : ℝ) * (((-(cut0 w))) * (cut45 w))))))) + (((((1271 / 10000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (83 / 5000 : ℝ) * (((-(cut0 w))) * ((-(cut51 w))))) + ((557 / 2500 : ℝ) * (((-(cut0 w))) * (cut57 w)) + ((203 / 10000 : ℝ) * ((cut45 w) * (cut46 w)) + (4089 / 10000 : ℝ) * ((cut45 w) * (cut50 w))))) + (((261 / 1250 : ℝ) * ((cut46 w) * (cut50 w)) + (193 / 10000 : ℝ) * ((cut46 w) * ((-(cut56 w))))) + ((3557 / 10000 : ℝ) * ((cut50 w) * ((-(cut58 w)))) + ((193 / 10000 : ℝ) * (((-(cut56 w))) * ((-(cut58 w)))) + (1403 / 10000 : ℝ) * (((-(cut58 w))) * ((-(cut58 w)))))))) + ((((287 / 640000 : ℝ) * (w 0 * w 0) + (287 / 320000 : ℝ) * (w 0 * w 1)) + ((47 / 64000 : ℝ) * (w 0 * w 2) + ((203 / 320000 : ℝ) * (w 0 * w 3) + (191 / 320000 : ℝ) * (w 0 * w 4)))) + (((39 / 64000 : ℝ) * (w 0 * w 5) + (51 / 64000 : ℝ) * (w 0 * w 6)) + ((211 / 320000 : ℝ) * (w 0 * w 7) + ((311 / 320000 : ℝ) * (w 0 * w 8) + (207 / 320000 : ℝ) * (w 0 * w 9)))))))) + (((((((11 / 12800 : ℝ) * (w 0 * w 10) + (167 / 320000 : ℝ) * (w 0 * w 11)) + ((11 / 12800 : ℝ) * (w 0 * w 12) + ((287 / 640000 : ℝ) * (w 1 * w 1) + (47 / 64000 : ℝ) * (w 1 * w 2)))) + (((47 / 64000 : ℝ) * (w 1 * w 3) + (191 / 320000 : ℝ) * (w 1 * w 4)) + ((39 / 64000 : ℝ) * (w 1 * w 5) + ((223 / 320000 : ℝ) * (w 1 * w 6) + (211 / 320000 : ℝ) * (w 1 * w 7))))) + ((((311 / 320000 : ℝ) * (w 1 * w 8) + (207 / 320000 : ℝ) * (w 1 * w 9)) + ((11 / 12800 : ℝ) * (w 1 * w 10) + ((167 / 320000 : ℝ) * (w 1 * w 11) + (11 / 12800 : ℝ) * (w 1 * w 12)))) + (((247 / 640000 : ℝ) * (w 2 * w 2) + (247 / 320000 : ℝ) * (w 2 * w 3)) + ((47 / 64000 : ℝ) * (w 2 * w 4) + ((207 / 320000 : ℝ) * (w 2 * w 5) + (203 / 320000 : ℝ) * (w 2 * w 6)))))) + (((((223 / 320000 : ℝ) * (w 2 * w 7) + (227 / 320000 : ℝ) * (w 2 * w 8)) + ((251 / 320000 : ℝ) * (w 2 * w 9) + ((51 / 64000 : ℝ) * (w 2 * w 10) + (243 / 320000 : ℝ) * (w 2 * w 11)))) + (((223 / 320000 : ℝ) * (w 2 * w 12) + (247 / 640000 : ℝ) * (w 3 * w 3)) + ((47 / 64000 : ℝ) * (w 3 * w 4) + ((207 / 320000 : ℝ) * (w 3 * w 5) + (203 / 320000 : ℝ) * (w 3 * w 6))))) + ((((223 / 320000 : ℝ) * (w 3 * w 7) + (39 / 64000 : ℝ) * (w 3 * w 8)) + ((219 / 320000 : ℝ) * (w 3 * w 9) + ((51 / 64000 : ℝ) * (w 3 * w 10) + (211 / 320000 : ℝ) * (w 3 * w 11)))) + (((287 / 320000 : ℝ) * (w 3 * w 12) + (223 / 640000 : ℝ) * (w 4 * w 4)) + ((227 / 320000 : ℝ) * (w 4 * w 5) + ((223 / 320000 : ℝ) * (w 4 * w 6) + (211 / 320000 : ℝ) * (w 4 * w 7))))))) + ((((((247 / 320000 : ℝ) * (w 4 * w 8) + (7 / 12800 : ℝ) * (w 4 * w 9)) + ((211 / 320000 : ℝ) * (w 4 * w 10) + ((263 / 320000 : ℝ) * (w 4 * w 11) + (243 / 320000 : ℝ) * (w 4 * w 12)))) + (((231 / 640000 : ℝ) * (w 5 * w 5) + (227 / 320000 : ℝ) * (w 5 * w 6)) + ((247 / 320000 : ℝ) * (w 5 * w 7) + ((187 / 320000 : ℝ) * (w 5 * w 8) + (243 / 320000 : ℝ) * (w 5 * w 9))))) + ((((151 / 320000 : ℝ) * (w 5 * w 10) + (299 / 320000 : ℝ) * (w 5 * w 11)) + ((183 / 320000 : ℝ) * (w 5 * w 12) + ((223 / 640000 : ℝ) * (w 6 * w 6) + (243 / 320000 : ℝ) * (w 6 * w 7)))) + (((183 / 320000 : ℝ) * (w 6 * w 8) + (239 / 320000 : ℝ) * (w 6 * w 9)) + ((147 / 320000 : ℝ) * (w 6 * w 10) + ((59 / 64000 : ℝ) * (w 6 * w 11) + (179 / 320000 : ℝ) * (w 6 * w 12)))))) + (((((263 / 640000 : ℝ) * (w 7 * w 7) + (47 / 64000 : ℝ) * (w 7 * w 8)) + ((227 / 320000 : ℝ) * (w 7 * w 9) + ((167 / 320000 : ℝ) * (w 7 * w 10) + (251 / 320000 : ℝ) * (w 7 * w 11)))) + (((167 / 320000 : ℝ) * (w 7 * w 12) + (143 / 640000 : ℝ) * (w 8 * w 8)) + ((263 / 320000 : ℝ) * (w 8 * w 9) + ((171 / 320000 : ℝ) * (w 8 * w 10) + (51 / 64000 : ℝ) * (w 8 * w 11))))) + ((((203 / 320000 : ℝ) * (w 8 * w 12) + (191 / 640000 : ℝ) * (w 9 * w 9)) + ((259 / 320000 : ℝ) * (w 9 * w 10) + ((43 / 64000 : ℝ) * (w 9 * w 11) + (227 / 320000 : ℝ) * (w 9 * w 12)))) + (((199 / 640000 : ℝ) * (w 10 * w 10) + ((251 / 320000 : ℝ) * (w 10 * w 11) + (231 / 320000 : ℝ) * (w 10 * w 12))) + ((7 / 25600 : ℝ) * (w 11 * w 11) + ((219 / 320000 : ℝ) * (w 11 * w 12) + (263 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h23)) (mul_nonneg (by norm_num) (mul_nonneg h1 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h41)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h10 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h24))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h18 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h25)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h41)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h28 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h44)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h36 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h44)) (mul_nonneg (by norm_num) (mul_nonneg h44 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut56, cut57, cut58, take054_0, take054_1, take054_2, take054_3, take054_4, take054_5, take054_6, take054_7, take054_8, take054_9, take054_10, take054_11, take054_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take054_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take054_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take054_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take054_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take054_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take054_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take054_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take054_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take054_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take054_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take054_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take054_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take054_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell054
end E128Session82f0.QFull
