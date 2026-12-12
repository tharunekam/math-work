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

def take064_0 (w : W) : W := fun i => match i.val with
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

def take064_1 (w : W) : W := fun i => match i.val with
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

def take064_2 (w : W) : W := fun i => match i.val with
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

def take064_3 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take064_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take064_5 (w : W) : W := fun i => match i.val with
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

def take064_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take064_7 (w : W) : W := fun i => match i.val with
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

def take064_8 (w : W) : W := fun i => match i.val with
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

theorem cell064 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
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
    (h36 : 0 ≤ (-(cut46 w)))
    (h37 : 0 ≤ (-(cut63 w)))
    (h38 : 0 ≤ cut65 w)
    (_h39 : 0 ≤ cut66 w)
    (h40 : 0 ≤ cut67 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi0 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap0 : ∀ i, 0 ≤ take064_0 w i ∧ take064_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take064_0 w) = mass w / 2 := by
    norm_num [mass, take064_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap1 : ∀ i, 0 ≤ take064_1 w i ∧ take064_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take064_1 w) = mass w / 2 := by
    norm_num [mass, take064_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap2 : ∀ i, 0 ≤ take064_2 w i ∧ take064_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take064_2 w) = mass w / 2 := by
    norm_num [mass, take064_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut67 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap3 : ∀ i, 0 ≤ take064_3 w i ∧ take064_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take064_3 w) = mass w / 2 := by
    norm_num [mass, take064_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut67 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap4 : ∀ i, 0 ≤ take064_4 w i ∧ take064_4 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take064_4 w) = mass w / 2 := by
    norm_num [mass, take064_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap5 : ∀ i, 0 ≤ take064_5 w i ∧ take064_5 w i ≤ w i := by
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
  have mass5 : mass (take064_5 w) = mass w / 2 := by
    norm_num [mass, take064_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut67 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap6 : ∀ i, 0 ≤ take064_6 w i ∧ take064_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take064_6 w) = mass w / 2 := by
    norm_num [mass, take064_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap7 : ∀ i, 0 ≤ take064_7 w i ∧ take064_7 w i ≤ w i := by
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
  have mass7 : mass (take064_7 w) = mass w / 2 := by
    norm_num [mass, take064_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67] ; ring
  have cap8 : ∀ i, 0 ≤ take064_8 w i ∧ take064_8 w i ≤ w i := by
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
  have mass8 : mass (take064_8 w) = mass w / 2 := by
    norm_num [mass, take064_8] ; ring
  have square0 : 0 ≤ (273 / 500000 : ℝ) * (((((6 * (w 0) + 7 * (w 2)) + ((-5) * (w 3) + ((-7) * (w 4) + (-(w 5))))) + ((8 * (w 7) + (2 * (w 8) + (-(w 9)))) + (8 * (w 10) + ((-4) * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1003 / 1000000 : ℝ) * (((((2 * (w 0) + 2 * (w 2)) + ((-2) * (w 3) + (-3) * (w 4))) + ((3 * (w 7) + w 8) + (3 * (w 10) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (517 / 500000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 5 * (w 2))) + ((-(w 3)) + (w 4 + (-3) * (w 5)))) + ((6 * (w 6) + ((-(w 7)) + (-3) * (w 8))) + (((-4) * (w 9) + (-(w 10))) + (2 * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1879 / 500000 : ℝ) * (((((2 * (w 0) + (-2) * (w 3)) + (2 * (w 4) + (-(w 5)))) + (((-(w 7)) + w 9) + (w 10 + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (539 / 500000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + ((-(w 3)) + (5 * (w 4) + 3 * (w 5)))) + (((-2) * (w 6) + ((-4) * (w 7) + (-8) * (w 8))) + ((w 9 + (-2) * (w 10)) + ((-2) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (1527 / 1000000 : ℝ) * (((((4 * (w 0) + w 2) + ((-8) * (w 3) + (2 * (w 4) + (-5) * (w 5)))) + ((3 * (w 6) + 2 * (w 8)) + (4 * (w 9) + ((-3) * (w 10) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((9057 / 250000 : ℝ) * (energy (take064_0 w)) + (12429 / 500000 : ℝ) * (energy (take064_1 w))) + ((13457 / 200000 : ℝ) * (energy (take064_2 w)) + (291 / 12500 : ℝ) * (energy (take064_3 w)))) + (((25273 / 250000 : ℝ) * (energy (take064_4 w)) + (165763 / 1000000 : ℝ) * (energy (take064_5 w))) + ((60227 / 1000000 : ℝ) * (energy (take064_6 w)) + ((146337 / 500000 : ℝ) * (energy (take064_7 w)) + (228593 / 1000000 : ℝ) * (energy (take064_8 w)))))) := by
    calc
      0 ≤ ((((((((32599 / 250000 : ℝ) * ((w 1) * (f13 w)) + (127091 / 1000000 : ℝ) * ((w 1) * (cut45 w))) + ((106019 / 500000 : ℝ) * ((w 2) * (f2 w)) + ((43977 / 500000 : ℝ) * ((w 2) * (f19 w)) + (7359 / 1000000 : ℝ) * ((w 3) * (f10 w))))) + (((753 / 200000 : ℝ) * ((w 3) * (cut45 w)) + (191 / 31250 : ℝ) * ((w 3) * ((-(cut46 w))))) + ((97063 / 1000000 : ℝ) * ((w 4) * (cut67 w)) + ((57187 / 1000000 : ℝ) * ((w 5) * (f2 w)) + (1323 / 200000 : ℝ) * ((w 6) * (f3 w)))))) + ((((227397 / 1000000 : ℝ) * ((w 6) * (f4 w)) + (102117 / 500000 : ℝ) * ((w 6) * (f13 w))) + ((51553 / 500000 : ℝ) * ((w 6) * (f14 w)) + ((23909 / 50000 : ℝ) * ((w 6) * (cut45 w)) + (46303 / 1000000 : ℝ) * ((w 10) * (f3 w))))) + (((108119 / 1000000 : ℝ) * ((w 10) * (f8 w)) + ((91603 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + (14003 / 500000 : ℝ) * ((f2 w) * (f2 w)))) + ((6033 / 125000 : ℝ) * ((f2 w) * (f8 w)) + ((29 / 250 : ℝ) * ((f2 w) * (f9 w)) + (22149 / 250000 : ℝ) * ((f2 w) * (f10 w))))))) + (((((28463 / 100000 : ℝ) * ((f2 w) * (f16 w)) + (99253 / 500000 : ℝ) * ((f2 w) * (f18 w))) + ((295349 / 1000000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((32061 / 1000000 : ℝ) * ((f2 w) * (cut45 w)) + (13431 / 125000 : ℝ) * ((f2 w) * ((-(cut46 w))))))) + (((451 / 40000 : ℝ) * ((f2 w) * ((-(cut63 w)))) + ((105349 / 1000000 : ℝ) * ((f2 w) * (cut67 w)) + (10331 / 500000 : ℝ) * ((f3 w) * ((-(cut0 w)))))) + ((2081 / 50000 : ℝ) * ((f3 w) * ((-(cut46 w)))) + ((62117 / 1000000 : ℝ) * ((f4 w) * (f9 w)) + (99513 / 500000 : ℝ) * ((f4 w) * (f19 w)))))) + ((((5749 / 500000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (216031 / 1000000 : ℝ) * ((f4 w) * (cut67 w))) + ((2341 / 40000 : ℝ) * ((f5 w) * (f20 w)) + ((148321 / 1000000 : ℝ) * ((f5 w) * ((-(cut46 w)))) + (1457 / 500000 : ℝ) * ((f7 w) * (f9 w))))) + (((3183 / 500000 : ℝ) * ((f7 w) * (f14 w)) + ((6733 / 1000000 : ℝ) * ((f7 w) * (f20 w)) + (176849 / 1000000 : ℝ) * ((f7 w) * ((-(cut0 w)))))) + ((2879 / 125000 : ℝ) * ((f7 w) * (cut45 w)) + ((87679 / 1000000 : ℝ) * ((f7 w) * ((-(cut46 w)))) + (123053 / 1000000 : ℝ) * ((f8 w) * (f19 w)))))))) + ((((((202081 / 1000000 : ℝ) * ((f8 w) * (cut67 w)) + (15723 / 1000000 : ℝ) * ((f9 w) * (f14 w))) + ((22063 / 1000000 : ℝ) * ((f9 w) * (f15 w)) + ((59213 / 1000000 : ℝ) * ((f9 w) * (f20 w)) + (64723 / 1000000 : ℝ) * ((f9 w) * (cut45 w))))) + (((839 / 50000 : ℝ) * ((f9 w) * (cut67 w)) + (84711 / 1000000 : ℝ) * ((f10 w) * ((-(cut0 w))))) + ((5723 / 125000 : ℝ) * ((f12 w) * (f14 w)) + ((115829 / 1000000 : ℝ) * ((f12 w) * (f15 w)) + (135873 / 500000 : ℝ) * ((f12 w) * (f17 w)))))) + ((((10181 / 250000 : ℝ) * ((f12 w) * (f20 w)) + (8223 / 250000 : ℝ) * ((f12 w) * ((-(cut46 w))))) + ((7847 / 200000 : ℝ) * ((f13 w) * (f20 w)) + ((23757 / 500000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (37273 / 500000 : ℝ) * ((f13 w) * ((-(cut46 w))))))) + (((6197 / 62500 : ℝ) * ((f14 w) * (f19 w)) + ((16371 / 250000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (44217 / 1000000 : ℝ) * ((f15 w) * (f19 w)))) + ((70483 / 250000 : ℝ) * ((f16 w) * (f19 w)) + ((140113 / 1000000 : ℝ) * ((f17 w) * (f19 w)) + (11507 / 200000 : ℝ) * ((f17 w) * (cut67 w))))))) + (((((201959 / 1000000 : ℝ) * ((f19 w) * (cut45 w)) + (91641 / 1000000 : ℝ) * ((f19 w) * ((-(cut63 w))))) + ((72239 / 500000 : ℝ) * ((f19 w) * (cut67 w)) + ((4773 / 1000000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (38969 / 250000 : ℝ) * ((f20 w) * ((-(cut63 w))))))) + (((1661 / 62500 : ℝ) * (((-(cut0 w))) * ((-(cut0 w)))) + ((21019 / 500000 : ℝ) * (((-(cut0 w))) * (cut67 w)) + (115539 / 500000 : ℝ) * ((cut45 w) * ((-(cut46 w)))))) + ((35573 / 1000000 : ℝ) * (((-(cut46 w))) * (cut65 w)) + ((30331 / 250000 : ℝ) * (((-(cut46 w))) * (cut67 w)) + (297527 / 1000000 : ℝ) * ((cut65 w) * (cut67 w)))))) + ((((85901 / 1000000 : ℝ) * ((cut67 w) * (cut67 w)) + (273 / 500000 : ℝ) * (((((6 * (w 0) + 7 * (w 2)) + ((-5) * (w 3) + ((-7) * (w 4) + (-(w 5))))) + ((8 * (w 7) + (2 * (w 8) + (-(w 9)))) + (8 * (w 10) + ((-4) * (w 11) + (-8) * (w 12)))))) ^ 2)) + ((1003 / 1000000 : ℝ) * (((((2 * (w 0) + 2 * (w 2)) + ((-2) * (w 3) + (-3) * (w 4))) + ((3 * (w 7) + w 8) + (3 * (w 10) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) + ((517 / 500000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 5 * (w 2))) + ((-(w 3)) + (w 4 + (-3) * (w 5)))) + ((6 * (w 6) + ((-(w 7)) + (-3) * (w 8))) + (((-4) * (w 9) + (-(w 10))) + (2 * (w 11) + 2 * (w 12)))))) ^ 2) + (1879 / 500000 : ℝ) * (((((2 * (w 0) + (-2) * (w 3)) + (2 * (w 4) + (-(w 5)))) + (((-(w 7)) + w 9) + (w 10 + (-(w 11)))))) ^ 2)))) + (((539 / 500000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + ((-(w 3)) + (5 * (w 4) + 3 * (w 5)))) + (((-2) * (w 6) + ((-4) * (w 7) + (-8) * (w 8))) + ((w 9 + (-2) * (w 10)) + ((-2) * (w 11) + 8 * (w 12)))))) ^ 2) + ((1527 / 1000000 : ℝ) * (((((4 * (w 0) + w 2) + ((-8) * (w 3) + (2 * (w 4) + (-5) * (w 5)))) + ((3 * (w 6) + 2 * (w 8)) + (4 * (w 9) + ((-3) * (w 10) + (-2) * (w 11)))))) ^ 2) + (9271 / 64000000 : ℝ) * (w 0 * w 0))) + ((8351 / 32000000 : ℝ) * (w 0 * w 1) + ((9659 / 32000000 : ℝ) * (w 0 * w 2) + (7819 / 32000000 : ℝ) * (w 0 * w 3)))))))) + (((((((6807 / 32000000 : ℝ) * (w 0 * w 4) + (8483 / 32000000 : ℝ) * (w 0 * w 5)) + ((8119 / 32000000 : ℝ) * (w 0 * w 6) + ((10063 / 32000000 : ℝ) * (w 0 * w 7) + (8771 / 32000000 : ℝ) * (w 0 * w 8)))) + (((7991 / 32000000 : ℝ) * (w 0 * w 9) + (10247 / 32000000 : ℝ) * (w 0 * w 10)) + ((7707 / 32000000 : ℝ) * (w 0 * w 11) + ((6651 / 32000000 : ℝ) * (w 0 * w 12) + (8071 / 64000000 : ℝ) * (w 1 * w 1))))) + ((((8579 / 32000000 : ℝ) * (w 1 * w 2) + (8371 / 32000000 : ℝ) * (w 1 * w 3)) + ((8287 / 32000000 : ℝ) * (w 1 * w 4) + ((8203 / 32000000 : ℝ) * (w 1 * w 5) + (343 / 1280000 : ℝ) * (w 1 * w 6)))) + (((8503 / 32000000 : ℝ) * (w 1 * w 7) + ((8427 / 32000000 : ℝ) * (w 1 * w 8) + (1651 / 6400000 : ℝ) * (w 1 * w 9))) + ((8399 / 32000000 : ℝ) * (w 1 * w 10) + ((1703 / 6400000 : ℝ) * (w 1 * w 11) + (8227 / 32000000 : ℝ) * (w 1 * w 12)))))) + (((((9727 / 64000000 : ℝ) * (w 2 * w 2) + (7279 / 32000000 : ℝ) * (w 2 * w 3)) + ((6747 / 32000000 : ℝ) * (w 2 * w 4) + ((8359 / 32000000 : ℝ) * (w 2 * w 5) + (8123 / 32000000 : ℝ) * (w 2 * w 6)))) + (((2039 / 6400000 : ℝ) * (w 2 * w 7) + ((8711 / 32000000 : ℝ) * (w 2 * w 8) + (8219 / 32000000 : ℝ) * (w 2 * w 9))) + ((10283 / 32000000 : ℝ) * (w 2 * w 10) + ((1491 / 6400000 : ℝ) * (w 2 * w 11) + (1331 / 6400000 : ℝ) * (w 2 * w 12))))) + ((((8223 / 64000000 : ℝ) * (w 3 * w 3) + (9803 / 32000000 : ℝ) * (w 3 * w 4)) + ((7959 / 32000000 : ℝ) * (w 3 * w 5) + ((8779 / 32000000 : ℝ) * (w 3 * w 6) + (7011 / 32000000 : ℝ) * (w 3 * w 7)))) + (((8183 / 32000000 : ℝ) * (w 3 * w 8) + ((9003 / 32000000 : ℝ) * (w 3 * w 9) + (6619 / 32000000 : ℝ) * (w 3 * w 10))) + ((8847 / 32000000 : ℝ) * (w 3 * w 11) + ((9807 / 32000000 : ℝ) * (w 3 * w 12) + (9719 / 64000000 : ℝ) * (w 4 * w 4))))))) + ((((((8579 / 32000000 : ℝ) * (w 4 * w 5) + (67 / 256000 : ℝ) * (w 4 * w 6)) + ((6671 / 32000000 : ℝ) * (w 4 * w 7) + ((8323 / 32000000 : ℝ) * (w 4 * w 8) + (8439 / 32000000 : ℝ) * (w 4 * w 9)))) + (((6727 / 32000000 : ℝ) * (w 4 * w 10) + ((9467 / 32000000 : ℝ) * (w 4 * w 11) + (9819 / 32000000 : ℝ) * (w 4 * w 12))) + ((7887 / 64000000 : ℝ) * (w 5 * w 5) + ((8803 / 32000000 : ℝ) * (w 5 * w 6) + (8219 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((8719 / 32000000 : ℝ) * (w 5 * w 8) + (8611 / 32000000 : ℝ) * (w 5 * w 9)) + ((7923 / 32000000 : ℝ) * (w 5 * w 10) + ((8423 / 32000000 : ℝ) * (w 5 * w 11) + (8359 / 32000000 : ℝ) * (w 5 * w 12)))) + (((7991 / 64000000 : ℝ) * (w 6 * w 6) + ((8303 / 32000000 : ℝ) * (w 6 * w 7) + (1639 / 6400000 : ℝ) * (w 6 * w 8))) + ((8343 / 32000000 : ℝ) * (w 6 * w 9) + ((8519 / 32000000 : ℝ) * (w 6 * w 10) + (1663 / 6400000 : ℝ) * (w 6 * w 11)))))) + (((((339 / 1280000 : ℝ) * (w 6 * w 12) + (10279 / 64000000 : ℝ) * (w 7 * w 7)) + ((8539 / 32000000 : ℝ) * (w 7 * w 8) + ((8111 / 32000000 : ℝ) * (w 7 * w 9) + (10367 / 32000000 : ℝ) * (w 7 * w 10)))) + (((7187 / 32000000 : ℝ) * (w 7 * w 11) + ((6611 / 32000000 : ℝ) * (w 7 * w 12) + (1539 / 12800000 : ℝ) * (w 8 * w 8))) + ((1639 / 6400000 : ℝ) * (w 8 * w 9) + ((8819 / 32000000 : ℝ) * (w 8 * w 10) + (8007 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((8551 / 32000000 : ℝ) * (w 8 * w 12) + (1611 / 12800000 : ℝ) * (w 9 * w 9)) + ((1659 / 6400000 : ℝ) * (w 9 * w 10) + ((8667 / 32000000 : ℝ) * (w 9 * w 11) + (8571 / 32000000 : ℝ) * (w 9 * w 12)))) + (((10327 / 64000000 : ℝ) * (w 10 * w 10) + ((7147 / 32000000 : ℝ) * (w 10 * w 11) + (6411 / 32000000 : ℝ) * (w 10 * w 12))) + ((8703 / 64000000 : ℝ) * (w 11 * w 11) + ((9599 / 32000000 : ℝ) * (w 11 * w 12) + (9791 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (mul_nonneg (by norm_num) (mul_nonneg h1 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (mul_nonneg (by norm_num) (mul_nonneg h3 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h16)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (mul_nonneg (by norm_num) (mul_nonneg h6 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h10 h16))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h16 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (mul_nonneg (by norm_num) (mul_nonneg h20 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h36)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (mul_nonneg (by norm_num) (mul_nonneg h35 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h38 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 (add_nonneg square5 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, take064_0, take064_1, take064_2, take064_3, take064_4, take064_5, take064_6, take064_7, take064_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take064_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take064_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take064_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take064_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take064_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take064_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take064_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take064_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take064_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell064
end E128Session82f0.QFull
