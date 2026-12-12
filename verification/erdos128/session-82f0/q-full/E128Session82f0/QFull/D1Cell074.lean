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

def take074_0 (w : W) : W := fun i => match i.val with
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

def take074_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take074_2 (w : W) : W := fun i => match i.val with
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

def take074_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take074_4 (w : W) : W := fun i => match i.val with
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

def take074_5 (w : W) : W := fun i => match i.val with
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

def take074_6 (w : W) : W := fun i => match i.val with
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

def take074_7 (w : W) : W := fun i => match i.val with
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

def take074_8 (w : W) : W := fun i => match i.val with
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

def take074_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take074_10 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => mass w / 2 - ((w 3 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell074 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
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
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ (-(cut71 w)))
    (h41 : 0 ≤ (-(cut75 w))) : Good w := by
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
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f6 w) + f7 w)) + (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * ((-(cut71 w))) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap0 : ∀ i, 0 ≤ take074_0 w i ∧ take074_0 w i ≤ w i := by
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
  have mass0 : mass (take074_0 w) = mass w / 2 := by
    norm_num [mass, take074_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f17 w)) + (f18 w + ((-(cut71 w)) + (-(cut75 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap1 : ∀ i, 0 ≤ take074_1 w i ∧ take074_1 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take074_1 w) = mass w / 2 := by
    norm_num [mass, take074_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut75 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap2 : ∀ i, 0 ≤ take074_2 w i ∧ take074_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take074_2 w) = mass w / 2 := by
    norm_num [mass, take074_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut75 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap3 : ∀ i, 0 ≤ take074_3 w i ∧ take074_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take074_3 w) = mass w / 2 := by
    norm_num [mass, take074_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f17 w)) + (f19 w + (cut45 w + (-(cut75 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut71 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap4 : ∀ i, 0 ≤ take074_4 w i ∧ take074_4 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take074_4 w) = mass w / 2 := by
    norm_num [mass, take074_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi5 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f10 w)) + ((f18 w + (-(cut0 w))) + ((-(cut71 w)) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap5 : ∀ i, 0 ≤ take074_5 w i ∧ take074_5 w i ≤ w i := by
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
  have mass5 : mass (take074_5 w) = mass w / 2 := by
    norm_num [mass, take074_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f6 w) + f14 w)) + (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * ((-(cut71 w))) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap6 : ∀ i, 0 ≤ take074_6 w i ∧ take074_6 w i ≤ w i := by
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
  have mass6 : mass (take074_6 w) = mass w / 2 := by
    norm_num [mass, take074_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f6 w) + f17 w)) + (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * ((-(cut71 w))) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi7 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut75 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap7 : ∀ i, 0 ≤ take074_7 w i ∧ take074_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take074_7 w) = mass w / 2 := by
    norm_num [mass, take074_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f18 w + ((-(cut71 w)) + (-(cut75 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut45 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap8 : ∀ i, 0 ≤ take074_8 w i ∧ take074_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take074_8 w) = mass w / 2 := by
    norm_num [mass, take074_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut75 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap9 : ∀ i, 0 ≤ take074_9 w i ∧ take074_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take074_9 w) = mass w / 2 := by
    norm_num [mass, take074_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 3 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((2 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f6 w)) + ((2 / 3 : ℝ) * (f7 w) + (f17 w + f19 w))) + (((1 / 3 : ℝ) * (f20 w) + (2 / 3 : ℝ) * ((-(cut0 w)))) + ((2 / 3 : ℝ) * (cut45 w) + ((-(cut71 w)) + (2 / 3 : ℝ) * (w 10))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 3 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut75 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap10 : ∀ i, 0 ≤ take074_10 w i ∧ take074_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take074_10 w) = mass w / 2 := by
    norm_num [mass, take074_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1 / 50 : ℝ) * (energy (take074_0 w)) + (41 / 1000 : ℝ) * (energy (take074_1 w))) + ((23 / 250 : ℝ) * (energy (take074_2 w)) + ((3 / 200 : ℝ) * (energy (take074_3 w)) + (63 / 500 : ℝ) * (energy (take074_4 w))))) + (((49 / 1000 : ℝ) * (energy (take074_5 w)) + ((97 / 1000 : ℝ) * (energy (take074_6 w)) + (201 / 1000 : ℝ) * (energy (take074_7 w)))) + ((23 / 200 : ℝ) * (energy (take074_8 w)) + ((27 / 500 : ℝ) * (energy (take074_9 w)) + (19 / 100 : ℝ) * (energy (take074_10 w)))))) := by
    calc
      0 ≤ ((((((((1 / 500 : ℝ) * ((w 0) * (f7 w)) + (73 / 500 : ℝ) * ((w 0) * (f17 w))) + ((21 / 100 : ℝ) * ((w 0) * (f19 w)) + (2 / 25 : ℝ) * ((w 0) * ((-(cut75 w)))))) + (((19 / 1000 : ℝ) * ((w 2) * ((-(cut75 w)))) + (9 / 200 : ℝ) * ((w 3) * (f14 w))) + ((53 / 1000 : ℝ) * ((w 3) * ((-(cut75 w)))) + ((79 / 500 : ℝ) * ((w 6) * ((-(cut0 w)))) + (331 / 500 : ℝ) * ((w 6) * ((-(cut71 w)))))))) + ((((27 / 40 : ℝ) * ((w 7) * (f2 w)) + (123 / 1000 : ℝ) * ((w 7) * (f7 w))) + ((47 / 1000 : ℝ) * ((w 10) * (f16 w)) + ((29 / 250 : ℝ) * ((w 10) * (f17 w)) + (89 / 1000 : ℝ) * ((w 10) * ((-(cut63 w))))))) + (((23 / 250 : ℝ) * ((f0 w) * (f7 w)) + (19 / 250 : ℝ) * ((f0 w) * (cut45 w))) + ((47 / 1000 : ℝ) * ((f1 w) * (f17 w)) + ((1 / 40 : ℝ) * ((f1 w) * (f19 w)) + (59 / 100 : ℝ) * ((f2 w) * (f3 w))))))) + (((((24 / 125 : ℝ) * ((f2 w) * (f5 w)) + (163 / 1000 : ℝ) * ((f2 w) * (f10 w))) + ((39 / 125 : ℝ) * ((f2 w) * (f13 w)) + ((13 / 50 : ℝ) * ((f2 w) * (f14 w)) + (77 / 1000 : ℝ) * ((f2 w) * (f15 w))))) + (((319 / 1000 : ℝ) * ((f2 w) * (f17 w)) + (181 / 250 : ℝ) * ((f2 w) * (f19 w))) + ((3 / 100 : ℝ) * ((f2 w) * (f20 w)) + ((31 / 250 : ℝ) * ((f2 w) * (cut45 w)) + (1 / 250 : ℝ) * ((f2 w) * ((-(cut71 w)))))))) + ((((517 / 1000 : ℝ) * ((f4 w) * (f7 w)) + (17 / 500 : ℝ) * ((f5 w) * (f9 w))) + ((13 / 200 : ℝ) * ((f6 w) * (f9 w)) + ((47 / 200 : ℝ) * ((f6 w) * (f16 w)) + (137 / 1000 : ℝ) * ((f7 w) * (f11 w))))) + (((233 / 1000 : ℝ) * ((f7 w) * (f13 w)) + (439 / 1000 : ℝ) * ((f7 w) * (f18 w))) + ((77 / 125 : ℝ) * ((f7 w) * (f19 w)) + ((11 / 50 : ℝ) * ((f7 w) * (cut45 w)) + (91 / 250 : ℝ) * ((f7 w) * ((-(cut46 w)))))))))) + ((((((21 / 1000 : ℝ) * ((f9 w) * (f11 w)) + (351 / 1000 : ℝ) * ((f9 w) * (f14 w))) + ((19 / 200 : ℝ) * ((f9 w) * (cut45 w)) + (83 / 500 : ℝ) * ((f9 w) * (cut65 w)))) + (((21 / 1000 : ℝ) * ((f10 w) * (f20 w)) + (13 / 250 : ℝ) * ((f10 w) * ((-(cut0 w))))) + ((11 / 500 : ℝ) * ((f10 w) * (cut45 w)) + ((7 / 200 : ℝ) * ((f10 w) * ((-(cut66 w)))) + (17 / 500 : ℝ) * ((f12 w) * ((-(cut71 w)))))))) + ((((21 / 500 : ℝ) * ((f13 w) * (f17 w)) + (53 / 500 : ℝ) * ((f14 w) * (f14 w))) + ((147 / 1000 : ℝ) * ((f14 w) * (f16 w)) + ((3 / 20 : ℝ) * ((f14 w) * (cut45 w)) + (11 / 1000 : ℝ) * ((f14 w) * ((-(cut71 w))))))) + (((17 / 1000 : ℝ) * ((f16 w) * (f19 w)) + (171 / 500 : ℝ) * ((f16 w) * (cut45 w))) + ((17 / 500 : ℝ) * ((f16 w) * ((-(cut75 w)))) + ((63 / 125 : ℝ) * ((f17 w) * (f17 w)) + (333 / 1000 : ℝ) * ((f18 w) * (f18 w))))))) + (((((7 / 200 : ℝ) * ((f18 w) * (cut45 w)) + (79 / 125 : ℝ) * ((f18 w) * ((-(cut71 w))))) + ((59 / 250 : ℝ) * ((f19 w) * (f19 w)) + ((133 / 1000 : ℝ) * ((f19 w) * ((-(cut71 w)))) + (9 / 200 : ℝ) * ((f20 w) * ((-(cut75 w))))))) + (((113 / 1000 : ℝ) * (((-(cut63 w))) * ((-(cut75 w)))) + (299 / 1000 : ℝ) * (((-(cut66 w))) * ((-(cut71 w))))) + ((107 / 32000 : ℝ) * (w 0 * w 0) + ((23 / 3200 : ℝ) * (w 0 * w 1) + (1 / 128 : ℝ) * (w 0 * w 2))))) + ((((21 / 3200 : ℝ) * (w 0 * w 3) + (21 / 3200 : ℝ) * (w 0 * w 4)) + ((19 / 3200 : ℝ) * (w 0 * w 5) + ((23 / 3200 : ℝ) * (w 0 * w 6) + (107 / 16000 : ℝ) * (w 0 * w 7)))) + (((107 / 16000 : ℝ) * (w 0 * w 8) + (119 / 16000 : ℝ) * (w 0 * w 9)) + ((121 / 16000 : ℝ) * (w 0 * w 10) + ((23 / 3200 : ℝ) * (w 0 * w 11) + (117 / 16000 : ℝ) * (w 0 * w 12)))))))) + (((((((123 / 32000 : ℝ) * (w 1 * w 1) + (133 / 16000 : ℝ) * (w 1 * w 2)) + ((97 / 16000 : ℝ) * (w 1 * w 3) + (97 / 16000 : ℝ) * (w 1 * w 4))) + (((87 / 16000 : ℝ) * (w 1 * w 5) + (123 / 16000 : ℝ) * (w 1 * w 6)) + ((23 / 3200 : ℝ) * (w 1 * w 7) + ((99 / 16000 : ℝ) * (w 1 * w 8) + (127 / 16000 : ℝ) * (w 1 * w 9))))) + ((((113 / 16000 : ℝ) * (w 1 * w 10) + (123 / 16000 : ℝ) * (w 1 * w 11)) + ((109 / 16000 : ℝ) * (w 1 * w 12) + ((143 / 32000 : ℝ) * (w 2 * w 2) + (107 / 16000 : ℝ) * (w 2 * w 3)))) + (((107 / 16000 : ℝ) * (w 2 * w 4) + (97 / 16000 : ℝ) * (w 2 * w 5)) + ((101 / 16000 : ℝ) * (w 2 * w 6) + ((1 / 128 : ℝ) * (w 2 * w 7) + (93 / 16000 : ℝ) * (w 2 * w 8)))))) + (((((121 / 16000 : ℝ) * (w 2 * w 9) + (91 / 16000 : ℝ) * (w 2 * w 10)) + ((117 / 16000 : ℝ) * (w 2 * w 11) + ((103 / 16000 : ℝ) * (w 2 * w 12) + (27 / 6400 : ℝ) * (w 3 * w 3)))) + (((27 / 3200 : ℝ) * (w 3 * w 4) + (1 / 128 : ℝ) * (w 3 * w 5)) + ((97 / 16000 : ℝ) * (w 3 * w 6) + ((121 / 16000 : ℝ) * (w 3 * w 7) + (89 / 16000 : ℝ) * (w 3 * w 8))))) + ((((101 / 16000 : ℝ) * (w 3 * w 9) + (103 / 16000 : ℝ) * (w 3 * w 10)) + ((113 / 16000 : ℝ) * (w 3 * w 11) + ((23 / 3200 : ℝ) * (w 3 * w 12) + (27 / 6400 : ℝ) * (w 4 * w 4)))) + (((1 / 128 : ℝ) * (w 4 * w 5) + (113 / 16000 : ℝ) * (w 4 * w 6)) + ((121 / 16000 : ℝ) * (w 4 * w 7) + ((89 / 16000 : ℝ) * (w 4 * w 8) + (101 / 16000 : ℝ) * (w 4 * w 9))))))) + ((((((103 / 16000 : ℝ) * (w 4 * w 10) + (113 / 16000 : ℝ) * (w 4 * w 11)) + ((23 / 3200 : ℝ) * (w 4 * w 12) + (147 / 32000 : ℝ) * (w 5 * w 5))) + (((27 / 3200 : ℝ) * (w 5 * w 6) + (111 / 16000 : ℝ) * (w 5 * w 7)) + ((143 / 16000 : ℝ) * (w 5 * w 8) + ((91 / 16000 : ℝ) * (w 5 * w 9) + (1 / 128 : ℝ) * (w 5 * w 10))))) + ((((103 / 16000 : ℝ) * (w 5 * w 11) + (121 / 16000 : ℝ) * (w 5 * w 12)) + ((123 / 32000 : ℝ) * (w 6 * w 6) + ((23 / 3200 : ℝ) * (w 6 * w 7) + (131 / 16000 : ℝ) * (w 6 * w 8)))) + (((111 / 16000 : ℝ) * (w 6 * w 9) + (113 / 16000 : ℝ) * (w 6 * w 10)) + ((107 / 16000 : ℝ) * (w 6 * w 11) + ((93 / 16000 : ℝ) * (w 6 * w 12) + (107 / 32000 : ℝ) * (w 7 * w 7)))))) + (((((107 / 16000 : ℝ) * (w 7 * w 8) + (119 / 16000 : ℝ) * (w 7 * w 9)) + ((21 / 3200 : ℝ) * (w 7 * w 10) + ((23 / 3200 : ℝ) * (w 7 * w 11) + (117 / 16000 : ℝ) * (w 7 * w 12)))) + (((139 / 32000 : ℝ) * (w 8 * w 8) + (103 / 16000 : ℝ) * (w 8 * w 9)) + ((121 / 16000 : ℝ) * (w 8 * w 10) + ((23 / 3200 : ℝ) * (w 8 * w 11) + (101 / 16000 : ℝ) * (w 8 * w 12))))) + ((((131 / 32000 : ℝ) * (w 9 * w 9) + (101 / 16000 : ℝ) * (w 9 * w 10)) + ((127 / 16000 : ℝ) * (w 9 * w 11) + ((113 / 16000 : ℝ) * (w 9 * w 12) + (103 / 32000 : ℝ) * (w 10 * w 10)))) + (((129 / 16000 : ℝ) * (w 10 * w 11) + (23 / 3200 : ℝ) * (w 10 * w 12)) + ((91 / 32000 : ℝ) * (w 11 * w 11) + ((141 / 16000 : ℝ) * (w 11 * w 12) + (19 / 6400 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h0 h41)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h41)) (mul_nonneg (by norm_num) (mul_nonneg h3 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (mul_nonneg (by norm_num) (mul_nonneg h7 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h10 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h20)) (mul_nonneg (by norm_num) (mul_nonneg h13 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h20)) (mul_nonneg (by norm_num) (mul_nonneg h18 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h24))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h36)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h24)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h38)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h27 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h29 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h41)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75, take074_0, take074_1, take074_2, take074_3, take074_4, take074_5, take074_6, take074_7, take074_8, take074_9, take074_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take074_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take074_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take074_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take074_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take074_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take074_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take074_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take074_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take074_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take074_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take074_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell074
end E128Session82f0.QFull
