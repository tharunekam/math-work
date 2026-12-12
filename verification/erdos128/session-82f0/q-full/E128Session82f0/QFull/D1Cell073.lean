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

def take073_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))

def take073_1 (w : W) : W := fun i => match i.val with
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

def take073_2 (w : W) : W := fun i => match i.val with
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

def take073_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))

def take073_4 (w : W) : W := fun i => match i.val with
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

def take073_5 (w : W) : W := fun i => match i.val with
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

def take073_6 (w : W) : W := fun i => match i.val with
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

def take073_7 (w : W) : W := fun i => match i.val with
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

def take073_8 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

def take073_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take073_10 (w : W) : W := fun i => match i.val with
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

def take073_11 (w : W) : W := fun i => match i.val with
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

theorem cell073 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (_h37 : 0 ≤ (-(cut63 w)))
    (_h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ (-(cut71 w)))
    (_h41 : 0 ≤ cut75 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f7 w)) + (f18 w + ((-(cut0 w)) + (-(cut71 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap0 : ∀ i, 0 ≤ take073_0 w i ∧ take073_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take073_0 w) = mass w / 2 := by
    norm_num [mass, take073_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut71 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap1 : ∀ i, 0 ≤ take073_1 w i ∧ take073_1 w i ≤ w i := by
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
  have mass1 : mass (take073_1 w) = mass w / 2 := by
    norm_num [mass, take073_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut71 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap2 : ∀ i, 0 ≤ take073_2 w i ∧ take073_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take073_2 w) = mass w / 2 := by
    norm_num [mass, take073_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut45 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f7 w)) + (f18 w + ((-(cut0 w)) + (-(cut71 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap3 : ∀ i, 0 ≤ take073_3 w i ∧ take073_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take073_3 w) = mass w / 2 := by
    norm_num [mass, take073_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap4 : ∀ i, 0 ≤ take073_4 w i ∧ take073_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take073_4 w) = mass w / 2 := by
    norm_num [mass, take073_4] ; ring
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
  have cap5 : ∀ i, 0 ≤ take073_5 w i ∧ take073_5 w i ≤ w i := by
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
  have mass5 : mass (take073_5 w) = mass w / 2 := by
    norm_num [mass, take073_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap6 : ∀ i, 0 ≤ take073_6 w i ∧ take073_6 w i ≤ w i := by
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
  have mass6 : mass (take073_6 w) = mass w / 2 := by
    norm_num [mass, take073_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap7 : ∀ i, 0 ≤ take073_7 w i ∧ take073_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take073_7 w) = mass w / 2 := by
    norm_num [mass, take073_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut71 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (w 2 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap8 : ∀ i, 0 ≤ take073_8 w i ∧ take073_8 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take073_8 w) = mass w / 2 := by
    norm_num [mass, take073_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut71 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * (f20 w)) + ((-(cut0 w)) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap9 : ∀ i, 0 ≤ take073_9 w i ∧ take073_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take073_9 w) = mass w / 2 := by
    norm_num [mass, take073_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut75 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi10 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut46 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap10 : ∀ i, 0 ≤ take073_10 w i ∧ take073_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take073_10 w) = mass w / 2 := by
    norm_num [mass, take073_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut75 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have hi11 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + ((f14 w + (-(cut0 w))) + ((-(cut71 w)) + w 3))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75] ; ring
  have cap11 : ∀ i, 0 ≤ take073_11 w i ∧ take073_11 w i ≤ w i := by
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
  have mass11 : mass (take073_11 w) = mass w / 2 := by
    norm_num [mass, take073_11] ; ring
  have square0 : 0 ≤ (13859 / 50000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + w 2)) + ((-6) * (w 3) + ((-2) * (w 4) + (-4) * (w 5)))) + ((5 * (w 6) + (2 * (w 7) + 2 * (w 8))) + (5 * (w 9) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (25851 / 100000000 : ℝ) * (((((w 1 + w 2) + ((-(w 4)) + (w 5 + (-(w 6))))) + ((2 * (w 7) + (3 * (w 8) + (-2) * (w 9))) + ((-(w 10)) + (w 11 + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (37521 / 100000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + w 2)) + ((-4) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((3 * (w 6) + (2 * (w 7) + w 8)) + (3 * (w 9) + (w 10 + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (282693 / 100000000 : ℝ) * (((((w 1 + (-(w 2))) + (2 * (w 3) + (w 4 + w 5))) + (((-3) * (w 6) + ((-2) * (w 7) + (-(w 8)))) + (w 10 + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (54693 / 100000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-3) * (w 5) + ((-4) * (w 6) + (-2) * (w 7)))) + ((2 * (w 8) + 2 * (w 9)) + (w 10 + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (57307 / 100000000 : ℝ) * (((((3 * (w 0) + 3 * (w 2)) + (w 4 + ((-6) * (w 5) + (-3) * (w 6)))) + (((-6) * (w 7) + (3 * (w 8) + 5 * (w 9))) + (8 * (w 10) + ((-8) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (39599 / 25000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + (-(w 2)))) + ((-6) * (w 3) + (2 * (w 4) + 4 * (w 5)))) + ((4 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((w 9 + (-2) * (w 10)) + (2 * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (23333 / 10000000 : ℝ) * (((((w 1 + w 2) + (w 3 + (-2) * (w 4))) + (((-(w 5)) + w 7) + (4 * (w 8) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (46873 / 100000000 : ℝ) * (((((w 0 + (3 * (w 1) + w 2)) + (w 4 + ((-(w 5)) + (-6) * (w 6)))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (537 / 2500000 : ℝ) * (((((2 * (w 0) + 5 * (w 1)) + (3 * (w 3) + (6 * (w 5) + (-3) * (w 6)))) + ((w 7 + (-(w 8))) + ((-4) * (w 9) + ((-3) * (w 10) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (11287 / 25000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-(w 3)) + (4 * (w 4) + w 5))) + ((4 * (w 6) + (2 * (w 8) + (-6) * (w 9))) + ((-4) * (w 10) + ((-8) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (18041 / 50000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (4 * (w 2) + ((-6) * (w 3) + (-2) * (w 5)))) + ((3 * (w 6) + (w 7 + (-(w 8)))) + (2 * (w 9) + (4 * (w 10) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (807663 / 100000000 : ℝ) * (((((w 2 + (-(w 4))) + (2 * (w 6) + 2 * (w 7))) + ((3 * (w 8) + (-(w 9))) + ((-(w 10)) + (w 11 + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (1337 / 3125000 : ℝ) * (((((w 0 + (5 * (w 1) + (-2) * (w 2))) + (w 3 + ((-2) * (w 4) + w 5))) + (((-8) * (w 6) + (w 7 + 3 * (w 8))) + (w 9 + (2 * (w 10) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (28919 / 50000000 : ℝ) * (((((w 0 + (2 * (w 1) + (-(w 2)))) + (7 * (w 3) + ((-7) * (w 5) + (-3) * (w 6)))) + (((-6) * (w 7) + (3 * (w 8) + w 9)) + ((-2) * (w 10) + ((-(w 11)) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((722981 / 100000000 : ℝ) * (energy (take073_0 w)) + ((1992227 / 12500000 : ℝ) * (energy (take073_1 w)) + (513729 / 6250000 : ℝ) * (energy (take073_2 w)))) + ((13477409 / 100000000 : ℝ) * (energy (take073_3 w)) + ((11029523 / 100000000 : ℝ) * (energy (take073_4 w)) + (1056873 / 20000000 : ℝ) * (energy (take073_5 w))))) + (((4056697 / 25000000 : ℝ) * (energy (take073_6 w)) + ((3577261 / 50000000 : ℝ) * (energy (take073_7 w)) + (30657 / 781250 : ℝ) * (energy (take073_8 w)))) + ((408833 / 50000000 : ℝ) * (energy (take073_9 w)) + ((201543 / 1250000 : ℝ) * (energy (take073_10 w)) + (108173 / 10000000 : ℝ) * (energy (take073_11 w)))))) := by
    calc
      0 ≤ ((((((((695501 / 20000000 : ℝ) * ((w 0) * ((-(cut0 w)))) + (9256483 / 100000000 : ℝ) * ((w 3) * (f4 w))) + ((3142857 / 50000000 : ℝ) * ((w 3) * (f8 w)) + ((22129513 / 100000000 : ℝ) * ((w 3) * (f10 w)) + (4808927 / 100000000 : ℝ) * ((w 3) * (f15 w))))) + (((64679 / 10000000 : ℝ) * ((w 3) * (f20 w)) + (1249413 / 50000000 : ℝ) * ((w 3) * ((-(cut0 w))))) + ((32319287 / 100000000 : ℝ) * ((w 3) * ((-(cut71 w)))) + ((1170879 / 100000000 : ℝ) * ((w 6) * (cut45 w)) + (17422981 / 100000000 : ℝ) * ((w 6) * ((-(cut71 w)))))))) + ((((1974353 / 25000000 : ℝ) * ((w 10) * (f7 w)) + (7831791 / 100000000 : ℝ) * ((w 10) * (f16 w))) + ((592497 / 50000000 : ℝ) * ((w 10) * (f17 w)) + ((307047 / 20000000 : ℝ) * ((w 10) * (f18 w)) + (18435631 / 50000000 : ℝ) * ((w 12) * (f2 w))))) + (((8158833 / 50000000 : ℝ) * ((f2 w) * (f7 w)) + (13670161 / 100000000 : ℝ) * ((f2 w) * (f9 w))) + ((30947247 / 100000000 : ℝ) * ((f2 w) * (f10 w)) + ((1180913 / 10000000 : ℝ) * ((f2 w) * (f11 w)) + (1456299 / 25000000 : ℝ) * ((f2 w) * (f12 w))))))) + (((((1711011 / 50000000 : ℝ) * ((f2 w) * (f13 w)) + (45194927 / 100000000 : ℝ) * ((f2 w) * (f14 w))) + ((33406109 / 100000000 : ℝ) * ((f2 w) * (f16 w)) + ((3915421 / 100000000 : ℝ) * ((f2 w) * (f17 w)) + (38631827 / 100000000 : ℝ) * ((f2 w) * (f18 w))))) + (((7528497 / 25000000 : ℝ) * ((f2 w) * (f19 w)) + (1462091 / 6250000 : ℝ) * ((f2 w) * ((-(cut0 w))))) + ((11193 / 3125000 : ℝ) * ((f5 w) * (f9 w)) + ((821843 / 100000000 : ℝ) * ((f5 w) * ((-(cut0 w)))) + (1419511 / 100000000 : ℝ) * ((f6 w) * (f9 w)))))) + ((((6803659 / 100000000 : ℝ) * ((f6 w) * (f18 w)) + (2360831 / 100000000 : ℝ) * ((f6 w) * ((-(cut0 w))))) + ((60376543 / 100000000 : ℝ) * ((f7 w) * (f10 w)) + ((703061 / 100000000 : ℝ) * ((f7 w) * (f12 w)) + (435789 / 50000000 : ℝ) * ((f7 w) * (f13 w))))) + (((51667793 / 50000000 : ℝ) * ((f7 w) * (f19 w)) + ((1276813 / 20000000 : ℝ) * ((f9 w) * (f20 w)) + (14611433 / 100000000 : ℝ) * ((f10 w) * (f10 w)))) + ((372299 / 25000000 : ℝ) * ((f10 w) * (f12 w)) + ((276887 / 10000000 : ℝ) * ((f10 w) * (f16 w)) + (4032083 / 25000000 : ℝ) * ((f10 w) * ((-(cut0 w)))))))))) + ((((((1361621 / 100000000 : ℝ) * ((f10 w) * ((-(cut46 w)))) + (11677343 / 100000000 : ℝ) * ((f12 w) * (f18 w))) + ((36119 / 20000000 : ℝ) * ((f12 w) * ((-(cut71 w)))) + ((40879 / 100000000 : ℝ) * ((f13 w) * (f17 w)) + (1097641 / 20000000 : ℝ) * ((f14 w) * (f16 w))))) + (((3359 / 50000000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (998693 / 100000000 : ℝ) * ((f16 w) * (f19 w))) + ((1161243 / 25000000 : ℝ) * ((f16 w) * ((-(cut71 w)))) + ((3057531 / 20000000 : ℝ) * ((f17 w) * (f19 w)) + (7061827 / 12500000 : ℝ) * ((f18 w) * (f19 w)))))) + ((((573499 / 100000000 : ℝ) * ((f18 w) * (f20 w)) + (43277 / 6250000 : ℝ) * ((f18 w) * ((-(cut0 w))))) + ((1705939 / 50000000 : ℝ) * ((f19 w) * ((-(cut71 w)))) + ((4789839 / 25000000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (1735813 / 50000000 : ℝ) * ((f20 w) * (cut45 w))))) + (((1444127 / 50000000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + ((312903 / 4000000 : ℝ) * ((f20 w) * ((-(cut71 w)))) + (18613 / 1000000 : ℝ) * (((-(cut0 w))) * (cut45 w)))) + ((6120151 / 50000000 : ℝ) * (((-(cut66 w))) * ((-(cut71 w)))) + ((13859 / 50000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + w 2)) + ((-6) * (w 3) + ((-2) * (w 4) + (-4) * (w 5)))) + ((5 * (w 6) + (2 * (w 7) + 2 * (w 8))) + (5 * (w 9) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) + (25851 / 100000000 : ℝ) * (((((w 1 + w 2) + ((-(w 4)) + (w 5 + (-(w 6))))) + ((2 * (w 7) + (3 * (w 8) + (-2) * (w 9))) + ((-(w 10)) + (w 11 + (-4) * (w 12)))))) ^ 2)))))) + (((((37521 / 100000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + w 2)) + ((-4) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((3 * (w 6) + (2 * (w 7) + w 8)) + (3 * (w 9) + (w 10 + (-2) * (w 12)))))) ^ 2) + (282693 / 100000000 : ℝ) * (((((w 1 + (-(w 2))) + (2 * (w 3) + (w 4 + w 5))) + (((-3) * (w 6) + ((-2) * (w 7) + (-(w 8)))) + (w 10 + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2)) + ((54693 / 100000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-3) * (w 5) + ((-4) * (w 6) + (-2) * (w 7)))) + ((2 * (w 8) + 2 * (w 9)) + (w 10 + ((-(w 11)) + 3 * (w 12)))))) ^ 2) + ((57307 / 100000000 : ℝ) * (((((3 * (w 0) + 3 * (w 2)) + (w 4 + ((-6) * (w 5) + (-3) * (w 6)))) + (((-6) * (w 7) + (3 * (w 8) + 5 * (w 9))) + (8 * (w 10) + ((-8) * (w 11) + 7 * (w 12)))))) ^ 2) + (39599 / 25000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + (-(w 2)))) + ((-6) * (w 3) + (2 * (w 4) + 4 * (w 5)))) + ((4 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((w 9 + (-2) * (w 10)) + (2 * (w 11) + (-6) * (w 12)))))) ^ 2)))) + (((23333 / 10000000 : ℝ) * (((((w 1 + w 2) + (w 3 + (-2) * (w 4))) + (((-(w 5)) + w 7) + (4 * (w 8) + (2 * (w 10) + (-3) * (w 12)))))) ^ 2) + (46873 / 100000000 : ℝ) * (((((w 0 + (3 * (w 1) + w 2)) + (w 4 + ((-(w 5)) + (-6) * (w 6)))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2)) + ((537 / 2500000 : ℝ) * (((((2 * (w 0) + 5 * (w 1)) + (3 * (w 3) + (6 * (w 5) + (-3) * (w 6)))) + ((w 7 + (-(w 8))) + ((-4) * (w 9) + ((-3) * (w 10) + (-5) * (w 12)))))) ^ 2) + ((11287 / 25000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-(w 3)) + (4 * (w 4) + w 5))) + ((4 * (w 6) + (2 * (w 8) + (-6) * (w 9))) + ((-4) * (w 10) + ((-8) * (w 11) + 5 * (w 12)))))) ^ 2) + (18041 / 50000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (4 * (w 2) + ((-6) * (w 3) + (-2) * (w 5)))) + ((3 * (w 6) + (w 7 + (-(w 8)))) + (2 * (w 9) + (4 * (w 10) + (-4) * (w 11)))))) ^ 2))))) + ((((807663 / 100000000 : ℝ) * (((((w 2 + (-(w 4))) + (2 * (w 6) + 2 * (w 7))) + ((3 * (w 8) + (-(w 9))) + ((-(w 10)) + (w 11 + (-4) * (w 12)))))) ^ 2) + (1337 / 3125000 : ℝ) * (((((w 0 + (5 * (w 1) + (-2) * (w 2))) + (w 3 + ((-2) * (w 4) + w 5))) + (((-8) * (w 6) + (w 7 + 3 * (w 8))) + (w 9 + (2 * (w 10) + (-4) * (w 12)))))) ^ 2)) + ((28919 / 50000000 : ℝ) * (((((w 0 + (2 * (w 1) + (-(w 2)))) + (7 * (w 3) + ((-7) * (w 5) + (-3) * (w 6)))) + (((-6) * (w 7) + (3 * (w 8) + w 9)) + ((-2) * (w 10) + ((-(w 11)) + 8 * (w 12)))))) ^ 2) + ((8263 / 3200000000 : ℝ) * (w 0 * w 0) + (17364597 / 320000000 : ℝ) * (w 0 * w 1)))) + (((8267 / 1600000000 : ℝ) * (w 0 * w 2) + ((8391 / 1600000000 : ℝ) * (w 0 * w 3) + (1657 / 320000000 : ℝ) * (w 0 * w 4))) + ((8451 / 1600000000 : ℝ) * (w 0 * w 5) + ((238289343 / 1600000000 : ℝ) * (w 0 * w 6) + (8423 / 1600000000 : ℝ) * (w 0 * w 7)))))))) + (((((((8321 / 1600000000 : ℝ) * (w 0 * w 8) + (7869 / 1600000000 : ℝ) * (w 0 * w 9)) + ((7803 / 1600000000 : ℝ) * (w 0 * w 10) + ((8297 / 1600000000 : ℝ) * (w 0 * w 11) + (1637 / 320000000 : ℝ) * (w 0 * w 12)))) + (((8619 / 3200000000 : ℝ) * (w 1 * w 1) + (8093 / 1600000000 : ℝ) * (w 1 * w 2)) + ((101543097 / 1600000000 : ℝ) * (w 1 * w 3) + ((8223 / 1600000000 : ℝ) * (w 1 * w 4) + (8453 / 1600000000 : ℝ) * (w 1 * w 5))))) + ((((7873 / 1600000000 : ℝ) * (w 1 * w 6) + (8217 / 1600000000 : ℝ) * (w 1 * w 7)) + ((8323 / 1600000000 : ℝ) * (w 1 * w 8) + ((327 / 64000000 : ℝ) * (w 1 * w 9) + (8093 / 1600000000 : ℝ) * (w 1 * w 10)))) + (((8427 / 1600000000 : ℝ) * (w 1 * w 11) + (8011 / 1600000000 : ℝ) * (w 1 * w 12)) + ((8431 / 3200000000 : ℝ) * (w 2 * w 2) + ((8027 / 1600000000 : ℝ) * (w 2 * w 3) + (8481 / 1600000000 : ℝ) * (w 2 * w 4)))))) + (((((8711 / 1600000000 : ℝ) * (w 2 * w 5) + (1767 / 320000000 : ℝ) * (w 2 * w 6)) + ((8651 / 1600000000 : ℝ) * (w 2 * w 7) + ((8181 / 1600000000 : ℝ) * (w 2 * w 8) + (7697 / 1600000000 : ℝ) * (w 2 * w 9)))) + (((7663 / 1600000000 : ℝ) * (w 2 * w 10) + (8141 / 1600000000 : ℝ) * (w 2 * w 11)) + ((1609 / 320000000 : ℝ) * (w 2 * w 12) + ((8903 / 3200000000 : ℝ) * (w 3 * w 3) + (8413 / 1600000000 : ℝ) * (w 3 * w 4))))) + ((((8131 / 1600000000 : ℝ) * (w 3 * w 5) + (37731647 / 1600000000 : ℝ) * (w 3 * w 6)) + ((7831 / 1600000000 : ℝ) * (w 3 * w 7) + ((8241 / 1600000000 : ℝ) * (w 3 * w 8) + (8221 / 1600000000 : ℝ) * (w 3 * w 9)))) + (((7851 / 1600000000 : ℝ) * (w 3 * w 10) + ((8409 / 1600000000 : ℝ) * (w 3 * w 11) + (8569 / 1600000000 : ℝ) * (w 3 * w 12))) + ((8467 / 3200000000 : ℝ) * (w 4 * w 4) + ((1669 / 320000000 : ℝ) * (w 4 * w 5) + (8501 / 1600000000 : ℝ) * (w 4 * w 6))))))) + ((((((8269 / 1600000000 : ℝ) * (w 4 * w 7) + (8359 / 1600000000 : ℝ) * (w 4 * w 8)) + ((7763 / 1600000000 : ℝ) * (w 4 * w 9) + ((1597 / 320000000 : ℝ) * (w 4 * w 10) + (7871 / 1600000000 : ℝ) * (w 4 * w 11)))) + (((8607 / 1600000000 : ℝ) * (w 4 * w 12) + (8799 / 3200000000 : ℝ) * (w 5 * w 5)) + ((8011 / 1600000000 : ℝ) * (w 5 * w 6) + ((8339 / 1600000000 : ℝ) * (w 5 * w 7) + (1641 / 320000000 : ℝ) * (w 5 * w 8))))) + ((((321 / 64000000 : ℝ) * (w 5 * w 9) + (8871 / 1600000000 : ℝ) * (w 5 * w 10)) + ((7589 / 1600000000 : ℝ) * (w 5 * w 11) + ((8021 / 1600000000 : ℝ) * (w 5 * w 12) + (8759 / 3200000000 : ℝ) * (w 6 * w 6)))) + (((8143 / 1600000000 : ℝ) * (w 6 * w 7) + ((8313 / 1600000000 : ℝ) * (w 6 * w 8) + (8133 / 1600000000 : ℝ) * (w 6 * w 9))) + ((1703 / 320000000 : ℝ) * (w 6 * w 10) + ((7377 / 1600000000 : ℝ) * (w 6 * w 11) + (8961 / 1600000000 : ℝ) * (w 6 * w 12)))))) + (((((8231 / 3200000000 : ℝ) * (w 7 * w 7) + (8289 / 1600000000 : ℝ) * (w 7 * w 8)) + ((8477 / 1600000000 : ℝ) * (w 7 * w 9) + ((9019 / 1600000000 : ℝ) * (w 7 * w 10) + (7641 / 1600000000 : ℝ) * (w 7 * w 11)))) + (((8201 / 1600000000 : ℝ) * (w 7 * w 12) + (8379 / 3200000000 : ℝ) * (w 8 * w 8)) + ((8007 / 1600000000 : ℝ) * (w 8 * w 9) + ((1537 / 320000000 : ℝ) * (w 8 * w 10) + (8307 / 1600000000 : ℝ) * (w 8 * w 11))))) + ((((8403 / 1600000000 : ℝ) * (w 8 * w 12) + (8883 / 3200000000 : ℝ) * (w 9 * w 9)) + ((1661 / 320000000 : ℝ) * (w 9 * w 10) + ((9407 / 1600000000 : ℝ) * (w 9 * w 11) + (7743 / 1600000000 : ℝ) * (w 9 * w 12)))) + (((7791 / 3200000000 : ℝ) * (w 10 * w 10) + ((9629 / 1600000000 : ℝ) * (w 10 * w 11) + (7101 / 1600000000 : ℝ) * (w 10 * w 12))) + ((8331 / 3200000000 : ℝ) * (w 11 * w 11) + ((8427 / 1600000000 : ℝ) * (w 11 * w 12) + (71 / 25600000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (mul_nonneg (by norm_num) (mul_nonneg h3 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h33)) (mul_nonneg (by norm_num) (mul_nonneg h3 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h20)) (mul_nonneg (by norm_num) (mul_nonneg h10 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h31)) (mul_nonneg (by norm_num) (mul_nonneg h12 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h25))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h25)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h29)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h25 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h40)) (add_nonneg square0 square1))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square2 square3) (add_nonneg square4 (add_nonneg square5 square6))) (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11)))) (add_nonneg (add_nonneg (add_nonneg square12 square13) (add_nonneg square14 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut75, take073_0, take073_1, take073_2, take073_3, take073_4, take073_5, take073_6, take073_7, take073_8, take073_9, take073_10, take073_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take073_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take073_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take073_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take073_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take073_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take073_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take073_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take073_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take073_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take073_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take073_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take073_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell073
end E128Session82f0.QFull
