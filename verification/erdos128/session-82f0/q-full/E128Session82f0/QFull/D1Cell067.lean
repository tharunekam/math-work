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

def take067_0 (w : W) : W := fun i => match i.val with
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

def take067_1 (w : W) : W := fun i => match i.val with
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

def take067_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 11 => w 11
  | _ => 0

def take067_3 (w : W) : W := fun i => match i.val with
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

def take067_4 (w : W) : W := fun i => match i.val with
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

def take067_5 (w : W) : W := fun i => match i.val with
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

def take067_6 (w : W) : W := fun i => match i.val with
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

def take067_7 (w : W) : W := fun i => match i.val with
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

def take067_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell067 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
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
    (h36 : 0 ≤ (-(cut46 w)))
    (h37 : 0 ≤ (-(cut63 w)))
    (_h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ cut66 w)
    (h40 : 0 ≤ (-(cut67 w)))
    (h41 : 0 ≤ (-(cut68 w)))
    (h42 : 0 ≤ (-(cut69 w)))
    (h43 : 0 ≤ cut70 w) : Good w := by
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
      0 ≤ (cut45 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap0 : ∀ i, 0 ≤ take067_0 w i ∧ take067_0 w i ≤ w i := by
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
  have mass0 : mass (take067_0 w) = mass w / 2 := by
    norm_num [mass, take067_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut68 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap1 : ∀ i, 0 ≤ take067_1 w i ∧ take067_1 w i ≤ w i := by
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
  have mass1 : mass (take067_1 w) = mass w / 2 := by
    norm_num [mass, take067_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut67 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap2 : ∀ i, 0 ≤ take067_2 w i ∧ take067_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take067_2 w) = mass w / 2 := by
    norm_num [mass, take067_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap3 : ∀ i, 0 ≤ take067_3 w i ∧ take067_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take067_3 w) = mass w / 2 := by
    norm_num [mass, take067_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap4 : ∀ i, 0 ≤ take067_4 w i ∧ take067_4 w i ≤ w i := by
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
  have mass4 : mass (take067_4 w) = mass w / 2 := by
    norm_num [mass, take067_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap5 : ∀ i, 0 ≤ take067_5 w i ∧ take067_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take067_5 w) = mass w / 2 := by
    norm_num [mass, take067_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap6 : ∀ i, 0 ≤ take067_6 w i ∧ take067_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take067_6 w) = mass w / 2 := by
    norm_num [mass, take067_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut68 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi7 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap7 : ∀ i, 0 ≤ take067_7 w i ∧ take067_7 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take067_7 w) = mass w / 2 := by
    norm_num [mass, take067_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut68 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut70 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap8 : ∀ i, 0 ≤ take067_8 w i ∧ take067_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take067_8 w) = mass w / 2 := by
    norm_num [mass, take067_8] ; ring
  have square0 : 0 ≤ (1 / 500000 : ℝ) * (((((5 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-5) * (w 3) + (2 * (w 5) + (-2) * (w 6)))) + ((5 * (w 7) + (w 8 + 2 * (w 9))) + (w 10 + ((-6) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (2583 / 5000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-8) * (w 3) + (3 * (w 4) + (-5) * (w 5)))) + ((6 * (w 6) + ((-(w 8)) + 2 * (w 9))) + ((-3) * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1769 / 10000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-(w 3)))) + (w 4 + (4 * (w 5) + (-3) * (w 6)))) + ((w 7 + ((-8) * (w 8) + (-5) * (w 9))) + ((-4) * (w 10) + ((-3) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1471 / 10000000 : ℝ) * (((((2 * (w 0) + 3 * (w 1)) + ((-(w 2)) + ((-(w 3)) + (-6) * (w 6)))) + ((4 * (w 7) + 4 * (w 8)) + (5 * (w 10) + ((-(w 11)) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (3813 / 10000000 : ℝ) * (((((3 * (w 1) + (-(w 2))) + (2 * (w 3) + (w 4 + (-4) * (w 6)))) + (((-2) * (w 7) + (-(w 9))) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (77 / 5000000 : ℝ) * (((((5 * (w 0) + 8 * (w 1)) + ((-6) * (w 2) + (6 * (w 5) + (-6) * (w 6)))) + (((-(w 7)) + (6 * (w 8) + 4 * (w 9))) + ((-2) * (w 10) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (3389 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-(w 2)))) + ((-8) * (w 3) + (2 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-3) * (w 7) + 8 * (w 8))) + ((7 * (w 9) + (-(w 10))) + ((-5) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (19159 / 10000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + ((-(w 2)) + ((-4) * (w 3) + (-(w 4))))) + ((3 * (w 6) + (5 * (w 7) + 2 * (w 8))) + (w 9 + (w 10 + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (30089 / 10000000 : ℝ) * (((((3 * (w 0) + 3 * (w 1)) + ((-3) * (w 3) + ((-2) * (w 4) + (-2) * (w 5)))) + (((-2) * (w 6) + ((-(w 7)) + 3 * (w 8))) + (w 10 + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (4639 / 10000000 : ℝ) * (((((6 * (w 0) + (5 * (w 1) + (-(w 2)))) + ((-6) * (w 3) + ((-3) * (w 4) + (-4) * (w 5)))) + (((-3) * (w 6) + ((-(w 7)) + 6 * (w 8))) + (2 * (w 10) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (2061 / 2000000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-3) * (w 3) + w 4))) + ((4 * (w 6) + (-3) * (w 8)) + ((-2) * (w 9) + ((-2) * (w 10) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (5883 / 5000000 : ℝ) * (((((w 0 + w 1) + ((-(w 2)) + ((-(w 3)) + 2 * (w 4)))) + (((-4) * (w 7) + (-(w 8))) + ((-3) * (w 10) + ((-2) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (6861 / 5000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-(w 2)) + ((-(w 3)) + 2 * (w 4)))) + (((-5) * (w 7) + (-(w 8))) + ((-4) * (w 10) + ((-3) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (3423 / 2000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + ((-2) * (w 5) + 8 * (w 6)))) + (((-2) * (w 7) + ((-3) * (w 8) + w 9)) + ((-2) * (w 10) + (4 * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((142277 / 2000000 : ℝ) * (energy (take067_0 w)) + (759441 / 10000000 : ℝ) * (energy (take067_1 w))) + ((259673 / 5000000 : ℝ) * (energy (take067_2 w)) + (45541 / 2000000 : ℝ) * (energy (take067_3 w)))) + (((94751 / 625000 : ℝ) * (energy (take067_4 w)) + (102017 / 500000 : ℝ) * (energy (take067_5 w))) + ((502103 / 2000000 : ℝ) * (energy (take067_6 w)) + ((1378713 / 10000000 : ℝ) * (energy (take067_7 w)) + (336539 / 10000000 : ℝ) * (energy (take067_8 w)))))) := by
    calc
      0 ≤ ((((((((4683 / 100000 : ℝ) * ((w 0) * (f2 w)) + (14917 / 5000000 : ℝ) * ((w 0) * (f20 w))) + ((328769 / 10000000 : ℝ) * ((w 1) * (cut45 w)) + ((26157 / 400000 : ℝ) * ((w 2) * ((-(cut68 w)))) + (97491 / 1000000 : ℝ) * ((w 3) * ((-(cut69 w))))))) + (((201 / 400000 : ℝ) * ((w 5) * (f19 w)) + (153897 / 5000000 : ℝ) * ((w 5) * ((-(cut46 w))))) + ((347099 / 2500000 : ℝ) * ((w 6) * (cut45 w)) + ((335047 / 5000000 : ℝ) * ((f1 w) * (cut70 w)) + (3756973 / 10000000 : ℝ) * ((f2 w) * (f3 w)))))) + ((((266139 / 10000000 : ℝ) * ((f2 w) * (f7 w)) + (61933 / 156250 : ℝ) * ((f2 w) * (f10 w))) + ((334677 / 10000000 : ℝ) * ((f2 w) * (f13 w)) + ((779407 / 10000000 : ℝ) * ((f2 w) * (f16 w)) + (1926491 / 10000000 : ℝ) * ((f2 w) * (f18 w))))) + (((12993 / 625000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((144627 / 5000000 : ℝ) * ((f2 w) * (cut45 w)) + (232603 / 10000000 : ℝ) * ((f2 w) * ((-(cut46 w)))))) + ((31227 / 5000000 : ℝ) * ((f2 w) * ((-(cut68 w)))) + ((2990259 / 10000000 : ℝ) * ((f3 w) * (f19 w)) + (5117 / 250000 : ℝ) * ((f3 w) * (f20 w))))))) + (((((268443 / 10000000 : ℝ) * ((f3 w) * ((-(cut46 w)))) + (31541 / 1250000 : ℝ) * ((f3 w) * ((-(cut68 w))))) + ((249087 / 10000000 : ℝ) * ((f4 w) * (f19 w)) + ((153601 / 1250000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (653191 / 2500000 : ℝ) * ((f4 w) * (cut66 w))))) + (((589329 / 10000000 : ℝ) * ((f4 w) * ((-(cut68 w)))) + ((57549 / 200000 : ℝ) * ((f5 w) * (f9 w)) + (479929 / 5000000 : ℝ) * ((f5 w) * (f20 w)))) + ((188357 / 1000000 : ℝ) * ((f5 w) * ((-(cut46 w)))) + ((146343 / 2000000 : ℝ) * ((f5 w) * (cut70 w)) + (191823 / 5000000 : ℝ) * ((f6 w) * (f10 w)))))) + ((((132337 / 5000000 : ℝ) * ((f6 w) * (f16 w)) + (2002211 / 10000000 : ℝ) * ((f7 w) * (f10 w))) + ((4561 / 2500000 : ℝ) * ((f7 w) * ((-(cut46 w)))) + ((344691 / 10000000 : ℝ) * ((f8 w) * (f13 w)) + (71129 / 10000000 : ℝ) * ((f8 w) * (cut66 w))))) + (((18689 / 125000 : ℝ) * ((f9 w) * (f20 w)) + ((785561 / 2000000 : ℝ) * ((f9 w) * (cut45 w)) + (274921 / 10000000 : ℝ) * ((f9 w) * ((-(cut69 w)))))) + ((18579 / 2500000 : ℝ) * ((f10 w) * (f12 w)) + ((327617 / 10000000 : ℝ) * ((f10 w) * (cut66 w)) + (151 / 15625 : ℝ) * ((f12 w) * (f16 w)))))))) + ((((((187903 / 5000000 : ℝ) * ((f12 w) * (f17 w)) + (7419 / 2500000 : ℝ) * ((f12 w) * ((-(cut63 w))))) + ((155141 / 1250000 : ℝ) * ((f12 w) * ((-(cut69 w)))) + ((400439 / 10000000 : ℝ) * ((f13 w) * (f15 w)) + (58863 / 5000000 : ℝ) * ((f13 w) * (f16 w))))) + (((43017 / 2000000 : ℝ) * ((f13 w) * (f20 w)) + (130779 / 2000000 : ℝ) * ((f13 w) * ((-(cut46 w))))) + ((78839 / 2500000 : ℝ) * ((f13 w) * ((-(cut67 w)))) + ((1070179 / 5000000 : ℝ) * ((f13 w) * (cut70 w)) + (31543 / 10000000 : ℝ) * ((f14 w) * ((-(cut46 w)))))))) + ((((365451 / 5000000 : ℝ) * ((f15 w) * (cut66 w)) + (12771 / 1000000 : ℝ) * ((f16 w) * ((-(cut67 w))))) + ((2510057 / 10000000 : ℝ) * ((f17 w) * (f19 w)) + ((1382757 / 10000000 : ℝ) * ((f18 w) * (f20 w)) + (528617 / 10000000 : ℝ) * ((f18 w) * (cut70 w))))) + (((729777 / 5000000 : ℝ) * ((f19 w) * (cut45 w)) + ((2111423 / 10000000 : ℝ) * ((f19 w) * ((-(cut63 w)))) + (1074961 / 10000000 : ℝ) * ((f20 w) * ((-(cut0 w)))))) + ((2289 / 16000 : ℝ) * ((f20 w) * (cut45 w)) + ((589081 / 5000000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + (8311 / 2000000 : ℝ) * ((f20 w) * ((-(cut68 w))))))))) + (((((664673 / 2000000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (1468611 / 10000000 : ℝ) * ((cut45 w) * ((-(cut46 w))))) + ((181239 / 10000000 : ℝ) * ((cut45 w) * (cut70 w)) + ((2031 / 50000 : ℝ) * (((-(cut68 w))) * ((-(cut69 w)))) + (1 / 500000 : ℝ) * (((((5 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-5) * (w 3) + (2 * (w 5) + (-2) * (w 6)))) + ((5 * (w 7) + (w 8 + 2 * (w 9))) + (w 10 + ((-6) * (w 11) + (-2) * (w 12)))))) ^ 2)))) + (((2583 / 5000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + 4 * (w 2))) + ((-8) * (w 3) + (3 * (w 4) + (-5) * (w 5)))) + ((6 * (w 6) + ((-(w 8)) + 2 * (w 9))) + ((-3) * (w 10) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) + ((1769 / 10000000 : ℝ) * (((((2 * (w 0) + (3 * (w 1) + (-(w 3)))) + (w 4 + (4 * (w 5) + (-3) * (w 6)))) + ((w 7 + ((-8) * (w 8) + (-5) * (w 9))) + ((-4) * (w 10) + ((-3) * (w 11) + 8 * (w 12)))))) ^ 2) + (1471 / 10000000 : ℝ) * (((((2 * (w 0) + 3 * (w 1)) + ((-(w 2)) + ((-(w 3)) + (-6) * (w 6)))) + ((4 * (w 7) + 4 * (w 8)) + (5 * (w 10) + ((-(w 11)) + (-6) * (w 12)))))) ^ 2))) + ((3813 / 10000000 : ℝ) * (((((3 * (w 1) + (-(w 2))) + (2 * (w 3) + (w 4 + (-4) * (w 6)))) + (((-2) * (w 7) + (-(w 9))) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) + ((77 / 5000000 : ℝ) * (((((5 * (w 0) + 8 * (w 1)) + ((-6) * (w 2) + (6 * (w 5) + (-6) * (w 6)))) + (((-(w 7)) + (6 * (w 8) + 4 * (w 9))) + ((-2) * (w 10) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2) + (3389 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + (-(w 2)))) + ((-8) * (w 3) + (2 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-3) * (w 7) + 8 * (w 8))) + ((7 * (w 9) + (-(w 10))) + ((-5) * (w 11) + 3 * (w 12)))))) ^ 2))))) + ((((19159 / 10000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + ((-(w 2)) + ((-4) * (w 3) + (-(w 4))))) + ((3 * (w 6) + (5 * (w 7) + 2 * (w 8))) + (w 9 + (w 10 + (-6) * (w 12)))))) ^ 2) + (30089 / 10000000 : ℝ) * (((((3 * (w 0) + 3 * (w 1)) + ((-3) * (w 3) + ((-2) * (w 4) + (-2) * (w 5)))) + (((-2) * (w 6) + ((-(w 7)) + 3 * (w 8))) + (w 10 + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2)) + ((4639 / 10000000 : ℝ) * (((((6 * (w 0) + (5 * (w 1) + (-(w 2)))) + ((-6) * (w 3) + ((-3) * (w 4) + (-4) * (w 5)))) + (((-3) * (w 6) + ((-(w 7)) + 6 * (w 8))) + (2 * (w 10) + ((-8) * (w 11) + 6 * (w 12)))))) ^ 2) + ((2061 / 2000000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-3) * (w 3) + w 4))) + ((4 * (w 6) + (-3) * (w 8)) + ((-2) * (w 9) + ((-2) * (w 10) + 3 * (w 12)))))) ^ 2) + (5883 / 5000000 : ℝ) * (((((w 0 + w 1) + ((-(w 2)) + ((-(w 3)) + 2 * (w 4)))) + (((-4) * (w 7) + (-(w 8))) + ((-3) * (w 10) + ((-2) * (w 11) + 6 * (w 12)))))) ^ 2)))) + (((6861 / 5000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-(w 2)) + ((-(w 3)) + 2 * (w 4)))) + (((-5) * (w 7) + (-(w 8))) + ((-4) * (w 10) + ((-3) * (w 11) + 8 * (w 12)))))) ^ 2) + ((3423 / 2000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + ((-2) * (w 5) + 8 * (w 6)))) + (((-2) * (w 7) + ((-3) * (w 8) + w 9)) + ((-2) * (w 10) + (4 * (w 11) + (-(w 12))))))) ^ 2) + (4879 / 640000000 : ℝ) * (w 0 * w 0))) + ((4707 / 320000000 : ℝ) * (w 0 * w 1) + ((5227 / 320000000 : ℝ) * (w 0 * w 2) + (5511 / 320000000 : ℝ) * (w 0 * w 3)))))))) + (((((((5563 / 320000000 : ℝ) * (w 0 * w 4) + (5679 / 320000000 : ℝ) * (w 0 * w 5)) + ((5399 / 320000000 : ℝ) * (w 0 * w 6) + ((1167 / 64000000 : ℝ) * (w 0 * w 7) + (199 / 12800000 : ℝ) * (w 0 * w 8)))) + (((5599 / 320000000 : ℝ) * (w 0 * w 9) + (5303 / 320000000 : ℝ) * (w 0 * w 10)) + ((5967 / 320000000 : ℝ) * (w 0 * w 11) + ((739 / 64000000 : ℝ) * (w 0 * w 12) + (4663 / 640000000 : ℝ) * (w 1 * w 1))))) + ((((5183 / 320000000 : ℝ) * (w 1 * w 2) + (5659 / 320000000 : ℝ) * (w 1 * w 3)) + ((5583 / 320000000 : ℝ) * (w 1 * w 4) + ((5347 / 320000000 : ℝ) * (w 1 * w 5) + (1071 / 64000000 : ℝ) * (w 1 * w 6)))) + (((5439 / 320000000 : ℝ) * (w 1 * w 7) + ((5347 / 320000000 : ℝ) * (w 1 * w 8) + (5651 / 320000000 : ℝ) * (w 1 * w 9))) + ((5419 / 320000000 : ℝ) * (w 1 * w 10) + ((6083 / 320000000 : ℝ) * (w 1 * w 11) + (3907 / 320000000 : ℝ) * (w 1 * w 12)))))) + (((((5191 / 640000000 : ℝ) * (w 2 * w 2) + (5091 / 320000000 : ℝ) * (w 2 * w 3)) + ((207 / 12800000 : ℝ) * (w 2 * w 4) + ((5099 / 320000000 : ℝ) * (w 2 * w 5) + (5363 / 320000000 : ℝ) * (w 2 * w 6)))) + (((4967 / 320000000 : ℝ) * (w 2 * w 7) + ((5323 / 320000000 : ℝ) * (w 2 * w 8) + (5307 / 320000000 : ℝ) * (w 2 * w 9))) + ((5107 / 320000000 : ℝ) * (w 2 * w 10) + ((5067 / 320000000 : ℝ) * (w 2 * w 11) + (5483 / 320000000 : ℝ) * (w 2 * w 12))))) + ((((947 / 128000000 : ℝ) * (w 3 * w 3) + (4883 / 320000000 : ℝ) * (w 3 * w 4)) + ((4487 / 320000000 : ℝ) * (w 3 * w 5) + ((1027 / 64000000 : ℝ) * (w 3 * w 6) + (4291 / 320000000 : ℝ) * (w 3 * w 7)))) + (((5799 / 320000000 : ℝ) * (w 3 * w 8) + ((4983 / 320000000 : ℝ) * (w 3 * w 9) + (5167 / 320000000 : ℝ) * (w 3 * w 10))) + ((4423 / 320000000 : ℝ) * (w 3 * w 11) + ((6951 / 320000000 : ℝ) * (w 3 * w 12) + (5031 / 640000000 : ℝ) * (w 4 * w 4))))))) + ((((((4859 / 320000000 : ℝ) * (w 4 * w 5) + (4931 / 320000000 : ℝ) * (w 4 * w 6)) + ((4951 / 320000000 : ℝ) * (w 4 * w 7) + ((1151 / 64000000 : ℝ) * (w 4 * w 8) + (5259 / 320000000 : ℝ) * (w 4 * w 9)))) + (((5411 / 320000000 : ℝ) * (w 4 * w 10) + ((4571 / 320000000 : ℝ) * (w 4 * w 11) + (5723 / 320000000 : ℝ) * (w 4 * w 12))) + ((4367 / 640000000 : ℝ) * (w 5 * w 5) + ((5271 / 320000000 : ℝ) * (w 5 * w 6) + (5099 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((1347 / 64000000 : ℝ) * (w 5 * w 8) + (1171 / 64000000 : ℝ) * (w 5 * w 9)) + ((5847 / 320000000 : ℝ) * (w 5 * w 10) + ((4431 / 320000000 : ℝ) * (w 5 * w 11) + (5039 / 320000000 : ℝ) * (w 5 * w 12)))) + (((1107 / 128000000 : ℝ) * (w 6 * w 6) + ((4691 / 320000000 : ℝ) * (w 6 * w 7) + (4439 / 320000000 : ℝ) * (w 6 * w 8))) + ((4807 / 320000000 : ℝ) * (w 6 * w 9) + ((4447 / 320000000 : ℝ) * (w 6 * w 10) + (4791 / 320000000 : ℝ) * (w 6 * w 11)))))) + (((((6711 / 320000000 : ℝ) * (w 6 * w 12) + (6599 / 640000000 : ℝ) * (w 7 * w 7)) + ((6347 / 320000000 : ℝ) * (w 7 * w 8) + ((1119 / 64000000 : ℝ) * (w 7 * w 9) + (6323 / 320000000 : ℝ) * (w 7 * w 10)))) + (((4619 / 320000000 : ℝ) * (w 7 * w 11) + ((3499 / 320000000 : ℝ) * (w 7 * w 12) + (2959 / 640000000 : ℝ) * (w 8 * w 8))) + ((3967 / 320000000 : ℝ) * (w 8 * w 9) + ((4823 / 320000000 : ℝ) * (w 8 * w 10) + (5903 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((4943 / 320000000 : ℝ) * (w 8 * w 12) + (4463 / 640000000 : ℝ) * (w 9 * w 9)) + ((4743 / 320000000 : ℝ) * (w 9 * w 10) + ((4863 / 320000000 : ℝ) * (w 9 * w 11) + (1203 / 64000000 : ℝ) * (w 9 * w 12)))) + (((5663 / 640000000 : ℝ) * (w 10 * w 10) + ((5271 / 320000000 : ℝ) * (w 10 * w 11) + (4279 / 320000000 : ℝ) * (w 10 * w 12))) + ((4111 / 640000000 : ℝ) * (w 11 * w 11) + ((6831 / 320000000 : ℝ) * (w 11 * w 12) + (1027 / 128000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h41)) (mul_nonneg (by norm_num) (mul_nonneg h3 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (mul_nonneg (by norm_num) (mul_nonneg h16 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h29)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h28)) (mul_nonneg (by norm_num) (mul_nonneg h26 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h43)) (mul_nonneg (by norm_num) (mul_nonneg h27 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h42)) square0))) (add_nonneg (add_nonneg square1 (add_nonneg square2 square3)) (add_nonneg square4 (add_nonneg square5 square6)))) (add_nonneg (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11))) (add_nonneg (add_nonneg square12 (add_nonneg square13 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70, take067_0, take067_1, take067_2, take067_3, take067_4, take067_5, take067_6, take067_7, take067_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take067_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take067_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take067_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take067_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take067_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take067_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take067_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take067_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take067_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell067
end E128Session82f0.QFull
