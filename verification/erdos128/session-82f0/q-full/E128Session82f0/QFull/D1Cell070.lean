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

def take070_0 (w : W) : W := fun i => match i.val with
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

def take070_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take070_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take070_3 (w : W) : W := fun i => match i.val with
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

def take070_4 (w : W) : W := fun i => match i.val with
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

def take070_5 (w : W) : W := fun i => match i.val with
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

def take070_6 (w : W) : W := fun i => match i.val with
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

def take070_7 (w : W) : W := fun i => match i.val with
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

def take070_8 (w : W) : W := fun i => match i.val with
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

def take070_9 (w : W) : W := fun i => match i.val with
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

def take070_10 (w : W) : W := fun i => match i.val with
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

def take070_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell070 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ (-(cut46 w)))
    (h37 : 0 ≤ (-(cut63 w)))
    (_h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ cut71 w)
    (h41 : 0 ≤ (-(cut72 w)))
    (h42 : 0 ≤ cut73 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f6 w)) + ((1 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * (f18 w))) + (((1 / 3 : ℝ) * ((-(cut63 w))) + (2 / 3 : ℝ) * (cut73 w)) + ((1 / 3 : ℝ) * (w 10) + (1 / 24 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap0 : ∀ i, 0 ≤ take070_0 w i ∧ take070_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take070_0 w) = mass w / 2 := by
    norm_num [mass, take070_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut71 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap1 : ∀ i, 0 ≤ take070_1 w i ∧ take070_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take070_1 w) = mass w / 2 := by
    norm_num [mass, take070_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut45 w + ((-(cut66 w)) + cut71 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut72 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap2 : ∀ i, 0 ≤ take070_2 w i ∧ take070_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take070_2 w) = mass w / 2 := by
    norm_num [mass, take070_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (((2 / 3 : ℝ) * (f6 w) + ((1 / 3 : ℝ) * (f11 w) + (1 / 3 : ℝ) * (f19 w))) + (((1 / 3 : ℝ) * ((-(cut0 w))) + (1 / 3 : ℝ) * (cut45 w)) + ((2 / 3 : ℝ) * ((-(cut66 w))) + (2 / 3 : ℝ) * (cut73 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap3 : ∀ i, 0 ≤ take070_3 w i ∧ take070_3 w i ≤ w i := by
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
  have mass3 : mass (take070_3 w) = mass w / 2 := by
    norm_num [mass, take070_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut73 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap4 : ∀ i, 0 ≤ take070_4 w i ∧ take070_4 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take070_4 w) = mass w / 2 := by
    norm_num [mass, take070_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut73 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi5 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((f2 w + f6 w) + (f14 w + f18 w)) + (((-(cut0 w)) + cut45 w) + ((-(cut46 w)) + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap5 : ∀ i, 0 ≤ take070_5 w i ∧ take070_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
  have mass5 : mass (take070_5 w) = mass w / 2 := by
    norm_num [mass, take070_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut73 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap6 : ∀ i, 0 ≤ take070_6 w i ∧ take070_6 w i ≤ w i := by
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
  have mass6 : mass (take070_6 w) = mass w / 2 := by
    norm_num [mass, take070_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f14 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap7 : ∀ i, 0 ≤ take070_7 w i ∧ take070_7 w i ≤ w i := by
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
  have mass7 : mass (take070_7 w) = mass w / 2 := by
    norm_num [mass, take070_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut66 w)) + (cut71 w + (-(cut72 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap8 : ∀ i, 0 ≤ take070_8 w i ∧ take070_8 w i ≤ w i := by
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
  have mass8 : mass (take070_8 w) = mass w / 2 := by
    norm_num [mass, take070_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut72 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f9 w) + (3 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * (f19 w)) + ((1 / 2 : ℝ) * ((-(cut66 w))) + (1 / 2 : ℝ) * (cut73 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap9 : ∀ i, 0 ≤ take070_9 w i ∧ take070_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take070_9 w) = mass w / 2 := by
    norm_num [mass, take070_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap10 : ∀ i, 0 ≤ take070_10 w i ∧ take070_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take070_10 w) = mass w / 2 := by
    norm_num [mass, take070_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have hi11 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut71 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73] ; ring
  have cap11 : ∀ i, 0 ≤ take070_11 w i ∧ take070_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take070_11 w) = mass w / 2 := by
    norm_num [mass, take070_11] ; ring
  have square0 : 0 ≤ (13039 / 10000000 : ℝ) * (((((2 * (w 1) + w 2) + (2 * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-3) * (w 6) + (w 7 + 8 * (w 8))) + ((-(w 9)) + (2 * (w 10) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (9813 / 5000000 : ℝ) * (((((w 1 + 2 * (w 3)) + ((-2) * (w 4) + (w 5 + (-2) * (w 6)))) + ((w 7 + 3 * (w 8)) + (3 * (w 10) + (w 11 + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1253 / 2500000 : ℝ) * (((((2 * (w 0) + (w 1 + w 2)) + ((-2) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((3 * (w 7) + (6 * (w 8) + 4 * (w 9))) + (8 * (w 10) + ((-(w 11)) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (4543 / 10000000 : ℝ) * (((((w 0 + w 1) + ((-4) * (w 2) + (8 * (w 4) + w 5))) + (((-3) * (w 6) + ((-4) * (w 7) + (-(w 8)))) + ((-(w 10)) + ((-2) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (7303 / 5000000 : ℝ) * (((((3 * (w 0) + (-3) * (w 1)) + ((-6) * (w 3) + (w 4 + (-3) * (w 5)))) + ((6 * (w 6) + ((-(w 8)) + 4 * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (23 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-4) * (w 3) + (-3) * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + 7 * (w 7))) + (7 * (w 8) + (2 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (67 / 400000 : ℝ) * (((((2 * (w 1) + ((-3) * (w 2) + 5 * (w 3))) + (5 * (w 4) + ((-2) * (w 5) + (-2) * (w 6)))) + (((-6) * (w 7) + (8 * (w 8) + 3 * (w 9))) + (6 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (4923 / 10000000 : ℝ) * (((((5 * (w 1) + ((-3) * (w 2) + 5 * (w 3))) + (4 * (w 4) + ((-(w 5)) + (-8) * (w 6)))) + (((-4) * (w 7) + (6 * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (2421 / 5000000 : ℝ) * (((((4 * (w 1) + (-2) * (w 2)) + (4 * (w 3) + (3 * (w 4) + (-(w 5))))) + (((-6) * (w 6) + ((-3) * (w 7) + 4 * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (13823 / 5000000 : ℝ) * (((((3 * (w 0) + (-3) * (w 3)) + (2 * (w 4) + ((-4) * (w 5) + w 6))) + ((2 * (w 7) + (6 * (w 8) + 3 * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (1121 / 5000000 : ℝ) * (((((6 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-6) * (w 3) + (2 * (w 4) + 3 * (w 5)))) + (((-4) * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((3 * (w 9) + 5 * (w 10)) + ((-5) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (1949 / 2000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + ((-(w 3)) + (3 * (w 4) + w 5))) + ((3 * (w 6) + ((-3) * (w 7) + (-4) * (w 8))) + (w 9 + ((-(w 10)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((440123 / 5000000 : ℝ) * (energy (take070_0 w)) + ((2809 / 2000000 : ℝ) * (energy (take070_1 w)) + (18271 / 156250 : ℝ) * (energy (take070_2 w)))) + ((499593 / 10000000 : ℝ) * (energy (take070_3 w)) + ((97239 / 5000000 : ℝ) * (energy (take070_4 w)) + (1071189 / 10000000 : ℝ) * (energy (take070_5 w))))) + (((173929 / 1250000 : ℝ) * (energy (take070_6 w)) + ((1701353 / 10000000 : ℝ) * (energy (take070_7 w)) + (112061 / 1000000 : ℝ) * (energy (take070_8 w)))) + ((1058767 / 10000000 : ℝ) * (energy (take070_9 w)) + ((842573 / 10000000 : ℝ) * (energy (take070_10 w)) + (5637 / 1000000 : ℝ) * (energy (take070_11 w)))))) := by
    calc
      0 ≤ ((((((((449203 / 5000000 : ℝ) * ((w 0) * ((-(cut66 w)))) + (2341507 / 10000000 : ℝ) * ((w 1) * (f2 w))) + ((254967 / 10000000 : ℝ) * ((w 1) * (f13 w)) + ((593071 / 5000000 : ℝ) * ((w 1) * (cut45 w)) + (66431 / 2000000 : ℝ) * ((w 2) * ((-(cut0 w))))))) + (((43759 / 1000000 : ℝ) * ((w 2) * ((-(cut46 w)))) + (1827867 / 10000000 : ℝ) * ((w 3) * ((-(cut66 w))))) + ((474107 / 10000000 : ℝ) * ((w 6) * (cut45 w)) + ((793461 / 10000000 : ℝ) * ((w 7) * (f2 w)) + (1668779 / 5000000 : ℝ) * ((w 9) * (f2 w)))))) + ((((4183407 / 10000000 : ℝ) * ((w 10) * (f10 w)) + (34353 / 2500000 : ℝ) * ((w 10) * (f18 w))) + ((7809 / 312500 : ℝ) * ((w 10) * (f20 w)) + ((448841 / 2000000 : ℝ) * ((f1 w) * (f2 w)) + (853911 / 5000000 : ℝ) * ((f2 w) * (f5 w))))) + (((353189 / 10000000 : ℝ) * ((f2 w) * (f10 w)) + ((573531 / 10000000 : ℝ) * ((f2 w) * (f12 w)) + (1021997 / 5000000 : ℝ) * ((f2 w) * (f17 w)))) + ((61059 / 2500000 : ℝ) * ((f2 w) * (f20 w)) + ((25161 / 2000000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (114133 / 10000000 : ℝ) * ((f2 w) * ((-(cut63 w))))))))) + (((((1738801 / 10000000 : ℝ) * ((f2 w) * ((-(cut72 w)))) + (2683009 / 10000000 : ℝ) * ((f4 w) * (f19 w))) + ((1516827 / 10000000 : ℝ) * ((f5 w) * (f10 w)) + ((40707 / 5000000 : ℝ) * ((f5 w) * ((-(cut46 w)))) + (1839433 / 10000000 : ℝ) * ((f5 w) * (cut71 w))))) + (((953501 / 5000000 : ℝ) * ((f6 w) * (f10 w)) + (248717 / 10000000 : ℝ) * ((f6 w) * (f19 w))) + ((14603 / 2000000 : ℝ) * ((f6 w) * (f20 w)) + ((471213 / 10000000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (27983 / 5000000 : ℝ) * ((f6 w) * ((-(cut46 w)))))))) + ((((1950569 / 5000000 : ℝ) * ((f6 w) * (cut73 w)) + (25801 / 2500000 : ℝ) * ((f10 w) * (f12 w))) + ((82923 / 1250000 : ℝ) * ((f10 w) * (f14 w)) + ((417827 / 1250000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (204421 / 1000000 : ℝ) * ((f10 w) * (cut45 w))))) + (((10311 / 250000 : ℝ) * ((f10 w) * ((-(cut63 w)))) + ((2241441 / 5000000 : ℝ) * ((f10 w) * ((-(cut66 w)))) + (406703 / 2000000 : ℝ) * ((f12 w) * (f15 w)))) + ((207233 / 1250000 : ℝ) * ((f12 w) * (f17 w)) + ((3093 / 100000 : ℝ) * ((f12 w) * (f20 w)) + (29159 / 250000 : ℝ) * ((f12 w) * ((-(cut66 w)))))))))) + ((((((929133 / 10000000 : ℝ) * ((f13 w) * (f15 w)) + (38277 / 10000000 : ℝ) * ((f13 w) * (f20 w))) + ((66657 / 10000000 : ℝ) * ((f13 w) * ((-(cut46 w)))) + ((186229 / 2000000 : ℝ) * ((f14 w) * ((-(cut46 w)))) + (60737 / 400000 : ℝ) * ((f15 w) * (f19 w))))) + (((2075567 / 10000000 : ℝ) * ((f15 w) * (cut73 w)) + (70833 / 312500 : ℝ) * ((f17 w) * (f19 w))) + ((26379 / 2000000 : ℝ) * ((f18 w) * (cut71 w)) + ((4112371 / 10000000 : ℝ) * ((f19 w) * (cut45 w)) + (583349 / 2500000 : ℝ) * ((f19 w) * ((-(cut63 w)))))))) + ((((189059 / 2500000 : ℝ) * ((f19 w) * ((-(cut66 w)))) + (17893 / 125000 : ℝ) * ((f19 w) * ((-(cut72 w))))) + ((308921 / 2000000 : ℝ) * ((f19 w) * (cut73 w)) + ((103433 / 1000000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (378573 / 5000000 : ℝ) * ((f20 w) * (cut45 w))))) + (((35783 / 5000000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + ((593881 / 5000000 : ℝ) * ((f20 w) * ((-(cut72 w)))) + (604663 / 10000000 : ℝ) * ((f20 w) * (cut73 w)))) + ((57721 / 2500000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((15987 / 312500 : ℝ) * (((-(cut0 w))) * (cut73 w)) + (208039 / 1250000 : ℝ) * ((cut45 w) * ((-(cut46 w))))))))) + (((((1999357 / 10000000 : ℝ) * ((cut45 w) * (cut71 w)) + (339099 / 2000000 : ℝ) * (((-(cut46 w))) * (cut73 w))) + ((23721 / 312500 : ℝ) * (((-(cut66 w))) * (cut73 w)) + ((75747 / 10000000 : ℝ) * ((cut71 w) * ((-(cut72 w)))) + (13039 / 10000000 : ℝ) * (((((2 * (w 1) + w 2) + (2 * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-3) * (w 6) + (w 7 + 8 * (w 8))) + ((-(w 9)) + (2 * (w 10) + (-4) * (w 12)))))) ^ 2)))) + (((9813 / 5000000 : ℝ) * (((((w 1 + 2 * (w 3)) + ((-2) * (w 4) + (w 5 + (-2) * (w 6)))) + ((w 7 + 3 * (w 8)) + (3 * (w 10) + (w 11 + (-4) * (w 12)))))) ^ 2) + ((1253 / 2500000 : ℝ) * (((((2 * (w 0) + (w 1 + w 2)) + ((-2) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((3 * (w 7) + (6 * (w 8) + 4 * (w 9))) + (8 * (w 10) + ((-(w 11)) + (-7) * (w 12)))))) ^ 2) + (4543 / 10000000 : ℝ) * (((((w 0 + w 1) + ((-4) * (w 2) + (8 * (w 4) + w 5))) + (((-3) * (w 6) + ((-4) * (w 7) + (-(w 8)))) + ((-(w 10)) + ((-2) * (w 11) + 4 * (w 12)))))) ^ 2))) + ((7303 / 5000000 : ℝ) * (((((3 * (w 0) + (-3) * (w 1)) + ((-6) * (w 3) + (w 4 + (-3) * (w 5)))) + ((6 * (w 6) + ((-(w 8)) + 4 * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) + ((23 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-4) * (w 3) + (-3) * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + 7 * (w 7))) + (7 * (w 8) + (2 * (w 11) + (-8) * (w 12)))))) ^ 2) + (67 / 400000 : ℝ) * (((((2 * (w 1) + ((-3) * (w 2) + 5 * (w 3))) + (5 * (w 4) + ((-2) * (w 5) + (-2) * (w 6)))) + (((-6) * (w 7) + (8 * (w 8) + 3 * (w 9))) + (6 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2))))) + ((((4923 / 10000000 : ℝ) * (((((5 * (w 1) + ((-3) * (w 2) + 5 * (w 3))) + (4 * (w 4) + ((-(w 5)) + (-8) * (w 6)))) + (((-4) * (w 7) + (6 * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) + (2421 / 5000000 : ℝ) * (((((4 * (w 1) + (-2) * (w 2)) + (4 * (w 3) + (3 * (w 4) + (-(w 5))))) + (((-6) * (w 6) + ((-3) * (w 7) + 4 * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2)) + ((13823 / 5000000 : ℝ) * (((((3 * (w 0) + (-3) * (w 3)) + (2 * (w 4) + ((-4) * (w 5) + w 6))) + ((2 * (w 7) + (6 * (w 8) + 3 * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) + ((1121 / 5000000 : ℝ) * (((((6 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-6) * (w 3) + (2 * (w 4) + 3 * (w 5)))) + (((-4) * (w 6) + (3 * (w 7) + (-2) * (w 8))) + ((3 * (w 9) + 5 * (w 10)) + ((-5) * (w 11) + (-3) * (w 12)))))) ^ 2) + (1949 / 2000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + ((-(w 3)) + (3 * (w 4) + w 5))) + ((3 * (w 6) + ((-3) * (w 7) + (-4) * (w 8))) + (w 9 + ((-(w 10)) + 2 * (w 12)))))) ^ 2)))) + (((4031 / 640000000 : ℝ) * (w 0 * w 0) + ((3587 / 320000000 : ℝ) * (w 0 * w 1) + (3207 / 320000000 : ℝ) * (w 0 * w 2))) + ((107 / 12800000 : ℝ) * (w 0 * w 3) + ((723 / 64000000 : ℝ) * (w 0 * w 4) + (3759 / 320000000 : ℝ) * (w 0 * w 5)))))))) + (((((((2923 / 320000000 : ℝ) * (w 0 * w 6) + (3719 / 320000000 : ℝ) * (w 0 * w 7)) + ((3031 / 320000000 : ℝ) * (w 0 * w 8) + ((723 / 64000000 : ℝ) * (w 0 * w 9) + (3647 / 320000000 : ℝ) * (w 0 * w 10)))) + (((2819 / 320000000 : ℝ) * (w 0 * w 11) + (127 / 12800000 : ℝ) * (w 0 * w 12)) + ((3911 / 640000000 : ℝ) * (w 1 * w 1) + ((3051 / 320000000 : ℝ) * (w 1 * w 2) + (3703 / 320000000 : ℝ) * (w 1 * w 3))))) + ((((3811 / 320000000 : ℝ) * (w 1 * w 4) + (139 / 12800000 : ℝ) * (w 1 * w 5)) + ((483 / 64000000 : ℝ) * (w 1 * w 6) + ((623 / 64000000 : ℝ) * (w 1 * w 7) + (799 / 64000000 : ℝ) * (w 1 * w 8)))) + (((3267 / 320000000 : ℝ) * (w 1 * w 9) + ((3267 / 320000000 : ℝ) * (w 1 * w 10) + (2887 / 320000000 : ℝ) * (w 1 * w 11))) + ((3467 / 320000000 : ℝ) * (w 1 * w 12) + ((643 / 128000000 : ℝ) * (w 2 * w 2) + (671 / 64000000 : ℝ) * (w 2 * w 3)))))) + (((((3911 / 320000000 : ℝ) * (w 2 * w 4) + (3479 / 320000000 : ℝ) * (w 2 * w 5)) + ((3667 / 320000000 : ℝ) * (w 2 * w 6) + ((3023 / 320000000 : ℝ) * (w 2 * w 7) + (2879 / 320000000 : ℝ) * (w 2 * w 8)))) + (((3303 / 320000000 : ℝ) * (w 2 * w 9) + (3143 / 320000000 : ℝ) * (w 2 * w 10)) + ((3563 / 320000000 : ℝ) * (w 2 * w 11) + ((3759 / 320000000 : ℝ) * (w 2 * w 12) + (4519 / 640000000 : ℝ) * (w 3 * w 3))))) + ((((3059 / 320000000 : ℝ) * (w 3 * w 4) + (2819 / 320000000 : ℝ) * (w 3 * w 5)) + ((2943 / 320000000 : ℝ) * (w 3 * w 6) + ((639 / 64000000 : ℝ) * (w 3 * w 7) + (4939 / 320000000 : ℝ) * (w 3 * w 8)))) + (((2899 / 320000000 : ℝ) * (w 3 * w 9) + ((3027 / 320000000 : ℝ) * (w 3 * w 10) + (747 / 64000000 : ℝ) * (w 3 * w 11))) + ((3259 / 320000000 : ℝ) * (w 3 * w 12) + ((2047 / 640000000 : ℝ) * (w 4 * w 4) + (2831 / 320000000 : ℝ) * (w 4 * w 5))))))) + ((((((3051 / 320000000 : ℝ) * (w 4 * w 6) + (923 / 64000000 : ℝ) * (w 4 * w 7)) + ((4567 / 320000000 : ℝ) * (w 4 * w 8) + ((3551 / 320000000 : ℝ) * (w 4 * w 9) + (3839 / 320000000 : ℝ) * (w 4 * w 10)))) + (((3107 / 320000000 : ℝ) * (w 4 * w 11) + (2279 / 320000000 : ℝ) * (w 4 * w 12)) + ((3487 / 640000000 : ℝ) * (w 5 * w 5) + ((3291 / 320000000 : ℝ) * (w 5 * w 6) + (4087 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((3591 / 320000000 : ℝ) * (w 5 * w 8) + (3823 / 320000000 : ℝ) * (w 5 * w 9)) + ((4431 / 320000000 : ℝ) * (w 5 * w 10) + ((3251 / 320000000 : ℝ) * (w 5 * w 11) + (2327 / 320000000 : ℝ) * (w 5 * w 12)))) + (((4887 / 640000000 : ℝ) * (w 6 * w 6) + ((3379 / 320000000 : ℝ) * (w 6 * w 7) + (391 / 64000000 : ℝ) * (w 6 * w 8))) + ((3403 / 320000000 : ℝ) * (w 6 * w 9) + ((591 / 64000000 : ℝ) * (w 6 * w 10) + (4207 / 320000000 : ℝ) * (w 6 * w 11)))))) + (((((759 / 64000000 : ℝ) * (w 6 * w 12) + (2319 / 640000000 : ℝ) * (w 7 * w 7)) + ((1663 / 320000000 : ℝ) * (w 7 * w 8) + ((3559 / 320000000 : ℝ) * (w 7 * w 9) + (3303 / 320000000 : ℝ) * (w 7 * w 10)))) + (((623 / 64000000 : ℝ) * (w 7 * w 11) + ((867 / 64000000 : ℝ) * (w 7 * w 12) + (27 / 5120000 : ℝ) * (w 8 * w 8))) + ((2487 / 320000000 : ℝ) * (w 8 * w 9) + ((1847 / 320000000 : ℝ) * (w 8 * w 10) + (2971 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((5279 / 320000000 : ℝ) * (w 8 * w 12) + (627 / 128000000 : ℝ) * (w 9 * w 9)) + ((563 / 64000000 : ℝ) * (w 9 * w 10) + ((647 / 64000000 : ℝ) * (w 9 * w 11) + (763 / 64000000 : ℝ) * (w 9 * w 12)))) + (((2239 / 640000000 : ℝ) * (w 10 * w 10) + ((3299 / 320000000 : ℝ) * (w 10 * w 11) + (4231 / 320000000 : ℝ) * (w 10 * w 12))) + ((4103 / 640000000 : ℝ) * (w 11 * w 11) + ((3499 / 320000000 : ℝ) * (w 11 * w 12) + (387 / 128000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (mul_nonneg (by norm_num) (mul_nonneg h2 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (mul_nonneg (by norm_num) (mul_nonneg h9 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h10 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h28)) (mul_nonneg (by norm_num) (mul_nonneg h26 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (mul_nonneg (by norm_num) (mul_nonneg h35 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h36 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) square0))) (add_nonneg (add_nonneg square1 (add_nonneg square2 square3)) (add_nonneg square4 (add_nonneg square5 square6)))) (add_nonneg (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, take070_0, take070_1, take070_2, take070_3, take070_4, take070_5, take070_6, take070_7, take070_8, take070_9, take070_10, take070_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take070_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take070_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take070_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take070_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take070_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take070_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take070_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take070_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take070_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take070_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take070_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take070_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell070
end E128Session82f0.QFull
