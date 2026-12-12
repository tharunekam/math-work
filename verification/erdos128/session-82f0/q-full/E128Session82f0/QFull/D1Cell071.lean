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

def take071_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))

def take071_1 (w : W) : W := fun i => match i.val with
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

def take071_2 (w : W) : W := fun i => match i.val with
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

def take071_3 (w : W) : W := fun i => match i.val with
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

def take071_4 (w : W) : W := fun i => match i.val with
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

def take071_5 (w : W) : W := fun i => match i.val with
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

def take071_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take071_7 (w : W) : W := fun i => match i.val with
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

def take071_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell071 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ cut71 w)
    (h41 : 0 ≤ (-(cut72 w)))
    (h42 : 0 ≤ (-(cut73 w)))
    (h43 : 0 ≤ cut74 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut74 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap0 : ∀ i, 0 ≤ take071_0 w i ∧ take071_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass0 : mass (take071_0 w) = mass w / 2 := by
    norm_num [mass, take071_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap1 : ∀ i, 0 ≤ take071_1 w i ∧ take071_1 w i ≤ w i := by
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
  have mass1 : mass (take071_1 w) = mass w / 2 := by
    norm_num [mass, take071_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (cut45 w + ((-(cut63 w)) + cut65 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap2 : ∀ i, 0 ≤ take071_2 w i ∧ take071_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take071_2 w) = mass w / 2 := by
    norm_num [mass, take071_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap3 : ∀ i, 0 ≤ take071_3 w i ∧ take071_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take071_3 w) = mass w / 2 := by
    norm_num [mass, take071_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut73 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap4 : ∀ i, 0 ≤ take071_4 w i ∧ take071_4 w i ≤ w i := by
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
  have mass4 : mass (take071_4 w) = mass w / 2 := by
    norm_num [mass, take071_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap5 : ∀ i, 0 ≤ take071_5 w i ∧ take071_5 w i ≤ w i := by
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
  have mass5 : mass (take071_5 w) = mass w / 2 := by
    norm_num [mass, take071_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f17 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut74 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap6 : ∀ i, 0 ≤ take071_6 w i ∧ take071_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take071_6 w) = mass w / 2 := by
    norm_num [mass, take071_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut72 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * (cut65 w) + (1 / 2 : ℝ) * (cut74 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap7 : ∀ i, 0 ≤ take071_7 w i ∧ take071_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take071_7 w) = mass w / 2 := by
    norm_num [mass, take071_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (f5 w + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * (cut45 w) + (1 / 2 : ℝ) * (cut71 w)) + ((1 / 2 : ℝ) * ((-(cut73 w))) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap8 : ∀ i, 0 ≤ take071_8 w i ∧ take071_8 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take071_8 w) = mass w / 2 := by
    norm_num [mass, take071_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1333 / 10000 : ℝ) * (energy (take071_0 w)) + (201 / 1250 : ℝ) * (energy (take071_1 w))) + ((88 / 625 : ℝ) * (energy (take071_2 w)) + (19 / 80 : ℝ) * (energy (take071_3 w)))) + (((23 / 500 : ℝ) * (energy (take071_4 w)) + (59 / 2000 : ℝ) * (energy (take071_5 w))) + ((581 / 5000 : ℝ) * (energy (take071_6 w)) + ((1043 / 10000 : ℝ) * (energy (take071_7 w)) + (79 / 2500 : ℝ) * (energy (take071_8 w)))))) := by
    calc
      0 ≤ ((((((((251 / 2500 : ℝ) * ((w 0) * (f17 w)) + (797 / 10000 : ℝ) * ((w 0) * ((-(cut0 w))))) + ((9 / 500 : ℝ) * ((w 0) * ((-(cut66 w)))) + ((87 / 200 : ℝ) * ((w 3) * (cut45 w)) + (79 / 1000 : ℝ) * ((w 10) * (f9 w))))) + (((289 / 5000 : ℝ) * ((w 10) * (f13 w)) + (2053 / 10000 : ℝ) * ((w 10) * (cut45 w))) + ((179 / 1000 : ℝ) * ((w 10) * ((-(cut46 w)))) + ((1363 / 5000 : ℝ) * ((f0 w) * (f2 w)) + (109 / 5000 : ℝ) * ((f1 w) * (f14 w)))))) + ((((199 / 5000 : ℝ) * ((f1 w) * (f20 w)) + (339 / 5000 : ℝ) * ((f2 w) * (f5 w))) + ((307 / 10000 : ℝ) * ((f2 w) * (f9 w)) + ((4297 / 10000 : ℝ) * ((f2 w) * (f14 w)) + (2341 / 5000 : ℝ) * ((f2 w) * (f16 w))))) + (((1037 / 10000 : ℝ) * ((f2 w) * (f18 w)) + ((13 / 625 : ℝ) * ((f2 w) * (f19 w)) + (201 / 1250 : ℝ) * ((f2 w) * (f20 w)))) + ((2981 / 10000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((483 / 2500 : ℝ) * ((f2 w) * (cut45 w)) + (1723 / 10000 : ℝ) * ((f2 w) * ((-(cut66 w))))))))) + (((((951 / 10000 : ℝ) * ((f3 w) * (cut74 w)) + (699 / 10000 : ℝ) * ((f4 w) * (cut74 w))) + ((69 / 5000 : ℝ) * ((f5 w) * (f5 w)) + ((21 / 1250 : ℝ) * ((f5 w) * (f18 w)) + (259 / 2500 : ℝ) * ((f5 w) * ((-(cut66 w))))))) + (((1771 / 10000 : ℝ) * ((f6 w) * (f6 w)) + (297 / 10000 : ℝ) * ((f6 w) * (f9 w))) + ((1617 / 10000 : ℝ) * ((f6 w) * (f16 w)) + ((357 / 10000 : ℝ) * ((f6 w) * (f20 w)) + (19 / 10000 : ℝ) * ((f6 w) * (cut45 w)))))) + ((((81 / 1250 : ℝ) * ((f6 w) * (cut74 w)) + (797 / 10000 : ℝ) * ((f7 w) * (f13 w))) + ((2467 / 10000 : ℝ) * ((f7 w) * (f19 w)) + ((261 / 2000 : ℝ) * ((f7 w) * ((-(cut0 w)))) + (239 / 1000 : ℝ) * ((f7 w) * (cut45 w))))) + (((607 / 2500 : ℝ) * ((f7 w) * ((-(cut73 w)))) + ((39 / 250 : ℝ) * ((f10 w) * (f17 w)) + (261 / 1250 : ℝ) * ((f10 w) * ((-(cut66 w)))))) + ((69 / 1000 : ℝ) * ((f12 w) * (f12 w)) + ((581 / 2000 : ℝ) * ((f12 w) * (f18 w)) + (77 / 1250 : ℝ) * ((f13 w) * (f17 w)))))))) + ((((((199 / 5000 : ℝ) * ((f13 w) * (cut74 w)) + (341 / 5000 : ℝ) * ((f14 w) * (f17 w))) + ((1559 / 10000 : ℝ) * ((f14 w) * (f19 w)) + ((63 / 400 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (81 / 5000 : ℝ) * ((f14 w) * (cut45 w))))) + (((77 / 5000 : ℝ) * ((f14 w) * ((-(cut46 w)))) + (759 / 5000 : ℝ) * ((f14 w) * ((-(cut66 w))))) + ((19 / 1000 : ℝ) * ((f14 w) * ((-(cut73 w)))) + ((521 / 5000 : ℝ) * ((f15 w) * (f18 w)) + (199 / 5000 : ℝ) * ((f15 w) * (cut45 w)))))) + ((((9 / 500 : ℝ) * ((f15 w) * ((-(cut72 w)))) + (2379 / 5000 : ℝ) * ((f16 w) * (f19 w))) + ((1107 / 10000 : ℝ) * ((f16 w) * (cut45 w)) + ((2211 / 10000 : ℝ) * ((f16 w) * ((-(cut73 w)))) + (1 / 1000 : ℝ) * ((f17 w) * (f17 w))))) + (((473 / 10000 : ℝ) * ((f17 w) * (f19 w)) + ((461 / 10000 : ℝ) * ((f17 w) * ((-(cut0 w)))) + (101 / 5000 : ℝ) * ((f17 w) * ((-(cut73 w)))))) + ((227 / 2500 : ℝ) * ((f18 w) * (f19 w)) + ((7 / 500 : ℝ) * ((f19 w) * (f19 w)) + (533 / 5000 : ℝ) * ((f19 w) * (f20 w))))))) + (((((32 / 625 : ℝ) * ((f19 w) * (cut45 w)) + (349 / 10000 : ℝ) * ((f20 w) * (f20 w))) + ((23 / 625 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((2201 / 10000 : ℝ) * ((f20 w) * (cut45 w)) + (1777 / 10000 : ℝ) * ((f20 w) * ((-(cut46 w))))))) + (((31 / 400 : ℝ) * ((f20 w) * ((-(cut66 w)))) + (217 / 2500 : ℝ) * ((f20 w) * ((-(cut72 w))))) + ((867 / 10000 : ℝ) * ((cut45 w) * (cut71 w)) + ((737 / 2500 : ℝ) * ((cut45 w) * (cut74 w)) + (77 / 500 : ℝ) * (((-(cut46 w))) * (cut74 w)))))) + ((((89 / 10000 : ℝ) * (((-(cut63 w))) * ((-(cut73 w)))) + (283 / 2000 : ℝ) * ((cut65 w) * (cut74 w))) + ((1363 / 10000 : ℝ) * (((-(cut66 w))) * ((-(cut66 w)))) + ((223 / 1250 : ℝ) * (((-(cut66 w))) * (cut74 w)) + (23 / 125 : ℝ) * (((-(cut72 w))) * (cut74 w))))) + (((533 / 640000 : ℝ) * (w 0 * w 0) + ((529 / 320000 : ℝ) * (w 0 * w 1) + (473 / 320000 : ℝ) * (w 0 * w 2))) + ((473 / 320000 : ℝ) * (w 0 * w 3) + ((453 / 320000 : ℝ) * (w 0 * w 4) + (481 / 320000 : ℝ) * (w 0 * w 5)))))))) + (((((((477 / 320000 : ℝ) * (w 0 * w 6) + (417 / 320000 : ℝ) * (w 0 * w 7)) + ((93 / 64000 : ℝ) * (w 0 * w 8) + ((469 / 320000 : ℝ) * (w 0 * w 9) + (421 / 320000 : ℝ) * (w 0 * w 10)))) + (((469 / 320000 : ℝ) * (w 0 * w 11) + (101 / 64000 : ℝ) * (w 0 * w 12)) + ((21 / 25600 : ℝ) * (w 1 * w 1) + ((469 / 320000 : ℝ) * (w 1 * w 2) + (469 / 320000 : ℝ) * (w 1 * w 3))))) + ((((449 / 320000 : ℝ) * (w 1 * w 4) + (477 / 320000 : ℝ) * (w 1 * w 5)) + ((441 / 320000 : ℝ) * (w 1 * w 6) + ((413 / 320000 : ℝ) * (w 1 * w 7) + (461 / 320000 : ℝ) * (w 1 * w 8)))) + (((93 / 64000 : ℝ) * (w 1 * w 9) + ((417 / 320000 : ℝ) * (w 1 * w 10) + (93 / 64000 : ℝ) * (w 1 * w 11))) + ((533 / 320000 : ℝ) * (w 1 * w 12) + ((477 / 640000 : ℝ) * (w 2 * w 2) + (477 / 320000 : ℝ) * (w 2 * w 3)))))) + (((((489 / 320000 : ℝ) * (w 2 * w 4) + (517 / 320000 : ℝ) * (w 2 * w 5)) + ((481 / 320000 : ℝ) * (w 2 * w 6) + ((453 / 320000 : ℝ) * (w 2 * w 7) + (437 / 320000 : ℝ) * (w 2 * w 8)))) + (((473 / 320000 : ℝ) * (w 2 * w 9) + (457 / 320000 : ℝ) * (w 2 * w 10)) + ((473 / 320000 : ℝ) * (w 2 * w 11) + ((509 / 320000 : ℝ) * (w 2 * w 12) + (413 / 640000 : ℝ) * (w 3 * w 3))))) + ((((457 / 320000 : ℝ) * (w 3 * w 4) + (453 / 320000 : ℝ) * (w 3 * w 5)) + ((109 / 64000 : ℝ) * (w 3 * w 6) + ((549 / 320000 : ℝ) * (w 3 * w 7) + (501 / 320000 : ℝ) * (w 3 * w 8)))) + (((101 / 64000 : ℝ) * (w 3 * w 9) + ((17 / 12800 : ℝ) * (w 3 * w 10) + (101 / 64000 : ℝ) * (w 3 * w 11))) + ((413 / 320000 : ℝ) * (w 3 * w 12) + ((437 / 640000 : ℝ) * (w 4 * w 4) + (433 / 320000 : ℝ) * (w 4 * w 5))))))) + ((((((493 / 320000 : ℝ) * (w 4 * w 6) + (529 / 320000 : ℝ) * (w 4 * w 7)) + ((481 / 320000 : ℝ) * (w 4 * w 8) + ((517 / 320000 : ℝ) * (w 4 * w 9) + (501 / 320000 : ℝ) * (w 4 * w 10)))) + (((549 / 320000 : ℝ) * (w 4 * w 11) + (17 / 12800 : ℝ) * (w 4 * w 12)) + ((429 / 640000 : ℝ) * (w 5 * w 5) + ((489 / 320000 : ℝ) * (w 5 * w 6) + (21 / 12800 : ℝ) * (w 5 * w 7))))) + ((((509 / 320000 : ℝ) * (w 5 * w 8) + (513 / 320000 : ℝ) * (w 5 * w 9)) + ((529 / 320000 : ℝ) * (w 5 * w 10) + ((513 / 320000 : ℝ) * (w 5 * w 11) + (421 / 320000 : ℝ) * (w 5 * w 12)))) + (((421 / 640000 : ℝ) * (w 6 * w 6) + ((457 / 320000 : ℝ) * (w 6 * w 7) + (101 / 64000 : ℝ) * (w 6 * w 8))) + ((477 / 320000 : ℝ) * (w 6 * w 9) + ((557 / 320000 : ℝ) * (w 6 * w 10) + (477 / 320000 : ℝ) * (w 6 * w 11)))))) + (((((481 / 320000 : ℝ) * (w 6 * w 12) + (493 / 640000 : ℝ) * (w 7 * w 7)) + ((89 / 64000 : ℝ) * (w 7 * w 8) + ((449 / 320000 : ℝ) * (w 7 * w 9) + (593 / 320000 : ℝ) * (w 7 * w 10)))) + (((449 / 320000 : ℝ) * (w 7 * w 11) + ((517 / 320000 : ℝ) * (w 7 * w 12) + (461 / 640000 : ℝ) * (w 8 * w 8))) + ((93 / 64000 : ℝ) * (w 8 * w 9) + ((481 / 320000 : ℝ) * (w 8 * w 10) + (497 / 320000 : ℝ) * (w 8 * w 11))))) + ((((501 / 320000 : ℝ) * (w 8 * w 12) + (469 / 640000 : ℝ) * (w 9 * w 9)) + ((97 / 64000 : ℝ) * (w 9 * w 10) + ((437 / 320000 : ℝ) * (w 9 * w 11) + (101 / 64000 : ℝ) * (w 9 * w 12)))) + (((31157 / 640000 : ℝ) * (w 10 * w 10) + ((453 / 320000 : ℝ) * (w 10 * w 11) + (17 / 12800 : ℝ) * (w 10 * w 12))) + ((469 / 640000 : ℝ) * (w 11 * w 11) + ((473 / 320000 : ℝ) * (w 11 * w 12) + (413 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h30)) (mul_nonneg (by norm_num) (mul_nonneg h0 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (mul_nonneg (by norm_num) (mul_nonneg h10 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h26)) (mul_nonneg (by norm_num) (mul_nonneg h10 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h43)) (mul_nonneg (by norm_num) (mul_nonneg h17 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (mul_nonneg (by norm_num) (mul_nonneg h18 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h43)) (mul_nonneg (by norm_num) (mul_nonneg h27 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (mul_nonneg (by norm_num) (mul_nonneg h27 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h42)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h30 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (mul_nonneg (by norm_num) (mul_nonneg h36 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h42)) (mul_nonneg (by norm_num) (mul_nonneg h38 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h43)) (mul_nonneg (by norm_num) (mul_nonneg h41 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74, take071_0, take071_1, take071_2, take071_3, take071_4, take071_5, take071_6, take071_7, take071_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take071_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take071_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take071_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take071_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take071_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take071_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take071_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take071_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take071_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell071
end E128Session82f0.QFull
