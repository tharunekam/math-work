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

def take072_0 (w : W) : W := fun i => match i.val with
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

def take072_1 (w : W) : W := fun i => match i.val with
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

def take072_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take072_3 (w : W) : W := fun i => match i.val with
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

def take072_4 (w : W) : W := fun i => match i.val with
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

def take072_5 (w : W) : W := fun i => match i.val with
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

def take072_6 (w : W) : W := fun i => match i.val with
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

def take072_7 (w : W) : W := fun i => match i.val with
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

def take072_8 (w : W) : W := fun i => match i.val with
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

def take072_9 (w : W) : W := fun i => match i.val with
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

def take072_10 (w : W) : W := fun i => match i.val with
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

def take072_11 (w : W) : W := fun i => match i.val with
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

def take072_12 (w : W) : W := fun i => match i.val with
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

def take072_13 (w : W) : W := fun i => match i.val with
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

def take072_14 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take072_15 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

def take072_16 (w : W) : W := fun i => match i.val with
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

theorem cell072 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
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
    (h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ cut71 w)
    (h41 : 0 ≤ (-(cut72 w)))
    (h42 : 0 ≤ (-(cut73 w)))
    (h43 : 0 ≤ (-(cut74 w))) : Good w := by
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
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap0 : ∀ i, 0 ≤ take072_0 w i ∧ take072_0 w i ≤ w i := by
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
  have mass0 : mass (take072_0 w) = mass w / 2 := by
    norm_num [mass, take072_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (cut45 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap1 : ∀ i, 0 ≤ take072_1 w i ∧ take072_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take072_1 w) = mass w / 2 := by
    norm_num [mass, take072_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ ((-(cut46 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut74 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap2 : ∀ i, 0 ≤ take072_2 w i ∧ take072_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take072_2 w) = mass w / 2 := by
    norm_num [mass, take072_2] ; ring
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
  have cap3 : ∀ i, 0 ≤ take072_3 w i ∧ take072_3 w i ≤ w i := by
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
  have mass3 : mass (take072_3 w) = mass w / 2 := by
    norm_num [mass, take072_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut45 w + ((-(cut66 w)) + cut71 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut72 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap4 : ∀ i, 0 ≤ take072_4 w i ∧ take072_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take072_4 w) = mass w / 2 := by
    norm_num [mass, take072_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut72 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap5 : ∀ i, 0 ≤ take072_5 w i ∧ take072_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take072_5 w) = mass w / 2 := by
    norm_num [mass, take072_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut73 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap6 : ∀ i, 0 ≤ take072_6 w i ∧ take072_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take072_6 w) = mass w / 2 := by
    norm_num [mass, take072_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi7 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap7 : ∀ i, 0 ≤ take072_7 w i ∧ take072_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
  have mass7 : mass (take072_7 w) = mass w / 2 := by
    norm_num [mass, take072_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap8 : ∀ i, 0 ≤ take072_8 w i ∧ take072_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take072_8 w) = mass w / 2 := by
    norm_num [mass, take072_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f14 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap9 : ∀ i, 0 ≤ take072_9 w i ∧ take072_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take072_9 w) = mass w / 2 := by
    norm_num [mass, take072_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut73 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap10 : ∀ i, 0 ≤ take072_10 w i ∧ take072_10 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take072_10 w) = mass w / 2 := by
    norm_num [mass, take072_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap11 : ∀ i, 0 ≤ take072_11 w i ∧ take072_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take072_11 w) = mass w / 2 := by
    norm_num [mass, take072_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut72 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut45 w + ((-(cut66 w)) + cut71 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap12 : ∀ i, 0 ≤ take072_12 w i ∧ take072_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take072_12 w) = mass w / 2 := by
    norm_num [mass, take072_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut74 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi13 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut45 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap13 : ∀ i, 0 ≤ take072_13 w i ∧ take072_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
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
  have mass13 : mass (take072_13 w) = mass w / 2 := by
    norm_num [mass, take072_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut74 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi14 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut46 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap14 : ∀ i, 0 ≤ take072_14 w i ∧ take072_14 w i ≤ w i := by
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
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take072_14 w) = mass w / 2 := by
    norm_num [mass, take072_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut66 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi15 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (((-(cut0 w)) + cut45 w) + ((-(cut74 w)) + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap15 : ∀ i, 0 ≤ take072_15 w i ∧ take072_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
    · exact ⟨hw _, le_rfl⟩
  have mass15 : mass (take072_15 w) = mass w / 2 := by
    norm_num [mass, take072_15] ; ring
  have lo16 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have hi16 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74] ; ring
  have cap16 : ∀ i, 0 ≤ take072_16 w i ∧ take072_16 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo16, sub_nonneg.mp hi16⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass16 : mass (take072_16 w) = mass w / 2 := by
    norm_num [mass, take072_16] ; ring
  have square0 : 0 ≤ (2479 / 2000000 : ℝ) * (((((3 * (w 1) + ((-2) * (w 2) + w 3)) + (3 * (w 4) + (3 * (w 5) + (-3) * (w 6)))) + (((-4) * (w 7) + ((-3) * (w 8) + w 9)) + ((-2) * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (9 / 80000 : ℝ) * (((((3 * (w 1) + (-2) * (w 2)) + (3 * (w 3) + ((-4) * (w 4) + 3 * (w 5)))) + (((-6) * (w 6) + (6 * (w 8) + 5 * (w 9))) + (4 * (w 10) + ((-2) * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (643 / 10000000 : ℝ) * (((((2 * (w 1) + (-4) * (w 3)) + ((-8) * (w 4) + (-2) * (w 5))) + ((4 * (w 6) + 8 * (w 7)) + (5 * (w 9) + (2 * (w 10) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (7717 / 10000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + w 2)) + ((-3) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((w 6 + (2 * (w 7) + 4 * (w 8))) + ((2 * (w 9) + 2 * (w 10)) + ((-2) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (31929 / 10000000 : ℝ) * (((((3 * (w 1) + w 3) + ((-(w 4)) + (-(w 5)))) + (((-6) * (w 6) + (-2) * (w 7)) + (3 * (w 8) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (6809 / 10000000 : ℝ) * (((((7 * (w 0) + (3 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-(w 6)) + ((-5) * (w 7) + 2 * (w 8))) + ((7 * (w 9) + (-(w 10))) + ((-8) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (8613 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + w 2)) + ((-7) * (w 3) + ((-2) * (w 4) + w 5))) + ((8 * (w 6) + (3 * (w 7) + (-(w 8)))) + ((5 * (w 9) + w 10) + (2 * (w 11) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (22451 / 10000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (w 4 + w 5))) + ((3 * (w 6) + (w 7 + (-3) * (w 8))) + (((-2) * (w 9) + (-(w 10))) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (16527 / 10000000 : ℝ) * (((((2 * (w 0) + 3 * (w 1)) + (w 5 + ((-4) * (w 6) + w 7))) + (((-3) * (w 8) + (-(w 9))) + (w 10 + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (10867 / 10000000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + (-(w 2)))) + ((-5) * (w 3) + ((-5) * (w 5) + 2 * (w 6)))) + ((w 7 + (6 * (w 8) + 4 * (w 9))) + ((-4) * (w 10) + (3 * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (13217 / 10000000 : ℝ) * (((((4 * (w 0) + 2 * (w 2)) + ((-2) * (w 3) + (4 * (w 4) + (-3) * (w 5)))) + ((2 * (w 6) + ((-4) * (w 7) + (-4) * (w 8))) + ((-3) * (w 10) + ((-5) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (1143 / 2000000 : ℝ) * (((((4 * (w 0) + (5 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-(w 4)) + (-6) * (w 5)))) + (((-8) * (w 6) + ((-2) * (w 7) + 7 * (w 8))) + ((4 * (w 9) + 6 * (w 10)) + ((-5) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((164247 / 2000000 : ℝ) * (energy (take072_0 w)) + (549 / 125000 : ℝ) * (energy (take072_1 w))) + ((95143 / 2000000 : ℝ) * (energy (take072_2 w)) + (500537 / 10000000 : ℝ) * (energy (take072_3 w)))) + (((718479 / 10000000 : ℝ) * (energy (take072_4 w)) + (153141 / 2500000 : ℝ) * (energy (take072_5 w))) + ((8969 / 156250 : ℝ) * (energy (take072_6 w)) + (527373 / 10000000 : ℝ) * (energy (take072_7 w))))) + ((((209953 / 2500000 : ℝ) * (energy (take072_8 w)) + (285719 / 2500000 : ℝ) * (energy (take072_9 w))) + ((496551 / 10000000 : ℝ) * (energy (take072_10 w)) + (1977 / 50000 : ℝ) * (energy (take072_11 w)))) + (((689579 / 10000000 : ℝ) * (energy (take072_12 w)) + (16217 / 156250 : ℝ) * (energy (take072_13 w))) + ((131717 / 10000000 : ℝ) * (energy (take072_14 w)) + ((19549 / 2500000 : ℝ) * (energy (take072_15 w)) + (457071 / 5000000 : ℝ) * (energy (take072_16 w))))))) := by
    calc
      0 ≤ ((((((((10167 / 1000000 : ℝ) * ((w 0) * (f8 w)) + (97277 / 5000000 : ℝ) * ((w 0) * (f15 w))) + ((15799 / 5000000 : ℝ) * ((w 0) * ((-(cut66 w)))) + ((322051 / 10000000 : ℝ) * ((w 0) * ((-(cut73 w)))) + (20001 / 156250 : ℝ) * ((w 3) * (f2 w))))) + (((725939 / 5000000 : ℝ) * ((w 3) * (f8 w)) + (199019 / 10000000 : ℝ) * ((w 3) * (f10 w))) + ((193629 / 5000000 : ℝ) * ((w 3) * (f20 w)) + ((306811 / 5000000 : ℝ) * ((w 3) * ((-(cut46 w)))) + (139831 / 1000000 : ℝ) * ((w 3) * ((-(cut66 w)))))))) + ((((169443 / 5000000 : ℝ) * ((w 3) * ((-(cut73 w)))) + (60793 / 200000 : ℝ) * ((w 6) * (cut45 w))) + ((24159 / 500000 : ℝ) * ((w 10) * (f16 w)) + ((9529 / 10000000 : ℝ) * ((w 10) * (f18 w)) + (204959 / 2500000 : ℝ) * ((w 10) * (cut45 w))))) + (((887269 / 10000000 : ℝ) * ((w 11) * (f2 w)) + (15499 / 125000 : ℝ) * ((f0 w) * (f2 w))) + ((12871 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + ((686379 / 10000000 : ℝ) * ((f1 w) * (f2 w)) + (3317 / 312500 : ℝ) * ((f1 w) * (f20 w))))))) + (((((221589 / 2000000 : ℝ) * ((f2 w) * (f4 w)) + (18709 / 625000 : ℝ) * ((f2 w) * (f7 w))) + ((1654649 / 10000000 : ℝ) * ((f2 w) * (f10 w)) + ((106571 / 2000000 : ℝ) * ((f2 w) * (f13 w)) + (2768477 / 10000000 : ℝ) * ((f2 w) * (f16 w))))) + (((1630641 / 10000000 : ℝ) * ((f2 w) * (f17 w)) + (998813 / 10000000 : ℝ) * ((f2 w) * (f18 w))) + ((1754081 / 10000000 : ℝ) * ((f2 w) * ((-(cut63 w)))) + ((3101239 / 10000000 : ℝ) * ((f2 w) * (cut65 w)) + (85719 / 625000 : ℝ) * ((f3 w) * (f19 w)))))) + ((((1218099 / 10000000 : ℝ) * ((f5 w) * (cut71 w)) + (167203 / 5000000 : ℝ) * ((f6 w) * (f18 w))) + ((1146883 / 10000000 : ℝ) * ((f6 w) * (cut71 w)) + ((228273 / 500000 : ℝ) * ((f7 w) * (f19 w)) + (325887 / 10000000 : ℝ) * ((f7 w) * (cut45 w))))) + (((146227 / 5000000 : ℝ) * ((f9 w) * (f20 w)) + ((3411 / 1000000 : ℝ) * ((f9 w) * (cut45 w)) + (248157 / 2500000 : ℝ) * ((f9 w) * ((-(cut74 w)))))) + ((188691 / 5000000 : ℝ) * ((f10 w) * (f12 w)) + ((941993 / 10000000 : ℝ) * ((f10 w) * ((-(cut66 w)))) + (386753 / 10000000 : ℝ) * ((f12 w) * (f14 w)))))))) + ((((((11383 / 156250 : ℝ) * ((f12 w) * (f17 w)) + (874497 / 10000000 : ℝ) * ((f12 w) * ((-(cut66 w))))) + ((14261 / 5000000 : ℝ) * ((f14 w) * (cut45 w)) + ((286549 / 10000000 : ℝ) * ((f14 w) * ((-(cut46 w)))) + (301757 / 10000000 : ℝ) * ((f14 w) * ((-(cut66 w))))))) + (((261081 / 2500000 : ℝ) * ((f16 w) * (f19 w)) + (612077 / 2000000 : ℝ) * ((f18 w) * (f19 w))) + ((571703 / 10000000 : ℝ) * ((f18 w) * ((-(cut73 w)))) + ((356681 / 10000000 : ℝ) * ((f19 w) * ((-(cut63 w)))) + (135989 / 2000000 : ℝ) * ((f19 w) * ((-(cut72 w)))))))) + ((((1838949 / 10000000 : ℝ) * ((f19 w) * ((-(cut74 w)))) + (398181 / 5000000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((357087 / 10000000 : ℝ) * ((f20 w) * (cut45 w)) + ((135777 / 5000000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + (841693 / 10000000 : ℝ) * ((f20 w) * ((-(cut72 w))))))) + (((290089 / 10000000 : ℝ) * (((-(cut0 w))) * (cut71 w)) + (28611 / 5000000 : ℝ) * (((-(cut0 w))) * ((-(cut74 w))))) + ((32291 / 625000 : ℝ) * ((cut45 w) * (cut71 w)) + ((6141 / 1000000 : ℝ) * (((-(cut46 w))) * (cut71 w)) + (326217 / 5000000 : ℝ) * ((cut71 w) * ((-(cut72 w))))))))) + (((((2479 / 2000000 : ℝ) * (((((3 * (w 1) + ((-2) * (w 2) + w 3)) + (3 * (w 4) + (3 * (w 5) + (-3) * (w 6)))) + (((-4) * (w 7) + ((-3) * (w 8) + w 9)) + ((-2) * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) + (9 / 80000 : ℝ) * (((((3 * (w 1) + (-2) * (w 2)) + (3 * (w 3) + ((-4) * (w 4) + 3 * (w 5)))) + (((-6) * (w 6) + (6 * (w 8) + 5 * (w 9))) + (4 * (w 10) + ((-2) * (w 11) + (-6) * (w 12)))))) ^ 2)) + ((643 / 10000000 : ℝ) * (((((2 * (w 1) + (-4) * (w 3)) + ((-8) * (w 4) + (-2) * (w 5))) + ((4 * (w 6) + 8 * (w 7)) + (5 * (w 9) + (2 * (w 10) + (-6) * (w 12)))))) ^ 2) + ((7717 / 10000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + w 2)) + ((-3) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + ((w 6 + (2 * (w 7) + 4 * (w 8))) + ((2 * (w 9) + 2 * (w 10)) + ((-2) * (w 11) + (-3) * (w 12)))))) ^ 2) + (31929 / 10000000 : ℝ) * (((((3 * (w 1) + w 3) + ((-(w 4)) + (-(w 5)))) + (((-6) * (w 6) + (-2) * (w 7)) + (3 * (w 8) + (w 11 + (-(w 12))))))) ^ 2)))) + (((6809 / 10000000 : ℝ) * (((((7 * (w 0) + (3 * (w 1) + 2 * (w 2))) + ((-4) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-(w 6)) + ((-5) * (w 7) + 2 * (w 8))) + ((7 * (w 9) + (-(w 10))) + ((-8) * (w 11) + 2 * (w 12)))))) ^ 2) + (8613 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + w 2)) + ((-7) * (w 3) + ((-2) * (w 4) + w 5))) + ((8 * (w 6) + (3 * (w 7) + (-(w 8)))) + ((5 * (w 9) + w 10) + (2 * (w 11) + (-7) * (w 12)))))) ^ 2)) + ((22451 / 10000000 : ℝ) * (((((w 0 + ((-2) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (w 4 + w 5))) + ((3 * (w 6) + (w 7 + (-3) * (w 8))) + (((-2) * (w 9) + (-(w 10))) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) + ((16527 / 10000000 : ℝ) * (((((2 * (w 0) + 3 * (w 1)) + (w 5 + ((-4) * (w 6) + w 7))) + (((-3) * (w 8) + (-(w 9))) + (w 10 + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + (10867 / 10000000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + (-(w 2)))) + ((-5) * (w 3) + ((-5) * (w 5) + 2 * (w 6)))) + ((w 7 + (6 * (w 8) + 4 * (w 9))) + ((-4) * (w 10) + (3 * (w 11) + (-6) * (w 12)))))) ^ 2))))) + ((((13217 / 10000000 : ℝ) * (((((4 * (w 0) + 2 * (w 2)) + ((-2) * (w 3) + (4 * (w 4) + (-3) * (w 5)))) + ((2 * (w 6) + ((-4) * (w 7) + (-4) * (w 8))) + ((-3) * (w 10) + ((-5) * (w 11) + 8 * (w 12)))))) ^ 2) + (1143 / 2000000 : ℝ) * (((((4 * (w 0) + (5 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-(w 4)) + (-6) * (w 5)))) + (((-8) * (w 6) + ((-2) * (w 7) + 7 * (w 8))) + ((4 * (w 9) + 6 * (w 10)) + ((-5) * (w 11) + (-(w 12))))))) ^ 2)) + ((12247 / 640000000 : ℝ) * (w 0 * w 0) + ((35812703 / 320000000 : ℝ) * (w 0 * w 1) + (12151 / 320000000 : ℝ) * (w 0 * w 2)))) + (((12299 / 320000000 : ℝ) * (w 0 * w 3) + ((12067 / 320000000 : ℝ) * (w 0 * w 4) + (11571 / 320000000 : ℝ) * (w 0 * w 5))) + ((2283 / 64000000 : ℝ) * (w 0 * w 6) + ((12627 / 320000000 : ℝ) * (w 0 * w 7) + (13063 / 320000000 : ℝ) * (w 0 * w 8)))))))) + (((((((2431 / 64000000 : ℝ) * (w 0 * w 9) + (12727 / 320000000 : ℝ) * (w 0 * w 10)) + ((12687 / 320000000 : ℝ) * (w 0 * w 11) + ((11747 / 320000000 : ℝ) * (w 0 * w 12) + (511 / 25600000 : ℝ) * (w 1 * w 1)))) + (((12607 / 320000000 : ℝ) * (w 1 * w 2) + (12051 / 320000000 : ℝ) * (w 1 * w 3)) + ((11723 / 320000000 : ℝ) * (w 1 * w 4) + ((11739 / 320000000 : ℝ) * (w 1 * w 5) + (11519 / 320000000 : ℝ) * (w 1 * w 6))))) + ((((2559 / 64000000 : ℝ) * (w 1 * w 7) + (2531 / 64000000 : ℝ) * (w 1 * w 8)) + ((12419 / 320000000 : ℝ) * (w 1 * w 9) + ((13279 / 320000000 : ℝ) * (w 1 * w 10) + (2379 / 64000000 : ℝ) * (w 1 * w 11)))) + (((11947 / 320000000 : ℝ) * (w 1 * w 12) + (12183 / 640000000 : ℝ) * (w 2 * w 2)) + ((12651 / 320000000 : ℝ) * (w 2 * w 3) + ((12259 / 320000000 : ℝ) * (w 2 * w 4) + (12083 / 320000000 : ℝ) * (w 2 * w 5)))))) + (((((11607 / 320000000 : ℝ) * (w 2 * w 6) + (12147 / 320000000 : ℝ) * (w 2 * w 7)) + ((12487 / 320000000 : ℝ) * (w 2 * w 8) + ((12219 / 320000000 : ℝ) * (w 2 * w 9) + (12663 / 320000000 : ℝ) * (w 2 * w 10)))) + (((12143 / 320000000 : ℝ) * (w 2 * w 11) + (12387 / 320000000 : ℝ) * (w 2 * w 12)) + ((2483 / 128000000 : ℝ) * (w 3 * w 3) + ((12759 / 320000000 : ℝ) * (w 3 * w 4) + (12999 / 320000000 : ℝ) * (w 3 * w 5))))) + ((((2479 / 64000000 : ℝ) * (w 3 * w 6) + (11559 / 320000000 : ℝ) * (w 3 * w 7)) + ((2271 / 64000000 : ℝ) * (w 3 * w 8) + ((2371 / 64000000 : ℝ) * (w 3 * w 9) + (12267 / 320000000 : ℝ) * (w 3 * w 10)))) + (((11651 / 320000000 : ℝ) * (w 3 * w 11) + ((13239 / 320000000 : ℝ) * (w 3 * w 12) + (13231 / 640000000 : ℝ) * (w 4 * w 4))) + ((12479 / 320000000 : ℝ) * (w 4 * w 5) + ((12067 / 320000000 : ℝ) * (w 4 * w 6) + (11327 / 320000000 : ℝ) * (w 4 * w 7))))))) + ((((((12083 / 320000000 : ℝ) * (w 4 * w 8) + (11399 / 320000000 : ℝ) * (w 4 * w 9)) + ((11843 / 320000000 : ℝ) * (w 4 * w 10) + ((12603 / 320000000 : ℝ) * (w 4 * w 11) + (13039 / 320000000 : ℝ) * (w 4 * w 12)))) + (((13583 / 640000000 : ℝ) * (w 5 * w 5) + (12883 / 320000000 : ℝ) * (w 5 * w 6)) + ((12047 / 320000000 : ℝ) * (w 5 * w 7) + ((10851 / 320000000 : ℝ) * (w 5 * w 8) + (11447 / 320000000 : ℝ) * (w 5 * w 9))))) + ((((2359 / 64000000 : ℝ) * (w 5 * w 10) + (12459 / 320000000 : ℝ) * (w 5 * w 11)) + ((13087 / 320000000 : ℝ) * (w 5 * w 12) + ((13847 / 640000000 : ℝ) * (w 6 * w 6) + (2519 / 64000000 : ℝ) * (w 6 * w 7)))) + (((11527 / 320000000 : ℝ) * (w 6 * w 8) + (12123 / 320000000 : ℝ) * (w 6 * w 9)) + ((10807 / 320000000 : ℝ) * (w 6 * w 10) + ((13359 / 320000000 : ℝ) * (w 6 * w 11) + (2407 / 64000000 : ℝ) * (w 6 * w 12)))))) + (((((12879 / 640000000 : ℝ) * (w 7 * w 7) + (12259 / 320000000 : ℝ) * (w 7 * w 8)) + ((13399 / 320000000 : ℝ) * (w 7 * w 9) + ((12019 / 320000000 : ℝ) * (w 7 * w 10) + (11851 / 320000000 : ℝ) * (w 7 * w 11)))) + (((11551 / 320000000 : ℝ) * (w 7 * w 12) + (14263 / 640000000 : ℝ) * (w 8 * w 8)) + ((13323 / 320000000 : ℝ) * (w 8 * w 9) + ((12839 / 320000000 : ℝ) * (w 8 * w 10) + (2387 / 64000000 : ℝ) * (w 8 * w 11))))) + ((((11091 / 320000000 : ℝ) * (w 8 * w 12) + (12447 / 640000000 : ℝ) * (w 9 * w 9)) + ((12827 / 320000000 : ℝ) * (w 9 * w 10) + ((12787 / 320000000 : ℝ) * (w 9 * w 11) + (10983 / 320000000 : ℝ) * (w 9 * w 12)))) + (((2731 / 128000000 : ℝ) * (w 10 * w 10) + ((10991 / 320000000 : ℝ) * (w 10 * w 11) + (12451 / 320000000 : ℝ) * (w 10 * w 12))) + ((12167 / 640000000 : ℝ) * (w 11 * w 11) + ((12283 / 320000000 : ℝ) * (w 11 * w 12) + (13679 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h42)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h42)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h31)) (mul_nonneg (by norm_num) (mul_nonneg h10 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (mul_nonneg (by norm_num) (mul_nonneg h27 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (mul_nonneg (by norm_num) (mul_nonneg h34 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg square5 square6) (add_nonneg square7 (add_nonneg square8 square9)))) (add_nonneg (add_nonneg (add_nonneg square10 square11) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, cut73, cut74, take072_0, take072_1, take072_2, take072_3, take072_4, take072_5, take072_6, take072_7, take072_8, take072_9, take072_10, take072_11, take072_12, take072_13, take072_14, take072_15, take072_16] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take072_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take072_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take072_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take072_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take072_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take072_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take072_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take072_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take072_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take072_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take072_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take072_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take072_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take072_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take072_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take072_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  have bad16 : (mass w)^2 / 25 < energy (take072_16 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap16, mass16, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16]
#print axioms cell072
end E128Session82f0.QFull
