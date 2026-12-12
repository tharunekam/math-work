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

def take127_0 (w : W) : W := fun i => match i.val with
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

def take127_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take127_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take127_3 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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
  | _ => 0

def take127_4 (w : W) : W := fun i => match i.val with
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

def take127_5 (w : W) : W := fun i => match i.val with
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

def take127_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take127_7 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take127_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take127_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take127_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

theorem cell127 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ (-(cut121 w)))
    (h41 : 0 ≤ cut127 w) : Good w := by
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
      0 ≤ ((f2 w + (f8 w + f10 w)) + ((f13 w + (-(cut121 w))) + (cut127 w + w 2))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f17 w)) + ((-(cut121 w)) + (cut127 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap0 : ∀ i, 0 ≤ take127_0 w i ∧ take127_0 w i ≤ w i := by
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
  have mass0 : mass (take127_0 w) = mass w / 2 := by
    norm_num [mass, take127_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f1 w) + f2 w) + ((1 / 2 : ℝ) * (f6 w) + f10 w)) + (((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f14 w)) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * ((-(cut121 w))) + cut127 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 2) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f15 w)) + (f17 w + ((-(cut121 w)) + cut127 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap1 : ∀ i, 0 ≤ take127_1 w i ∧ take127_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take127_1 w) = mass w / 2 := by
    norm_num [mass, take127_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + ((f17 w + (-(cut121 w))) + (cut127 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap2 : ∀ i, 0 ≤ take127_2 w i ∧ take127_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take127_2 w) = mass w / 2 := by
    norm_num [mass, take127_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut127 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap3 : ∀ i, 0 ≤ take127_3 w i ∧ take127_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take127_3 w) = mass w / 2 := by
    norm_num [mass, take127_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (cut127 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((3 * (f2 w) + f8 w) + (2 * (f10 w) + f13 w)) + ((f17 w + 2 * ((-(cut121 w)))) + (cut127 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap4 : ∀ i, 0 ≤ take127_4 w i ∧ take127_4 w i ≤ w i := by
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
  have mass4 : mass (take127_4 w) = mass w / 2 := by
    norm_num [mass, take127_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap5 : ∀ i, 0 ≤ take127_5 w i ∧ take127_5 w i ≤ w i := by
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
  have mass5 : mass (take127_5 w) = mass w / 2 := by
    norm_num [mass, take127_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f16 w)) + (((-(cut121 w)) + cut127 w) + (w 2 + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap6 : ∀ i, 0 ≤ take127_6 w i ∧ take127_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take127_6 w) = mass w / 2 := by
    norm_num [mass, take127_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi7 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut127 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap7 : ∀ i, 0 ≤ take127_7 w i ∧ take127_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take127_7 w) = mass w / 2 := by
    norm_num [mass, take127_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut76 w)) + cut127 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap8 : ∀ i, 0 ≤ take127_8 w i ∧ take127_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take127_8 w) = mass w / 2 := by
    norm_num [mass, take127_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut76 w)) + (-(cut84 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap9 : ∀ i, 0 ≤ take127_9 w i ∧ take127_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take127_9 w) = mass w / 2 := by
    norm_num [mass, take127_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f8 w + f10 w)) + (f19 w + ((-(cut45 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127] ; ring
  have cap10 : ∀ i, 0 ≤ take127_10 w i ∧ take127_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take127_10 w) = mass w / 2 := by
    norm_num [mass, take127_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((19 / 1000 : ℝ) * (energy (take127_0 w)) + (1353 / 10000 : ℝ) * (energy (take127_1 w))) + ((173 / 5000 : ℝ) * (energy (take127_2 w)) + ((161 / 5000 : ℝ) * (energy (take127_3 w)) + (201 / 5000 : ℝ) * (energy (take127_4 w))))) + (((64 / 625 : ℝ) * (energy (take127_5 w)) + ((107 / 1250 : ℝ) * (energy (take127_6 w)) + (2221 / 10000 : ℝ) * (energy (take127_7 w)))) + ((409 / 2500 : ℝ) * (energy (take127_8 w)) + ((207 / 2500 : ℝ) * (energy (take127_9 w)) + (411 / 5000 : ℝ) * (energy (take127_10 w)))))) := by
    calc
      0 ≤ ((((((((21 / 625 : ℝ) * ((w 0) * (f2 w)) + (57 / 1250 : ℝ) * ((w 2) * (f9 w))) + ((827 / 5000 : ℝ) * ((w 2) * (f17 w)) + ((9 / 1250 : ℝ) * ((w 2) * ((-(cut0 w)))) + (567 / 5000 : ℝ) * ((w 2) * ((-(cut76 w))))))) + (((1843 / 10000 : ℝ) * ((w 3) * (f10 w)) + (227 / 10000 : ℝ) * ((w 4) * (f2 w))) + ((121 / 1250 : ℝ) * ((w 4) * (cut127 w)) + ((1151 / 5000 : ℝ) * ((w 5) * (f10 w)) + (261 / 1250 : ℝ) * ((w 5) * (f15 w)))))) + ((((77 / 1000 : ℝ) * ((w 5) * (f17 w)) + (717 / 2000 : ℝ) * ((w 5) * ((-(cut45 w))))) + ((181 / 1000 : ℝ) * ((w 5) * (cut127 w)) + ((89 / 5000 : ℝ) * ((w 6) * (cut127 w)) + (491 / 10000 : ℝ) * ((w 7) * (f2 w))))) + (((49 / 5000 : ℝ) * ((w 10) * (cut127 w)) + ((47 / 1000 : ℝ) * ((f1 w) * (f1 w)) + (1187 / 10000 : ℝ) * ((f1 w) * (f2 w)))) + ((559 / 2500 : ℝ) * ((f1 w) * (f20 w)) + ((373 / 1000 : ℝ) * ((f2 w) * (f3 w)) + (317 / 2000 : ℝ) * ((f2 w) * (f4 w))))))) + (((((6263 / 10000 : ℝ) * ((f2 w) * (f8 w)) + (1201 / 10000 : ℝ) * ((f2 w) * (f10 w))) + ((183 / 10000 : ℝ) * ((f2 w) * (f13 w)) + ((133 / 1000 : ℝ) * ((f2 w) * (f18 w)) + (13 / 5000 : ℝ) * ((f2 w) * ((-(cut76 w))))))) + (((36 / 125 : ℝ) * ((f2 w) * ((-(cut121 w)))) + (101 / 10000 : ℝ) * ((f3 w) * (f6 w))) + ((443 / 5000 : ℝ) * ((f3 w) * (f10 w)) + ((13 / 625 : ℝ) * ((f3 w) * (f19 w)) + (9 / 500 : ℝ) * ((f3 w) * (f20 w)))))) + ((((169 / 2000 : ℝ) * ((f3 w) * ((-(cut121 w)))) + (133 / 2500 : ℝ) * ((f3 w) * (cut127 w))) + ((31 / 2500 : ℝ) * ((f4 w) * (f19 w)) + ((1231 / 10000 : ℝ) * ((f4 w) * (f20 w)) + (571 / 10000 : ℝ) * ((f6 w) * (f6 w))))) + (((1241 / 10000 : ℝ) * ((f6 w) * (f8 w)) + ((389 / 10000 : ℝ) * ((f6 w) * (f16 w)) + (957 / 10000 : ℝ) * ((f6 w) * (f17 w)))) + ((549 / 10000 : ℝ) * ((f6 w) * (f20 w)) + ((637 / 10000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (194 / 625 : ℝ) * ((f8 w) * (f10 w)))))))) + ((((((2941 / 10000 : ℝ) * ((f8 w) * (f13 w)) + (1463 / 5000 : ℝ) * ((f8 w) * (f20 w))) + ((797 / 10000 : ℝ) * ((f8 w) * ((-(cut84 w)))) + ((2217 / 5000 : ℝ) * ((f8 w) * ((-(cut121 w)))) + (21 / 400 : ℝ) * ((f9 w) * (f13 w))))) + (((801 / 10000 : ℝ) * ((f10 w) * (f10 w)) + (133 / 10000 : ℝ) * ((f10 w) * (f12 w))) + ((493 / 10000 : ℝ) * ((f10 w) * (f13 w)) + ((193 / 5000 : ℝ) * ((f10 w) * (f14 w)) + (39 / 400 : ℝ) * ((f10 w) * (f20 w)))))) + ((((3333 / 10000 : ℝ) * ((f10 w) * ((-(cut84 w)))) + (1619 / 5000 : ℝ) * ((f10 w) * ((-(cut119 w))))) + ((313 / 5000 : ℝ) * ((f10 w) * (cut127 w)) + ((813 / 10000 : ℝ) * ((f11 w) * (cut127 w)) + (127 / 1250 : ℝ) * ((f12 w) * (cut127 w))))) + (((41 / 2000 : ℝ) * ((f13 w) * (f13 w)) + ((7 / 1000 : ℝ) * ((f13 w) * (f16 w)) + (263 / 1250 : ℝ) * ((f13 w) * (f17 w)))) + ((283 / 5000 : ℝ) * ((f13 w) * (f20 w)) + ((457 / 2000 : ℝ) * ((f13 w) * ((-(cut76 w)))) + (2267 / 10000 : ℝ) * ((f15 w) * (f15 w))))))) + (((((219 / 10000 : ℝ) * ((f15 w) * (f16 w)) + (613 / 10000 : ℝ) * ((f15 w) * (f18 w))) + ((2339 / 10000 : ℝ) * ((f15 w) * (cut127 w)) + ((13 / 1250 : ℝ) * ((f16 w) * (f18 w)) + (2467 / 10000 : ℝ) * ((f16 w) * ((-(cut121 w))))))) + (((1327 / 10000 : ℝ) * ((f17 w) * ((-(cut121 w)))) + (121 / 10000 : ℝ) * ((f18 w) * (f18 w))) + ((13 / 500 : ℝ) * ((f18 w) * ((-(cut45 w)))) + ((861 / 10000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + (1649 / 10000 : ℝ) * ((f20 w) * ((-(cut121 w)))))))) + ((((209 / 10000 : ℝ) * (((-(cut76 w))) * ((-(cut84 w)))) + (3181 / 10000 : ℝ) * (((-(cut84 w))) * (cut127 w))) + ((563 / 2000 : ℝ) * (((-(cut121 w))) * ((-(cut121 w)))) + ((92 / 625 : ℝ) * (((-(cut121 w))) * (cut127 w)) + (41 / 160000 : ℝ) * (w 0 * w 0)))) + (((51 / 80000 : ℝ) * (w 0 * w 1) + ((21 / 40000 : ℝ) * (w 0 * w 2) + (11 / 20000 : ℝ) * (w 0 * w 3))) + ((23 / 40000 : ℝ) * (w 0 * w 4) + ((9 / 16000 : ℝ) * (w 0 * w 5) + (43 / 80000 : ℝ) * (w 0 * w 6)))))))) + (((((((49 / 80000 : ℝ) * (w 0 * w 7) + (53 / 80000 : ℝ) * (w 0 * w 8)) + ((3 / 5000 : ℝ) * (w 0 * w 9) + ((1 / 1600 : ℝ) * (w 0 * w 10) + (53 / 80000 : ℝ) * (w 0 * w 11)))) + (((9 / 16000 : ℝ) * (w 0 * w 12) + (9 / 32000 : ℝ) * (w 1 * w 1)) + ((9 / 20000 : ℝ) * (w 1 * w 2) + ((3 / 8000 : ℝ) * (w 1 * w 3) + (1 / 2000 : ℝ) * (w 1 * w 4))))) + ((((39 / 80000 : ℝ) * (w 1 * w 5) + (9 / 16000 : ℝ) * (w 1 * w 6)) + ((51 / 80000 : ℝ) * (w 1 * w 7) + ((63 / 80000 : ℝ) * (w 1 * w 8) + (1 / 1600 : ℝ) * (w 1 * w 9)))) + (((13 / 20000 : ℝ) * (w 1 * w 10) + ((11 / 16000 : ℝ) * (w 1 * w 11) + (47 / 80000 : ℝ) * (w 1 * w 12))) + ((387 / 6400 : ℝ) * (w 2 * w 2) + ((53 / 80000 : ℝ) * (w 2 * w 3) + (10023 / 80000 : ℝ) * (w 2 * w 4)))))) + (((((27 / 40000 : ℝ) * (w 2 * w 5) + (3 / 4000 : ℝ) * (w 2 * w 6)) + ((1 / 1600 : ℝ) * (w 2 * w 7) + ((27 / 40000 : ℝ) * (w 2 * w 8) + (33 / 80000 : ℝ) * (w 2 * w 9)))) + (((67 / 80000 : ℝ) * (w 2 * w 10) + (19 / 40000 : ℝ) * (w 2 * w 11)) + ((27 / 40000 : ℝ) * (w 2 * w 12) + ((63 / 160000 : ℝ) * (w 3 * w 3) + (57 / 80000 : ℝ) * (w 3 * w 4))))) + ((((3 / 5000 : ℝ) * (w 3 * w 5) + (23 / 40000 : ℝ) * (w 3 * w 6)) + ((3 / 4000 : ℝ) * (w 3 * w 7) + ((3 / 5000 : ℝ) * (w 3 * w 8) + (43 / 80000 : ℝ) * (w 3 * w 9)))) + (((61 / 80000 : ℝ) * (w 3 * w 10) + ((1 / 2000 : ℝ) * (w 3 * w 11) + (3 / 5000 : ℝ) * (w 3 * w 12))) + ((67 / 160000 : ℝ) * (w 4 * w 4) + ((1 / 1600 : ℝ) * (w 4 * w 5) + (3 / 5000 : ℝ) * (w 4 * w 6))))))) + ((((((23 / 40000 : ℝ) * (w 4 * w 7) + (1 / 1600 : ℝ) * (w 4 * w 8)) + ((9 / 16000 : ℝ) * (w 4 * w 9) + ((11 / 16000 : ℝ) * (w 4 * w 10) + (1 / 1600 : ℝ) * (w 4 * w 11)))) + (((21 / 40000 : ℝ) * (w 4 * w 12) + (49 / 160000 : ℝ) * (w 5 * w 5)) + ((47 / 80000 : ℝ) * (w 5 * w 6) + ((9 / 16000 : ℝ) * (w 5 * w 7) + (49 / 80000 : ℝ) * (w 5 * w 8))))) + ((((13 / 20000 : ℝ) * (w 5 * w 9) + (19 / 40000 : ℝ) * (w 5 * w 10)) + ((49 / 80000 : ℝ) * (w 5 * w 11) + ((49 / 80000 : ℝ) * (w 5 * w 12) + (9 / 32000 : ℝ) * (w 6 * w 6)))) + (((43 / 80000 : ℝ) * (w 6 * w 7) + ((47 / 80000 : ℝ) * (w 6 * w 8) + (1 / 1600 : ℝ) * (w 6 * w 9))) + ((9 / 20000 : ℝ) * (w 6 * w 10) + ((39 / 80000 : ℝ) * (w 6 * w 11) + (11 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((41 / 160000 : ℝ) * (w 7 * w 7) + (37 / 80000 : ℝ) * (w 7 * w 8)) + ((1 / 2000 : ℝ) * (w 7 * w 9) + ((1 / 1600 : ℝ) * (w 7 * w 10) + (37 / 80000 : ℝ) * (w 7 * w 11)))) + (((9 / 16000 : ℝ) * (w 7 * w 12) + (49 / 160000 : ℝ) * (w 8 * w 8)) + ((13 / 20000 : ℝ) * (w 8 * w 9) + ((23 / 40000 : ℝ) * (w 8 * w 10) + (41 / 80000 : ℝ) * (w 8 * w 11))))) + ((((49 / 80000 : ℝ) * (w 8 * w 12) + (39 / 160000 : ℝ) * (w 9 * w 9)) + ((57 / 80000 : ℝ) * (w 9 * w 10) + ((11 / 20000 : ℝ) * (w 9 * w 11) + (13 / 20000 : ℝ) * (w 9 * w 12)))) + (((927 / 32000 : ℝ) * (w 10 * w 10) + ((27 / 40000 : ℝ) * (w 10 * w 11) + (19 / 40000 : ℝ) * (w 10 * w 12))) + ((49 / 160000 : ℝ) * (w 11 * w 11) + ((49 / 80000 : ℝ) * (w 11 * w 12) + (49 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h2 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (mul_nonneg (by norm_num) (mul_nonneg h5 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h30)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h41)) (mul_nonneg (by norm_num) (mul_nonneg h7 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h14)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h16 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h40)) (mul_nonneg (by norm_num) (mul_nonneg h16 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h41)) (mul_nonneg (by norm_num) (mul_nonneg h25 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h29)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (mul_nonneg (by norm_num) (mul_nonneg h28 h28))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h29)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h31)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h40)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, take127_0, take127_1, take127_2, take127_3, take127_4, take127_5, take127_6, take127_7, take127_8, take127_9, take127_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take127_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take127_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take127_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take127_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take127_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take127_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take127_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take127_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take127_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take127_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take127_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell127
end E128Session82f0.QFull
