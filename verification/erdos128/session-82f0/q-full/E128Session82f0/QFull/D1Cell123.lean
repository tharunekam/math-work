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

def take123_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + w 2) + (w 7 + w 9))
  | _ => 0

def take123_1 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))

def take123_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))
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

def take123_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + w 3) + (w 7 + (w 9 + w 11)))
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take123_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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

def take123_5 (w : W) : W := fun i => match i.val with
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

def take123_6 (w : W) : W := fun i => match i.val with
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

def take123_7 (w : W) : W := fun i => match i.val with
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

def take123_8 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take123_9 (w : W) : W := fun i => match i.val with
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

def take123_10 (w : W) : W := fun i => match i.val with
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

def take123_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

def take123_12 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => 0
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

theorem cell123 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (_h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ cut121 w)
    (_h41 : 0 ≤ (-(cut122 w)))
    (h42 : 0 ≤ cut123 w)
    (h43 : 0 ≤ (-(cut124 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 7 + w 9)) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f1 w) + (3 / 2 : ℝ) * (f2 w)) + ((1 / 2 : ℝ) * (f6 w) + (f10 w + f12 w))) + (((1 / 2 : ℝ) * (f14 w) + f19 w) + ((-(cut84 w)) + ((1 / 2 : ℝ) * (cut123 w) + (1 / 2 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + w 2) + (w 7 + w 9))) := by
    calc
      0 ≤ (-(cut124 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap0 : ∀ i, 0 ≤ take123_0 w i ∧ take123_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take123_0 w) = mass w / 2 := by
    norm_num [mass, take123_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (((f0 w + f6 w) + (f10 w + f19 w)) + (((-(cut76 w)) + (-(cut84 w))) + (cut121 w + (-(cut124 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut123 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap1 : ∀ i, 0 ≤ take123_1 w i ∧ take123_1 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take123_1 w) = mass w / 2 := by
    norm_num [mass, take123_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ (((f2 w + (3 / 4 : ℝ) * (f6 w)) + ((3 / 2 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f14 w)))) + (((3 / 4 : ℝ) * (f19 w) + (1 / 4 : ℝ) * (f20 w)) + ((1 / 4 : ℝ) * ((-(cut76 w))) + ((3 / 4 : ℝ) * ((-(cut84 w))) + (1 / 2 : ℝ) * (cut123 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut124 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap2 : ∀ i, 0 ≤ take123_2 w i ∧ take123_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take123_2 w) = mass w / 2 := by
    norm_num [mass, take123_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 2 + w 3) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut121 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi3 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + w 3) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f12 w)) + (f19 w + ((-(cut84 w)) + (-(cut124 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap3 : ∀ i, 0 ≤ take123_3 w i ∧ take123_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take123_3 w) = mass w / 2 := by
    norm_num [mass, take123_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f12 w)) + ((f19 w + cut121 w) + ((-(cut124 w)) + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap4 : ∀ i, 0 ≤ take123_4 w i ∧ take123_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
  have mass4 : mass (take123_4 w) = mass w / 2 := by
    norm_num [mass, take123_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f6 w) + (1 / 3 : ℝ) * (f10 w)) + ((2 / 3 : ℝ) * (f12 w) + ((1 / 3 : ℝ) * (f13 w) + (1 / 3 : ℝ) * ((-(cut76 w)))))) + (((1 / 3 : ℝ) * (cut121 w) + (1 / 3 : ℝ) * (cut123 w)) + ((2 / 3 : ℝ) * ((-(cut124 w))) + ((1 / 3 : ℝ) * (w 4) + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap5 : ∀ i, 0 ≤ take123_5 w i ∧ take123_5 w i ≤ w i := by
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
  have mass5 : mass (take123_5 w) = mass w / 2 := by
    norm_num [mass, take123_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f10 w) + f12 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * ((-(cut84 w))))) + (((1 / 2 : ℝ) * (cut121 w) + (1 / 2 : ℝ) * (cut123 w)) + ((-(cut124 w)) + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ ((-(cut84 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap6 : ∀ i, 0 ≤ take123_6 w i ∧ take123_6 w i ≤ w i := by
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
  have mass6 : mass (take123_6 w) = mass w / 2 := by
    norm_num [mass, take123_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap7 : ∀ i, 0 ≤ take123_7 w i ∧ take123_7 w i ≤ w i := by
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
  have mass7 : mass (take123_7 w) = mass w / 2 := by
    norm_num [mass, take123_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((-(cut124 w)) + w 3) + (w 4 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut123 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap8 : ∀ i, 0 ≤ take123_8 w i ∧ take123_8 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take123_8 w) = mass w / 2 := by
    norm_num [mass, take123_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi9 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap9 : ∀ i, 0 ≤ take123_9 w i ∧ take123_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
  have mass9 : mass (take123_9 w) = mass w / 2 := by
    norm_num [mass, take123_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut123 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap10 : ∀ i, 0 ≤ take123_10 w i ∧ take123_10 w i ≤ w i := by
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
  have mass10 : mass (take123_10 w) = mass w / 2 := by
    norm_num [mass, take123_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut124 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi11 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f19 w + ((-(cut76 w)) + cut123 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap11 : ∀ i, 0 ≤ take123_11 w i ∧ take123_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take123_11 w) = mass w / 2 := by
    norm_num [mass, take123_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut124 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi12 : 0 ≤ w 1 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut121 w + (w 3 + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap12 : ∀ i, 0 ≤ take123_12 w i ∧ take123_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass12 : mass (take123_12 w) = mass w / 2 := by
    norm_num [mass, take123_12] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((217 / 2000 : ℝ) * (energy (take123_0 w)) + ((659 / 10000 : ℝ) * (energy (take123_1 w)) + (489 / 10000 : ℝ) * (energy (take123_2 w)))) + ((193 / 2500 : ℝ) * (energy (take123_3 w)) + ((443 / 10000 : ℝ) * (energy (take123_4 w)) + (473 / 5000 : ℝ) * (energy (take123_5 w))))) + (((577 / 2500 : ℝ) * (energy (take123_6 w)) + ((249 / 2000 : ℝ) * (energy (take123_7 w)) + (199 / 10000 : ℝ) * (energy (take123_8 w)))) + (((57 / 1250 : ℝ) * (energy (take123_9 w)) + (211 / 2000 : ℝ) * (energy (take123_10 w))) + ((291 / 10000 : ℝ) * (energy (take123_11 w)) + (13 / 2500 : ℝ) * (energy (take123_12 w)))))) := by
    calc
      0 ≤ ((((((((849 / 2500 : ℝ) * ((w 0) * ((-(cut45 w)))) + (2713 / 10000 : ℝ) * ((w 0) * ((-(cut84 w))))) + ((681 / 10000 : ℝ) * ((w 4) * (f2 w)) + ((497 / 10000 : ℝ) * ((w 4) * (f19 w)) + (1743 / 10000 : ℝ) * ((w 4) * ((-(cut84 w))))))) + (((1397 / 10000 : ℝ) * ((w 4) * (cut123 w)) + (147 / 5000 : ℝ) * ((w 6) * (f10 w))) + ((2007 / 10000 : ℝ) * ((w 8) * ((-(cut84 w)))) + ((663 / 10000 : ℝ) * ((w 9) * ((-(cut84 w)))) + (723 / 10000 : ℝ) * ((w 10) * (f13 w)))))) + ((((279 / 5000 : ℝ) * ((w 10) * ((-(cut45 w)))) + (4093 / 10000 : ℝ) * ((w 10) * (cut121 w))) + ((239 / 10000 : ℝ) * ((f0 w) * (f6 w)) + ((2053 / 2500 : ℝ) * ((f1 w) * (f10 w)) + (367 / 2500 : ℝ) * ((f2 w) * (f6 w))))) + (((553 / 10000 : ℝ) * ((f2 w) * (f10 w)) + (1421 / 2000 : ℝ) * ((f2 w) * (f16 w))) + ((331 / 5000 : ℝ) * ((f4 w) * ((-(cut84 w)))) + ((1969 / 10000 : ℝ) * ((f6 w) * (f20 w)) + (303 / 5000 : ℝ) * ((f6 w) * ((-(cut0 w))))))))) + (((((9 / 250 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (379 / 10000 : ℝ) * ((f6 w) * ((-(cut84 w))))) + ((1781 / 5000 : ℝ) * ((f6 w) * (cut121 w)) + ((431 / 5000 : ℝ) * ((f7 w) * ((-(cut45 w)))) + (463 / 10000 : ℝ) * ((f7 w) * ((-(cut124 w))))))) + (((483 / 5000 : ℝ) * ((f8 w) * (f20 w)) + (1149 / 10000 : ℝ) * ((f9 w) * (f19 w))) + ((279 / 5000 : ℝ) * ((f9 w) * ((-(cut45 w)))) + ((67 / 1250 : ℝ) * ((f9 w) * ((-(cut84 w)))) + (187 / 5000 : ℝ) * ((f9 w) * ((-(cut124 w)))))))) + ((((189 / 625 : ℝ) * ((f10 w) * (f13 w)) + (93 / 2500 : ℝ) * ((f10 w) * (f16 w))) + ((1333 / 10000 : ℝ) * ((f10 w) * (f17 w)) + ((4243 / 10000 : ℝ) * ((f10 w) * (f18 w)) + (241 / 5000 : ℝ) * ((f10 w) * (f19 w))))) + (((93 / 200 : ℝ) * ((f10 w) * (f20 w)) + ((4077 / 10000 : ℝ) * ((f10 w) * ((-(cut76 w)))) + (183 / 200 : ℝ) * ((f10 w) * ((-(cut84 w)))))) + ((509 / 2000 : ℝ) * ((f10 w) * (cut121 w)) + ((77 / 250 : ℝ) * ((f12 w) * (f12 w)) + (1261 / 10000 : ℝ) * ((f12 w) * (f18 w)))))))) + ((((((4567 / 10000 : ℝ) * ((f12 w) * (f20 w)) + (1013 / 10000 : ℝ) * ((f12 w) * ((-(cut124 w))))) + ((4201 / 10000 : ℝ) * ((f13 w) * (f13 w)) + ((73 / 10000 : ℝ) * ((f13 w) * (f14 w)) + (1867 / 5000 : ℝ) * ((f13 w) * (f19 w))))) + (((1 / 500 : ℝ) * ((f13 w) * (f20 w)) + (331 / 5000 : ℝ) * ((f13 w) * ((-(cut45 w))))) + ((79 / 10000 : ℝ) * ((f13 w) * ((-(cut84 w)))) + ((1111 / 2500 : ℝ) * ((f13 w) * ((-(cut124 w)))) + (693 / 2500 : ℝ) * ((f14 w) * (cut121 w)))))) + ((((217 / 1000 : ℝ) * ((f14 w) * ((-(cut124 w)))) + (13 / 1250 : ℝ) * ((f15 w) * (f18 w))) + ((3967 / 10000 : ℝ) * ((f16 w) * ((-(cut84 w)))) + ((13 / 1250 : ℝ) * ((f17 w) * ((-(cut124 w)))) + (1059 / 2500 : ℝ) * ((f18 w) * ((-(cut124 w))))))) + (((71 / 400 : ℝ) * ((f19 w) * (f19 w)) + ((381 / 2500 : ℝ) * ((f19 w) * ((-(cut45 w)))) + (8 / 625 : ℝ) * ((f19 w) * ((-(cut76 w)))))) + ((2387 / 10000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + ((3659 / 10000 : ℝ) * ((f19 w) * (cut121 w)) + (2769 / 5000 : ℝ) * ((f19 w) * (cut123 w))))))) + (((((1661 / 10000 : ℝ) * ((f19 w) * ((-(cut124 w)))) + (623 / 10000 : ℝ) * ((f20 w) * (f20 w))) + ((231 / 2000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((269 / 5000 : ℝ) * ((f20 w) * (cut121 w)) + (1103 / 10000 : ℝ) * ((f20 w) * (cut123 w))))) + (((2351 / 5000 : ℝ) * ((f20 w) * ((-(cut124 w)))) + (2003 / 10000 : ℝ) * (((-(cut0 w))) * (cut123 w))) + ((209 / 2000 : ℝ) * (((-(cut45 w))) * (cut123 w)) + ((407 / 5000 : ℝ) * (((-(cut76 w))) * (cut123 w)) + (193 / 10000 : ℝ) * (((-(cut84 w))) * (cut123 w)))))) + ((((5537 / 10000 : ℝ) * ((cut121 w) * (cut123 w)) + (449 / 2500 : ℝ) * ((cut121 w) * ((-(cut124 w))))) + ((243 / 10000 : ℝ) * ((cut123 w) * (cut123 w)) + ((69 / 40000 : ℝ) * (w 0 * w 0) + (137 / 40000 : ℝ) * (w 0 * w 1)))) + (((293 / 80000 : ℝ) * (w 0 * w 2) + ((299 / 80000 : ℝ) * (w 0 * w 3) + (299 / 80000 : ℝ) * (w 0 * w 4))) + ((293 / 80000 : ℝ) * (w 0 * w 5) + ((9 / 2500 : ℝ) * (w 0 * w 6) + (297 / 80000 : ℝ) * (w 0 * w 7)))))))) + (((((((287 / 80000 : ℝ) * (w 0 * w 8) + (71 / 20000 : ℝ) * (w 0 * w 9)) + ((297 / 80000 : ℝ) * (w 0 * w 10) + ((57 / 16000 : ℝ) * (w 0 * w 11) + (147 / 40000 : ℝ) * (w 0 * w 12)))) + (((17 / 10000 : ℝ) * (w 1 * w 1) + (283 / 80000 : ℝ) * (w 1 * w 2)) + ((297 / 80000 : ℝ) * (w 1 * w 3) + ((297 / 80000 : ℝ) * (w 1 * w 4) + (299 / 80000 : ℝ) * (w 1 * w 5))))) + ((((147 / 40000 : ℝ) * (w 1 * w 6) + (59 / 16000 : ℝ) * (w 1 * w 7)) + ((293 / 80000 : ℝ) * (w 1 * w 8) + ((141 / 40000 : ℝ) * (w 1 * w 9) + (303 / 80000 : ℝ) * (w 1 * w 10)))) + (((291 / 80000 : ℝ) * (w 1 * w 11) + (73 / 20000 : ℝ) * (w 1 * w 12)) + ((139 / 80000 : ℝ) * (w 2 * w 2) + ((73 / 20000 : ℝ) * (w 2 * w 3) + (71 / 20000 : ℝ) * (w 2 * w 4)))))) + (((((147 / 40000 : ℝ) * (w 2 * w 5) + (297 / 80000 : ℝ) * (w 2 * w 6)) + ((29 / 8000 : ℝ) * (w 2 * w 7) + ((37 / 10000 : ℝ) * (w 2 * w 8) + (57 / 16000 : ℝ) * (w 2 * w 9)))) + (((29 / 8000 : ℝ) * (w 2 * w 10) + (147 / 40000 : ℝ) * (w 2 * w 11)) + ((287 / 80000 : ℝ) * (w 2 * w 12) + ((29 / 16000 : ℝ) * (w 3 * w 3) + (137 / 40000 : ℝ) * (w 3 * w 4))))) + ((((71 / 20000 : ℝ) * (w 3 * w 5) + (287 / 80000 : ℝ) * (w 3 * w 6)) + ((7 / 2000 : ℝ) * (w 3 * w 7) + ((139 / 40000 : ℝ) * (w 3 * w 8) + (291 / 80000 : ℝ) * (w 3 * w 9)))) + (((7 / 2000 : ℝ) * (w 3 * w 10) + ((71 / 20000 : ℝ) * (w 3 * w 11) + (301 / 80000 : ℝ) * (w 3 * w 12))) + ((137 / 80000 : ℝ) * (w 4 * w 4) + ((71 / 20000 : ℝ) * (w 4 * w 5) + (287 / 80000 : ℝ) * (w 4 * w 6))))))) + ((((((7 / 2000 : ℝ) * (w 4 * w 7) + (143 / 40000 : ℝ) * (w 4 * w 8)) + ((291 / 80000 : ℝ) * (w 4 * w 9) + ((7 / 2000 : ℝ) * (w 4 * w 10) + (73 / 20000 : ℝ) * (w 4 * w 11)))) + (((301 / 80000 : ℝ) * (w 4 * w 12) + (139 / 80000 : ℝ) * (w 5 * w 5)) + ((281 / 80000 : ℝ) * (w 5 * w 6) + ((141 / 40000 : ℝ) * (w 5 * w 7) + (7 / 2000 : ℝ) * (w 5 * w 8))))) + ((((301 / 80000 : ℝ) * (w 5 * w 9) + (141 / 40000 : ℝ) * (w 5 * w 10)) + ((143 / 40000 : ℝ) * (w 5 * w 11) + ((59 / 16000 : ℝ) * (w 5 * w 12) + (71 / 40000 : ℝ) * (w 6 * w 6)))) + (((57 / 16000 : ℝ) * (w 6 * w 7) + ((283 / 80000 : ℝ) * (w 6 * w 8) + (37 / 10000 : ℝ) * (w 6 * w 9))) + ((57 / 16000 : ℝ) * (w 6 * w 10) + ((281 / 80000 : ℝ) * (w 6 * w 11) + (149 / 40000 : ℝ) * (w 6 * w 12)))))) + (((((143 / 80000 : ℝ) * (w 7 * w 7) + (73 / 20000 : ℝ) * (w 7 * w 8)) + ((289 / 80000 : ℝ) * (w 7 * w 9) + ((139 / 40000 : ℝ) * (w 7 * w 10) + (29 / 8000 : ℝ) * (w 7 * w 11)))) + (((291 / 80000 : ℝ) * (w 7 * w 12) + (141 / 80000 : ℝ) * (w 8 * w 8)) + ((59 / 16000 : ℝ) * (w 8 * w 9) + ((71 / 20000 : ℝ) * (w 8 * w 10) + (9 / 2500 : ℝ) * (w 8 * w 11))))) + ((((297 / 80000 : ℝ) * (w 8 * w 12) + (69 / 40000 : ℝ) * (w 9 * w 9)) + ((297 / 80000 : ℝ) * (w 9 * w 10) + ((57 / 16000 : ℝ) * (w 9 * w 11) + (147 / 40000 : ℝ) * (w 9 * w 12)))) + (((143 / 80000 : ℝ) * (w 10 * w 10) + ((141 / 40000 : ℝ) * (w 10 * w 11) + (299 / 80000 : ℝ) * (w 10 * w 12))) + ((147 / 80000 : ℝ) * (w 11 * w 11) + ((287 / 80000 : ℝ) * (w 11 * w 12) + (33 / 20000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h35)) (mul_nonneg (by norm_num) (mul_nonneg h0 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h42)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h37)) (mul_nonneg (by norm_num) (mul_nonneg h10 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h10 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h43)) (mul_nonneg (by norm_num) (mul_nonneg h27 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h43)) (mul_nonneg (by norm_num) (mul_nonneg h31 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (mul_nonneg (by norm_num) (mul_nonneg h34 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h42)) (mul_nonneg (by norm_num) (mul_nonneg h37 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124, take123_0, take123_1, take123_2, take123_3, take123_4, take123_5, take123_6, take123_7, take123_8, take123_9, take123_10, take123_11, take123_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take123_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take123_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take123_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take123_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take123_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take123_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take123_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take123_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take123_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take123_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take123_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take123_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take123_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell123
end E128Session82f0.QFull
