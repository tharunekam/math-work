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

def take129_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take129_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))
  | _ => 0

def take129_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take129_3 (w : W) : W := fun i => match i.val with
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

def take129_4 (w : W) : W := fun i => match i.val with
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

def take129_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take129_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 1 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take129_7 (w : W) : W := fun i => match i.val with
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

def take129_8 (w : W) : W := fun i => match i.val with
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

def take129_9 (w : W) : W := fun i => match i.val with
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

theorem cell129 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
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
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (_h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ (-(cut121 w)))
    (h41 : 0 ≤ (-(cut127 w)))
    (h42 : 0 ≤ (-(cut128 w)))
    (h43 : 0 ≤ cut129 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f8 w)) + (f10 w + ((-(cut45 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap0 : ∀ i, 0 ≤ take129_0 w i ∧ take129_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take129_0 w) = mass w / 2 := by
    norm_num [mass, take129_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + ((1 / 4 : ℝ) * (f6 w) + (3 / 4 : ℝ) * (f8 w))) + ((1 / 8 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 4 : ℝ) * (f18 w)))) + (((1 / 4 : ℝ) * (f19 w) + ((1 / 8 : ℝ) * (f20 w) + (1 / 4 : ℝ) * ((-(cut0 w))))) + (((9 / 8 : ℝ) * ((-(cut121 w))) + (1 / 4 : ℝ) * ((-(cut128 w)))) + ((1 / 2 : ℝ) * (cut129 w) + (1 / 64 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap1 : ∀ i, 0 ≤ take129_1 w i ∧ take129_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take129_1 w) = mass w / 2 := by
    norm_num [mass, take129_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f8 w)) + (f17 w + ((-(cut121 w)) + cut129 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f13 w)) + (f16 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap2 : ∀ i, 0 ≤ take129_2 w i ∧ take129_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take129_2 w) = mass w / 2 := by
    norm_num [mass, take129_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap3 : ∀ i, 0 ≤ take129_3 w i ∧ take129_3 w i ≤ w i := by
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
  have mass3 : mass (take129_3 w) = mass w / 2 := by
    norm_num [mass, take129_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f8 w)) + (f10 w + ((-(cut45 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap4 : ∀ i, 0 ≤ take129_4 w i ∧ take129_4 w i ≤ w i := by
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
  have mass4 : mass (take129_4 w) = mass w / 2 := by
    norm_num [mass, take129_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f13 w)) + (f16 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f8 w)) + (f17 w + ((-(cut121 w)) + cut129 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap5 : ∀ i, 0 ≤ take129_5 w i ∧ take129_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take129_5 w) = mass w / 2 := by
    norm_num [mass, take129_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f13 w)) + (f17 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 1 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f8 w)) + (f16 w + ((-(cut121 w)) + cut129 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap6 : ∀ i, 0 ≤ take129_6 w i ∧ take129_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take129_6 w) = mass w / 2 := by
    norm_num [mass, take129_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f16 w)) + (f17 w + ((-(cut121 w)) + cut129 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((2 * (f2 w) + f8 w) + (2 * (f10 w) + f13 w)) + ((f17 w + f19 w) + ((-(cut84 w)) + ((-(cut121 w)) + cut129 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap7 : ∀ i, 0 ≤ take129_7 w i ∧ take129_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take129_7 w) = mass w / 2 := by
    norm_num [mass, take129_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + ((1 / 4 : ℝ) * (f6 w) + (3 / 4 : ℝ) * (f8 w))) + ((1 / 8 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 4 : ℝ) * (f18 w)))) + (((1 / 4 : ℝ) * (f19 w) + ((1 / 8 : ℝ) * (f20 w) + (1 / 4 : ℝ) * ((-(cut0 w))))) + (((9 / 8 : ℝ) * ((-(cut121 w))) + (1 / 4 : ℝ) * ((-(cut128 w)))) + ((1 / 2 : ℝ) * (cut129 w) + (1 / 64 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap8 : ∀ i, 0 ≤ take129_8 w i ∧ take129_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take129_8 w) = mass w / 2 := by
    norm_num [mass, take129_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f8 w + f17 w)) + (f18 w + ((-(cut121 w)) + cut129 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((5 / 7 : ℝ) * (f1 w) + (5 / 7 : ℝ) * (f2 w)) + ((2 / 7 : ℝ) * (f3 w) + ((3 / 7 : ℝ) * (f6 w) + (2 / 7 : ℝ) * (f13 w)))) + (((1 / 7 : ℝ) * (f20 w) + (4 / 7 : ℝ) * ((-(cut121 w)))) + ((3 / 7 : ℝ) * (cut129 w) + ((3 / 7 : ℝ) * (w 2) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129] ; ring
  have cap9 : ∀ i, 0 ≤ take129_9 w i ∧ take129_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take129_9 w) = mass w / 2 := by
    norm_num [mass, take129_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((11 / 125 : ℝ) * (energy (take129_0 w)) + (23 / 125 : ℝ) * (energy (take129_1 w))) + ((11 / 100 : ℝ) * (energy (take129_2 w)) + ((1 / 100 : ℝ) * (energy (take129_3 w)) + (1 / 40 : ℝ) * (energy (take129_4 w))))) + (((147 / 1000 : ℝ) * (energy (take129_5 w)) + (31 / 1000 : ℝ) * (energy (take129_6 w))) + ((32 / 125 : ℝ) * (energy (take129_7 w)) + ((13 / 1000 : ℝ) * (energy (take129_8 w)) + (17 / 125 : ℝ) * (energy (take129_9 w)))))) := by
    calc
      0 ≤ ((((((((263 / 500 : ℝ) * ((w 2) * (f10 w)) + (169 / 1000 : ℝ) * ((w 2) * (f18 w))) + ((91 / 250 : ℝ) * ((w 2) * ((-(cut0 w)))) + ((101 / 1000 : ℝ) * ((w 2) * (cut129 w)) + (14 / 125 : ℝ) * ((w 3) * (cut129 w))))) + (((67 / 200 : ℝ) * ((w 5) * (f2 w)) + (87 / 200 : ℝ) * ((w 5) * (f8 w))) + ((253 / 1000 : ℝ) * ((w 5) * (f10 w)) + ((207 / 1000 : ℝ) * ((w 5) * (f16 w)) + (131 / 1000 : ℝ) * ((w 5) * (f17 w)))))) + ((((163 / 1000 : ℝ) * ((w 5) * ((-(cut0 w)))) + (37 / 250 : ℝ) * ((w 5) * ((-(cut45 w))))) + ((293 / 500 : ℝ) * ((w 5) * ((-(cut121 w)))) + ((113 / 1000 : ℝ) * ((w 5) * (cut129 w)) + (38 / 125 : ℝ) * ((w 7) * (cut129 w))))) + (((229 / 1000 : ℝ) * ((f1 w) * (f6 w)) + ((9 / 250 : ℝ) * ((f1 w) * (f10 w)) + (11 / 250 : ℝ) * ((f1 w) * (cut129 w)))) + ((353 / 1000 : ℝ) * ((f2 w) * (f2 w)) + ((16 / 125 : ℝ) * ((f2 w) * (f6 w)) + (39 / 500 : ℝ) * ((f2 w) * (f8 w))))))) + (((((149 / 500 : ℝ) * ((f2 w) * (f10 w)) + (91 / 1000 : ℝ) * ((f2 w) * (f15 w))) + ((173 / 500 : ℝ) * ((f2 w) * (f18 w)) + ((7 / 500 : ℝ) * ((f2 w) * (f19 w)) + (57 / 250 : ℝ) * ((f2 w) * (f20 w))))) + (((31 / 500 : ℝ) * ((f2 w) * ((-(cut84 w)))) + ((353 / 1000 : ℝ) * ((f2 w) * ((-(cut121 w)))) + (1 / 1000 : ℝ) * ((f2 w) * ((-(cut127 w)))))) + ((19 / 200 : ℝ) * ((f4 w) * (cut129 w)) + ((143 / 500 : ℝ) * ((f5 w) * (cut129 w)) + (79 / 1000 : ℝ) * ((f6 w) * (f6 w)))))) + ((((1 / 5 : ℝ) * ((f6 w) * (f8 w)) + (57 / 1000 : ℝ) * ((f6 w) * (f10 w))) + ((543 / 1000 : ℝ) * ((f6 w) * ((-(cut84 w)))) + ((229 / 1000 : ℝ) * ((f6 w) * ((-(cut121 w)))) + (49 / 500 : ℝ) * ((f6 w) * ((-(cut127 w))))))) + (((13 / 200 : ℝ) * ((f6 w) * (cut129 w)) + ((23 / 1000 : ℝ) * ((f7 w) * (f10 w)) + (69 / 1000 : ℝ) * ((f8 w) * (f13 w)))) + ((69 / 1000 : ℝ) * ((f8 w) * (f15 w)) + ((773 / 1000 : ℝ) * ((f8 w) * (f18 w)) + (43 / 1000 : ℝ) * ((f8 w) * (f19 w)))))))) + ((((((717 / 1000 : ℝ) * ((f8 w) * ((-(cut84 w)))) + (1 / 40 : ℝ) * ((f8 w) * ((-(cut121 w))))) + ((137 / 250 : ℝ) * ((f8 w) * ((-(cut127 w)))) + ((787 / 1000 : ℝ) * ((f8 w) * (cut129 w)) + (6 / 125 : ℝ) * ((f9 w) * ((-(cut84 w))))))) + (((62 / 125 : ℝ) * ((f9 w) * ((-(cut127 w)))) + (107 / 1000 : ℝ) * ((f10 w) * (f14 w))) + ((57 / 1000 : ℝ) * ((f10 w) * (f15 w)) + ((49 / 100 : ℝ) * ((f10 w) * (f18 w)) + (67 / 500 : ℝ) * ((f10 w) * (f19 w)))))) + ((((123 / 500 : ℝ) * ((f10 w) * (f20 w)) + (23 / 125 : ℝ) * ((f10 w) * ((-(cut121 w))))) + ((99 / 200 : ℝ) * ((f10 w) * (cut129 w)) + ((7 / 500 : ℝ) * ((f13 w) * (f17 w)) + (33 / 200 : ℝ) * ((f13 w) * (f20 w))))) + (((91 / 1000 : ℝ) * ((f13 w) * ((-(cut121 w)))) + ((67 / 1000 : ℝ) * ((f16 w) * (f16 w)) + (147 / 1000 : ℝ) * ((f16 w) * (f18 w)))) + ((81 / 500 : ℝ) * ((f16 w) * (f20 w)) + ((21 / 250 : ℝ) * ((f16 w) * ((-(cut121 w)))) + (21 / 125 : ℝ) * ((f17 w) * (f18 w))))))) + (((((213 / 1000 : ℝ) * ((f17 w) * (f19 w)) + (131 / 500 : ℝ) * ((f17 w) * ((-(cut84 w))))) + ((21 / 250 : ℝ) * ((f17 w) * ((-(cut127 w)))) + ((34 / 125 : ℝ) * ((f18 w) * (f18 w)) + (37 / 500 : ℝ) * ((f18 w) * (f19 w))))) + (((59 / 1000 : ℝ) * ((f18 w) * (f20 w)) + ((49 / 1000 : ℝ) * ((f18 w) * ((-(cut84 w)))) + (38 / 125 : ℝ) * ((f18 w) * ((-(cut121 w)))))) + ((611 / 1000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + ((483 / 1000 : ℝ) * ((f19 w) * ((-(cut121 w)))) + (533 / 1000 : ℝ) * ((f19 w) * (cut129 w)))))) + ((((77 / 500 : ℝ) * ((f20 w) * ((-(cut121 w)))) + (49 / 1000 : ℝ) * (((-(cut0 w))) * ((-(cut84 w))))) + ((63 / 1000 : ℝ) * (((-(cut84 w))) * ((-(cut128 w)))) + ((113 / 1000 : ℝ) * (((-(cut84 w))) * (cut129 w)) + (77 / 200 : ℝ) * (((-(cut121 w))) * ((-(cut127 w))))))) + (((17 / 500 : ℝ) * (((-(cut127 w))) * ((-(cut128 w)))) + ((43 / 12800 : ℝ) * (w 0 * w 0) + (187 / 32000 : ℝ) * (w 0 * w 1))) + ((7 / 1280 : ℝ) * (w 0 * w 2) + ((159 / 32000 : ℝ) * (w 0 * w 3) + (179 / 32000 : ℝ) * (w 0 * w 4)))))))) + (((((((211 / 32000 : ℝ) * (w 0 * w 5) + (43 / 6400 : ℝ) * (w 0 * w 6)) + ((167 / 32000 : ℝ) * (w 0 * w 7) + ((227 / 32000 : ℝ) * (w 0 * w 8) + (7 / 1280 : ℝ) * (w 0 * w 9)))) + (((219 / 32000 : ℝ) * (w 0 * w 10) + (183 / 32000 : ℝ) * (w 0 * w 11)) + ((211 / 32000 : ℝ) * (w 0 * w 12) + ((159 / 64000 : ℝ) * (w 1 * w 1) + (147 / 32000 : ℝ) * (w 1 * w 2))))) + ((((163 / 32000 : ℝ) * (w 1 * w 3) + (247 / 32000 : ℝ) * (w 1 * w 4)) + ((43 / 6400 : ℝ) * (w 1 * w 5) + ((219 / 32000 : ℝ) * (w 1 * w 6) + (171 / 32000 : ℝ) * (w 1 * w 7)))) + (((199 / 32000 : ℝ) * (w 1 * w 8) + ((179 / 32000 : ℝ) * (w 1 * w 9) + (51 / 6400 : ℝ) * (w 1 * w 10))) + ((187 / 32000 : ℝ) * (w 1 * w 11) + ((183 / 32000 : ℝ) * (w 1 * w 12) + (199 / 64000 : ℝ) * (w 2 * w 2)))))) + (((((43 / 6400 : ℝ) * (w 2 * w 3) + (203 / 32000 : ℝ) * (w 2 * w 4)) + ((203 / 32000 : ℝ) * (w 2 * w 5) + ((7 / 1280 : ℝ) * (w 2 * w 6) + (191 / 32000 : ℝ) * (w 2 * w 7)))) + (((31 / 6400 : ℝ) * (w 2 * w 8) + ((199 / 32000 : ℝ) * (w 2 * w 9) + (243 / 32000 : ℝ) * (w 2 * w 10))) + ((143 / 32000 : ℝ) * (w 2 * w 11) + ((47 / 6400 : ℝ) * (w 2 * w 12) + (231 / 64000 : ℝ) * (w 3 * w 3))))) + ((((219 / 32000 : ℝ) * (w 3 * w 4) + (187 / 32000 : ℝ) * (w 3 * w 5)) + ((159 / 32000 : ℝ) * (w 3 * w 6) + ((207 / 32000 : ℝ) * (w 3 * w 7) + (139 / 32000 : ℝ) * (w 3 * w 8)))) + (((43 / 6400 : ℝ) * (w 3 * w 9) + ((39 / 6400 : ℝ) * (w 3 * w 10) + (159 / 32000 : ℝ) * (w 3 * w 11))) + ((187 / 32000 : ℝ) * (w 3 * w 12) + ((207 / 64000 : ℝ) * (w 4 * w 4) + (207 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((179 / 32000 : ℝ) * (w 4 * w 6) + (227 / 32000 : ℝ) * (w 4 * w 7)) + ((159 / 32000 : ℝ) * (w 4 * w 8) + ((203 / 32000 : ℝ) * (w 4 * w 9) + (183 / 32000 : ℝ) * (w 4 * w 10)))) + (((147 / 32000 : ℝ) * (w 4 * w 11) + (7 / 1280 : ℝ) * (w 4 * w 12)) + ((207 / 64000 : ℝ) * (w 5 * w 5) + ((211 / 32000 : ℝ) * (w 5 * w 6) + (227 / 32000 : ℝ) * (w 5 * w 7))))) + ((((223 / 32000 : ℝ) * (w 5 * w 8) + (203 / 32000 : ℝ) * (w 5 * w 9)) + ((183 / 32000 : ℝ) * (w 5 * w 10) + ((211 / 32000 : ℝ) * (w 5 * w 11) + (143 / 32000 : ℝ) * (w 5 * w 12)))) + (((43 / 12800 : ℝ) * (w 6 * w 6) + ((199 / 32000 : ℝ) * (w 6 * w 7) + (227 / 32000 : ℝ) * (w 6 * w 8))) + ((7 / 1280 : ℝ) * (w 6 * w 9) + ((187 / 32000 : ℝ) * (w 6 * w 10) + (43 / 6400 : ℝ) * (w 6 * w 11)))))) + (((((179 / 32000 : ℝ) * (w 6 * w 12) + (183 / 64000 : ℝ) * (w 7 * w 7)) + ((179 / 32000 : ℝ) * (w 7 * w 8) + ((159 / 32000 : ℝ) * (w 7 * w 9) + (267 / 32000 : ℝ) * (w 7 * w 10)))) + (((199 / 32000 : ℝ) * (w 7 * w 11) + ((227 / 32000 : ℝ) * (w 7 * w 12) + (239 / 64000 : ℝ) * (w 8 * w 8))) + ((31 / 6400 : ℝ) * (w 8 * w 9) + ((199 / 32000 : ℝ) * (w 8 * w 10) + (227 / 32000 : ℝ) * (w 8 * w 11))))) + ((((191 / 32000 : ℝ) * (w 8 * w 12) + (199 / 64000 : ℝ) * (w 9 * w 9)) + ((243 / 32000 : ℝ) * (w 9 * w 10) + ((143 / 32000 : ℝ) * (w 9 * w 11) + (267 / 32000 : ℝ) * (w 9 * w 12)))) + (((19 / 12800 : ℝ) * (w 10 * w 10) + ((219 / 32000 : ℝ) * (w 10 * w 11) + (87 / 32000 : ℝ) * (w 10 * w 12))) + ((43 / 12800 : ℝ) * (w 11 * w 11) + ((243 / 32000 : ℝ) * (w 11 * w 12) + (79 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h43)) (mul_nonneg (by norm_num) (mul_nonneg h3 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h29)) (mul_nonneg (by norm_num) (mul_nonneg h5 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h34)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (mul_nonneg (by norm_num) (mul_nonneg h7 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (mul_nonneg (by norm_num) (mul_nonneg h22 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (mul_nonneg (by norm_num) (mul_nonneg h29 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (mul_nonneg (by norm_num) (mul_nonneg h30 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h34 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h43)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, take129_0, take129_1, take129_2, take129_3, take129_4, take129_5, take129_6, take129_7, take129_8, take129_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take129_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take129_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take129_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take129_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take129_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take129_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take129_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take129_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take129_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take129_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell129
end E128Session82f0.QFull
