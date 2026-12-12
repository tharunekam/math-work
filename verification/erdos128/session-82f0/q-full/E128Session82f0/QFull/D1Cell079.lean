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

def take079_0 (w : W) : W := fun i => match i.val with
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

def take079_1 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 7 + (w 9 + w 11)))
  | 1 => w 1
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

def take079_2 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11)))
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
  | 11 => w 11
  | _ => 0

def take079_3 (w : W) : W := fun i => match i.val with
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

def take079_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take079_5 (w : W) : W := fun i => match i.val with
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

def take079_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take079_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

def take079_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take079_9 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

theorem cell079 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (_h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ cut76 w)
    (h37 : 0 ≤ cut77 w)
    (h38 : 0 ≤ (-(cut78 w)))
    (h39 : 0 ≤ (-(cut79 w)))
    (h40 : 0 ≤ (-(cut80 w)))
    (h41 : 0 ≤ cut81 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut80 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap0 : ∀ i, 0 ≤ take079_0 w i ∧ take079_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take079_0 w) = mass w / 2 := by
    norm_num [mass, take079_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut81 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi1 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap1 : ∀ i, 0 ≤ take079_1 w i ∧ take079_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take079_1 w) = mass w / 2 := by
    norm_num [mass, take079_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ cut81 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi2 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ (f19 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap2 : ∀ i, 0 ≤ take079_2 w i ∧ take079_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take079_2 w) = mass w / 2 := by
    norm_num [mass, take079_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut76 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap3 : ∀ i, 0 ≤ take079_3 w i ∧ take079_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take079_3 w) = mass w / 2 := by
    norm_num [mass, take079_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap4 : ∀ i, 0 ≤ take079_4 w i ∧ take079_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take079_4 w) = mass w / 2 := by
    norm_num [mass, take079_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap5 : ∀ i, 0 ≤ take079_5 w i ∧ take079_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take079_5 w) = mass w / 2 := by
    norm_num [mass, take079_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f7 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut81 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap6 : ∀ i, 0 ≤ take079_6 w i ∧ take079_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take079_6 w) = mass w / 2 := by
    norm_num [mass, take079_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut81 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap7 : ∀ i, 0 ≤ take079_7 w i ∧ take079_7 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take079_7 w) = mass w / 2 := by
    norm_num [mass, take079_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f15 w)) + (f19 w + ((-(cut45 w)) + cut81 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap8 : ∀ i, 0 ≤ take079_8 w i ∧ take079_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take079_8 w) = mass w / 2 := by
    norm_num [mass, take079_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + 2 * (f19 w))) + ((-(cut45 w)) + ((-(cut79 w)) + 2 * (cut81 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have hi9 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81] ; ring
  have cap9 : ∀ i, 0 ≤ take079_9 w i ∧ take079_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take079_9 w) = mass w / 2 := by
    norm_num [mass, take079_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((79 / 1000 : ℝ) * (energy (take079_0 w)) + (61 / 1000 : ℝ) * (energy (take079_1 w))) + ((41 / 1000 : ℝ) * (energy (take079_2 w)) + ((41 / 500 : ℝ) * (energy (take079_3 w)) + (61 / 1000 : ℝ) * (energy (take079_4 w))))) + (((143 / 1000 : ℝ) * (energy (take079_5 w)) + (61 / 500 : ℝ) * (energy (take079_6 w))) + ((17 / 125 : ℝ) * (energy (take079_7 w)) + ((127 / 500 : ℝ) * (energy (take079_8 w)) + (21 / 1000 : ℝ) * (energy (take079_9 w)))))) := by
    calc
      0 ≤ ((((((((31 / 200 : ℝ) * ((w 1) * (f5 w)) + (103 / 500 : ℝ) * ((w 2) * (f10 w))) + ((17 / 250 : ℝ) * ((w 4) * (f4 w)) + ((17 / 500 : ℝ) * ((w 4) * (f6 w)) + (67 / 1000 : ℝ) * ((w 4) * ((-(cut80 w))))))) + (((221 / 1000 : ℝ) * ((w 8) * (f8 w)) + (1 / 500 : ℝ) * ((w 9) * ((-(cut0 w))))) + ((17 / 500 : ℝ) * ((w 10) * (f19 w)) + ((163 / 1000 : ℝ) * ((w 10) * ((-(cut79 w)))) + (61 / 1000 : ℝ) * ((w 12) * ((-(cut45 w)))))))) + ((((9 / 125 : ℝ) * ((f0 w) * (f6 w)) + (99 / 1000 : ℝ) * ((f0 w) * (f7 w))) + ((31 / 250 : ℝ) * ((f0 w) * (f8 w)) + ((243 / 1000 : ℝ) * ((f0 w) * (f10 w)) + (3 / 40 : ℝ) * ((f0 w) * (f15 w))))) + (((157 / 1000 : ℝ) * ((f0 w) * (f16 w)) + (153 / 1000 : ℝ) * ((f0 w) * (f20 w))) + ((1 / 50 : ℝ) * ((f0 w) * ((-(cut45 w)))) + ((1 / 100 : ℝ) * ((f1 w) * (f8 w)) + (397 / 1000 : ℝ) * ((f1 w) * (f10 w))))))) + (((((34 / 125 : ℝ) * ((f1 w) * (f15 w)) + (497 / 1000 : ℝ) * ((f1 w) * (f19 w))) + ((517 / 1000 : ℝ) * ((f1 w) * ((-(cut45 w)))) + ((621 / 1000 : ℝ) * ((f1 w) * (cut81 w)) + (7 / 200 : ℝ) * ((f4 w) * (f6 w))))) + (((7 / 1000 : ℝ) * ((f4 w) * (f7 w)) + (18 / 125 : ℝ) * ((f4 w) * (f8 w))) + ((237 / 1000 : ℝ) * ((f4 w) * (f10 w)) + ((207 / 1000 : ℝ) * ((f4 w) * (f19 w)) + (27 / 1000 : ℝ) * ((f4 w) * ((-(cut0 w)))))))) + ((((39 / 125 : ℝ) * ((f4 w) * ((-(cut45 w)))) + (17 / 125 : ℝ) * ((f4 w) * ((-(cut78 w))))) + ((39 / 125 : ℝ) * ((f4 w) * (cut81 w)) + ((467 / 1000 : ℝ) * ((f5 w) * (f10 w)) + (17 / 500 : ℝ) * ((f5 w) * (f14 w))))) + (((1 / 20 : ℝ) * ((f5 w) * (f15 w)) + ((623 / 1000 : ℝ) * ((f5 w) * (f19 w)) + (37 / 100 : ℝ) * ((f5 w) * ((-(cut45 w)))))) + ((17 / 500 : ℝ) * ((f5 w) * (cut76 w)) + ((33 / 1000 : ℝ) * ((f5 w) * ((-(cut78 w)))) + (57 / 100 : ℝ) * ((f5 w) * (cut81 w)))))))) + ((((((219 / 1000 : ℝ) * ((f6 w) * (f8 w)) + (101 / 1000 : ℝ) * ((f6 w) * (cut77 w))) + ((9 / 100 : ℝ) * ((f6 w) * (cut81 w)) + ((163 / 1000 : ℝ) * ((f7 w) * (f7 w)) + (173 / 1000 : ℝ) * ((f7 w) * (cut81 w))))) + (((49 / 200 : ℝ) * ((f8 w) * (f8 w)) + (91 / 1000 : ℝ) * ((f8 w) * ((-(cut45 w))))) + ((37 / 250 : ℝ) * ((f8 w) * (cut76 w)) + ((379 / 1000 : ℝ) * ((f9 w) * (f10 w)) + (17 / 40 : ℝ) * ((f9 w) * (f19 w)))))) + ((((9 / 40 : ℝ) * ((f9 w) * (cut81 w)) + (2 / 25 : ℝ) * ((f10 w) * (f10 w))) + ((43 / 1000 : ℝ) * ((f10 w) * (f14 w)) + ((11 / 125 : ℝ) * ((f10 w) * (f17 w)) + (369 / 1000 : ℝ) * ((f10 w) * (f19 w))))) + (((59 / 500 : ℝ) * ((f10 w) * ((-(cut79 w)))) + ((89 / 250 : ℝ) * ((f10 w) * (cut81 w)) + (11 / 125 : ℝ) * ((f12 w) * (f18 w)))) + ((17 / 100 : ℝ) * ((f14 w) * (f19 w)) + ((41 / 500 : ℝ) * ((f15 w) * (f18 w)) + (27 / 1000 : ℝ) * ((f15 w) * ((-(cut0 w))))))))) + (((((27 / 250 : ℝ) * ((f17 w) * (f19 w)) + (17 / 500 : ℝ) * ((f17 w) * ((-(cut45 w))))) + ((17 / 500 : ℝ) * ((f17 w) * (cut76 w)) + ((181 / 1000 : ℝ) * ((f19 w) * ((-(cut0 w)))) + (17 / 250 : ℝ) * ((f20 w) * ((-(cut0 w))))))) + (((13 / 1000 : ℝ) * ((f20 w) * (cut81 w)) + (39 / 1000 : ℝ) * (((-(cut0 w))) * ((-(cut45 w))))) + ((3 / 200 : ℝ) * (((-(cut0 w))) * (cut76 w)) + ((8 / 25 : ℝ) * (((-(cut0 w))) * (cut81 w)) + (157 / 1000 : ℝ) * (((-(cut45 w))) * ((-(cut80 w)))))))) + ((((17 / 250 : ℝ) * ((cut76 w) * ((-(cut80 w)))) + (61 / 1000 : ℝ) * ((cut77 w) * ((-(cut80 w))))) + ((3 / 200 : ℝ) * (((-(cut79 w))) * (cut81 w)) + ((211 / 64000 : ℝ) * (w 0 * w 0) + (143 / 32000 : ℝ) * (w 0 * w 1)))) + (((147 / 32000 : ℝ) * (w 0 * w 2) + ((123 / 32000 : ℝ) * (w 0 * w 3) + (131 / 32000 : ℝ) * (w 0 * w 4))) + ((143 / 32000 : ℝ) * (w 0 * w 5) + ((31 / 6400 : ℝ) * (w 0 * w 6) + (139 / 32000 : ℝ) * (w 0 * w 7)))))))) + (((((((203 / 32000 : ℝ) * (w 0 * w 8) + (19 / 6400 : ℝ) * (w 0 * w 9)) + ((143 / 32000 : ℝ) * (w 0 * w 10) + ((111 / 32000 : ℝ) * (w 0 * w 11) + (179 / 32000 : ℝ) * (w 0 * w 12)))) + (((3 / 2560 : ℝ) * (w 1 * w 1) + (143 / 32000 : ℝ) * (w 1 * w 2)) + ((151 / 32000 : ℝ) * (w 1 * w 3) + ((191 / 32000 : ℝ) * (w 1 * w 4) + (203 / 32000 : ℝ) * (w 1 * w 5))))) + ((((43 / 6400 : ℝ) * (w 1 * w 6) + (199 / 32000 : ℝ) * (w 1 * w 7)) + ((167 / 32000 : ℝ) * (w 1 * w 8) + ((123 / 32000 : ℝ) * (w 1 * w 9) + (203 / 32000 : ℝ) * (w 1 * w 10)))) + (((107 / 32000 : ℝ) * (w 1 * w 11) + (143 / 32000 : ℝ) * (w 1 * w 12)) + ((147 / 64000 : ℝ) * (w 2 * w 2) + ((31 / 6400 : ℝ) * (w 2 * w 3) + (163 / 32000 : ℝ) * (w 2 * w 4)))))) + (((((143 / 32000 : ℝ) * (w 2 * w 5) + (187 / 32000 : ℝ) * (w 2 * w 6)) + ((171 / 32000 : ℝ) * (w 2 * w 7) + ((139 / 32000 : ℝ) * (w 2 * w 8) + (159 / 32000 : ℝ) * (w 2 * w 9)))) + (((143 / 32000 : ℝ) * (w 2 * w 10) + (7 / 1280 : ℝ) * (w 2 * w 11)) + ((147 / 32000 : ℝ) * (w 2 * w 12) + ((163 / 64000 : ℝ) * (w 3 * w 3) + (171 / 32000 : ℝ) * (w 3 * w 4))))) + ((((119 / 32000 : ℝ) * (w 3 * w 5) + (163 / 32000 : ℝ) * (w 3 * w 6)) + ((147 / 32000 : ℝ) * (w 3 * w 7) + ((147 / 32000 : ℝ) * (w 3 * w 8) + (167 / 32000 : ℝ) * (w 3 * w 9)))) + (((151 / 32000 : ℝ) * (w 3 * w 10) + ((183 / 32000 : ℝ) * (w 3 * w 11) + (31 / 6400 : ℝ) * (w 3 * w 12))) + ((5811 / 64000 : ℝ) * (w 4 * w 4) + ((19 / 6400 : ℝ) * (w 4 * w 5) + (139 / 32000 : ℝ) * (w 4 * w 6))))))) + ((((((31 / 6400 : ℝ) * (w 4 * w 7) + (123 / 32000 : ℝ) * (w 4 * w 8)) + ((207 / 32000 : ℝ) * (w 4 * w 9) + ((127 / 32000 : ℝ) * (w 4 * w 10) + (191 / 32000 : ℝ) * (w 4 * w 11)))) + (((131 / 32000 : ℝ) * (w 4 * w 12) + (139 / 64000 : ℝ) * (w 5 * w 5)) + ((151 / 32000 : ℝ) * (w 5 * w 6) + ((103 / 32000 : ℝ) * (w 5 * w 7) + (27 / 6400 : ℝ) * (w 5 * w 8))))) + ((((187 / 32000 : ℝ) * (w 5 * w 9) + (107 / 32000 : ℝ) * (w 5 * w 10)) + ((203 / 32000 : ℝ) * (w 5 * w 11) + ((143 / 32000 : ℝ) * (w 5 * w 12) + (99 / 64000 : ℝ) * (w 6 * w 6)))) + (((147 / 32000 : ℝ) * (w 6 * w 7) + ((23 / 6400 : ℝ) * (w 6 * w 8) + (167 / 32000 : ℝ) * (w 6 * w 9))) + ((151 / 32000 : ℝ) * (w 6 * w 10) + ((119 / 32000 : ℝ) * (w 6 * w 11) + (31 / 6400 : ℝ) * (w 6 * w 12)))))) + (((((131 / 64000 : ℝ) * (w 7 * w 7) + (131 / 32000 : ℝ) * (w 7 * w 8)) + ((43 / 6400 : ℝ) * (w 7 * w 9) + ((27 / 6400 : ℝ) * (w 7 * w 10) + (167 / 32000 : ℝ) * (w 7 * w 11)))) + (((139 / 32000 : ℝ) * (w 7 * w 12) + (39 / 12800 : ℝ) * (w 8 * w 8)) + ((119 / 32000 : ℝ) * (w 8 * w 9) + ((27 / 6400 : ℝ) * (w 8 * w 10) + (27 / 6400 : ℝ) * (w 8 * w 11))))) + ((((171 / 32000 : ℝ) * (w 8 * w 12) + (171 / 64000 : ℝ) * (w 9 * w 9)) + ((187 / 32000 : ℝ) * (w 9 * w 10) + ((123 / 32000 : ℝ) * (w 9 * w 11) + (127 / 32000 : ℝ) * (w 9 * w 12)))) + (((2699 / 64000 : ℝ) * (w 10 * w 10) + ((47 / 6400 : ℝ) * (w 10 * w 11) + (111 / 32000 : ℝ) * (w 10 * w 12))) + ((3 / 2560 : ℝ) * (w 11 * w 11) + ((207 / 32000 : ℝ) * (w 11 * w 12) + (147 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h18)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h21)) (mul_nonneg (by norm_num) (mul_nonneg h9 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h39)) (mul_nonneg (by norm_num) (mul_nonneg h12 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (mul_nonneg (by norm_num) (mul_nonneg h13 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h29)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h28)) (mul_nonneg (by norm_num) (mul_nonneg h14 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h20)) (mul_nonneg (by norm_num) (mul_nonneg h17 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (mul_nonneg (by norm_num) (mul_nonneg h18 h41)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (mul_nonneg (by norm_num) (mul_nonneg h20 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h21)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (mul_nonneg (by norm_num) (mul_nonneg h25 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h41)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, cut81, take079_0, take079_1, take079_2, take079_3, take079_4, take079_5, take079_6, take079_7, take079_8, take079_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take079_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take079_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take079_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take079_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take079_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take079_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take079_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take079_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take079_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take079_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell079
end E128Session82f0.QFull
