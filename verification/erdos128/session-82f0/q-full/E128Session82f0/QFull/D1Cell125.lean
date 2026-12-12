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

def take125_0 (w : W) : W := fun i => match i.val with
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

def take125_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take125_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 11)))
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

def take125_3 (w : W) : W := fun i => match i.val with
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

def take125_4 (w : W) : W := fun i => match i.val with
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

def take125_5 (w : W) : W := fun i => match i.val with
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

def take125_6 (w : W) : W := fun i => match i.val with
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

def take125_7 (w : W) : W := fun i => match i.val with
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

def take125_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take125_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take125_10 (w : W) : W := fun i => match i.val with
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

def take125_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))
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

theorem cell125 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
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
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ cut121 w)
    (_h41 : 0 ≤ (-(cut122 w)))
    (h42 : 0 ≤ (-(cut123 w)))
    (h43 : 0 ≤ (-(cut125 w)))
    (h44 : 0 ≤ cut126 w) : Good w := by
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
      0 ≤ ((-(cut125 w)) + w 11) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap0 : ∀ i, 0 ≤ take125_0 w i ∧ take125_0 w i ≤ w i := by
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
  have mass0 : mass (take125_0 w) = mass w / 2 := by
    norm_num [mass, take125_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi1 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut123 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap1 : ∀ i, 0 ≤ take125_1 w i ∧ take125_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take125_1 w) = mass w / 2 := by
    norm_num [mass, take125_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut121 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi2 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap2 : ∀ i, 0 ≤ take125_2 w i ∧ take125_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take125_2 w) = mass w / 2 := by
    norm_num [mass, take125_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut126 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi3 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap3 : ∀ i, 0 ≤ take125_3 w i ∧ take125_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take125_3 w) = mass w / 2 := by
    norm_num [mass, take125_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut76 w)) + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap4 : ∀ i, 0 ≤ take125_4 w i ∧ take125_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take125_4 w) = mass w / 2 := by
    norm_num [mass, take125_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap5 : ∀ i, 0 ≤ take125_5 w i ∧ take125_5 w i ≤ w i := by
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
  have mass5 : mass (take125_5 w) = mass w / 2 := by
    norm_num [mass, take125_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap6 : ∀ i, 0 ≤ take125_6 w i ∧ take125_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take125_6 w) = mass w / 2 := by
    norm_num [mass, take125_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap7 : ∀ i, 0 ≤ take125_7 w i ∧ take125_7 w i ≤ w i := by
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
  have mass7 : mass (take125_7 w) = mass w / 2 := by
    norm_num [mass, take125_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi8 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut121 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap8 : ∀ i, 0 ≤ take125_8 w i ∧ take125_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take125_8 w) = mass w / 2 := by
    norm_num [mass, take125_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f14 w + f18 w)) + (f19 w + ((-(cut84 w)) + (-(cut125 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut125 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap9 : ∀ i, 0 ≤ take125_9 w i ∧ take125_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take125_9 w) = mass w / 2 := by
    norm_num [mass, take125_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut123 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi10 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap10 : ∀ i, 0 ≤ take125_10 w i ∧ take125_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take125_10 w) = mass w / 2 := by
    norm_num [mass, take125_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut123 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi11 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap11 : ∀ i, 0 ≤ take125_11 w i ∧ take125_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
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
  have mass11 : mass (take125_11 w) = mass w / 2 := by
    norm_num [mass, take125_11] ; ring
  have square0 : 0 ≤ (41 / 1000000 : ℝ) * (((((6 * (w 0) + (-5) * (w 1)) + (5 * (w 2) + ((-4) * (w 3) + 3 * (w 4)))) + (((-5) * (w 5) + 6 * (w 6)) + ((-2) * (w 7) + ((-4) * (w 8) + 5 * (w 10)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (61 / 200000 : ℝ) * (((((8 * (w 0) + ((-6) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + (4 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + (-5) * (w 8))) + (w 9 + (7 * (w 10) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1243 / 250000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + w 6) + ((-(w 8)) + w 10)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((27097 / 200000 : ℝ) * (energy (take125_0 w)) + ((10977 / 1000000 : ℝ) * (energy (take125_1 w)) + (13129 / 250000 : ℝ) * (energy (take125_2 w)))) + ((28709 / 1000000 : ℝ) * (energy (take125_3 w)) + ((37477 / 1000000 : ℝ) * (energy (take125_4 w)) + (81111 / 1000000 : ℝ) * (energy (take125_5 w))))) + (((92999 / 500000 : ℝ) * (energy (take125_6 w)) + ((22111 / 100000 : ℝ) * (energy (take125_7 w)) + (53923 / 1000000 : ℝ) * (energy (take125_8 w)))) + ((17181 / 1000000 : ℝ) * (energy (take125_9 w)) + ((46717 / 1000000 : ℝ) * (energy (take125_10 w)) + (32199 / 250000 : ℝ) * (energy (take125_11 w)))))) := by
    calc
      0 ≤ ((((((((45137 / 125000 : ℝ) * ((w 2) * (f2 w)) + (361239 / 1000000 : ℝ) * ((w 2) * (f10 w))) + ((60091 / 1000000 : ℝ) * ((w 2) * (f12 w)) + ((37413 / 250000 : ℝ) * ((w 2) * (f13 w)) + (663257 / 1000000 : ℝ) * ((w 2) * (f19 w))))) + (((39971 / 1000000 : ℝ) * ((w 2) * ((-(cut45 w)))) + (82423 / 1000000 : ℝ) * ((w 2) * (cut121 w))) + ((47527 / 1000000 : ℝ) * ((w 2) * (cut126 w)) + ((10291 / 200000 : ℝ) * ((w 4) * (f2 w)) + (163891 / 1000000 : ℝ) * ((w 4) * (f10 w)))))) + ((((7743 / 500000 : ℝ) * ((w 4) * (f19 w)) + (883 / 10000 : ℝ) * ((w 4) * ((-(cut84 w))))) + ((31377 / 500000 : ℝ) * ((w 5) * (f2 w)) + ((122923 / 1000000 : ℝ) * ((w 5) * (f12 w)) + (8543 / 62500 : ℝ) * ((w 5) * (f14 w))))) + (((29689 / 500000 : ℝ) * ((w 5) * (f20 w)) + ((101331 / 1000000 : ℝ) * ((w 5) * ((-(cut123 w)))) + (21963 / 500000 : ℝ) * ((f0 w) * (f20 w)))) + ((59353 / 250000 : ℝ) * ((f1 w) * (f2 w)) + ((20993 / 500000 : ℝ) * ((f1 w) * (f4 w)) + (45069 / 1000000 : ℝ) * ((f1 w) * (f20 w))))))) + (((((91337 / 1000000 : ℝ) * ((f1 w) * ((-(cut123 w)))) + (51953 / 1000000 : ℝ) * ((f1 w) * ((-(cut125 w))))) + ((137593 / 1000000 : ℝ) * ((f2 w) * (f2 w)) + ((154729 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + (202149 / 1000000 : ℝ) * ((f2 w) * (f5 w))))) + (((557127 / 1000000 : ℝ) * ((f2 w) * (f10 w)) + (6191 / 100000 : ℝ) * ((f2 w) * (f19 w))) + ((64203 / 500000 : ℝ) * ((f2 w) * (f20 w)) + ((261177 / 1000000 : ℝ) * ((f2 w) * ((-(cut84 w)))) + (1789 / 100000 : ℝ) * ((f2 w) * ((-(cut125 w)))))))) + ((((8723 / 500000 : ℝ) * ((f3 w) * (f20 w)) + (13679 / 250000 : ℝ) * ((f4 w) * (f10 w))) + ((106671 / 1000000 : ℝ) * ((f4 w) * (f13 w)) + ((12189 / 500000 : ℝ) * ((f4 w) * ((-(cut84 w)))) + (17361 / 200000 : ℝ) * ((f4 w) * (cut126 w))))) + (((60511 / 200000 : ℝ) * ((f5 w) * (f10 w)) + ((26601 / 500000 : ℝ) * ((f5 w) * (f14 w)) + (56859 / 500000 : ℝ) * ((f5 w) * (f19 w)))) + ((273713 / 1000000 : ℝ) * ((f5 w) * (f20 w)) + ((13013 / 500000 : ℝ) * ((f5 w) * ((-(cut45 w)))) + (147683 / 500000 : ℝ) * ((f5 w) * ((-(cut84 w)))))))))) + ((((((72731 / 500000 : ℝ) * ((f5 w) * ((-(cut123 w)))) + (20981 / 250000 : ℝ) * ((f6 w) * (f13 w))) + ((8103 / 1000000 : ℝ) * ((f6 w) * (f16 w)) + ((7427 / 200000 : ℝ) * ((f6 w) * (f19 w)) + (29961 / 500000 : ℝ) * ((f6 w) * ((-(cut84 w))))))) + (((2579 / 1000000 : ℝ) * ((f6 w) * (cut121 w)) + (943 / 25000 : ℝ) * ((f6 w) * ((-(cut123 w))))) + ((25681 / 500000 : ℝ) * ((f6 w) * ((-(cut125 w)))) + ((18057 / 31250 : ℝ) * ((f10 w) * (f10 w)) + (45893 / 250000 : ℝ) * ((f10 w) * (f14 w)))))) + ((((17059 / 1000000 : ℝ) * ((f10 w) * (f15 w)) + (202729 / 1000000 : ℝ) * ((f10 w) * (f19 w))) + ((233659 / 500000 : ℝ) * ((f10 w) * ((-(cut84 w)))) + ((130843 / 1000000 : ℝ) * ((f12 w) * (f15 w)) + (843 / 125000 : ℝ) * ((f13 w) * (f13 w))))) + (((9187 / 62500 : ℝ) * ((f13 w) * (f17 w)) + ((133251 / 1000000 : ℝ) * ((f13 w) * ((-(cut125 w)))) + (2669 / 25000 : ℝ) * ((f14 w) * ((-(cut84 w)))))) + ((18631 / 250000 : ℝ) * ((f14 w) * ((-(cut125 w)))) + ((10681 / 250000 : ℝ) * ((f15 w) * (f19 w)) + (87639 / 500000 : ℝ) * ((f15 w) * (cut126 w))))))) + (((((779 / 200000 : ℝ) * ((f16 w) * (f20 w)) + (148183 / 1000000 : ℝ) * ((f19 w) * (f19 w))) + ((36377 / 250000 : ℝ) * ((f19 w) * (f20 w)) + ((79723 / 1000000 : ℝ) * ((f19 w) * ((-(cut123 w)))) + (247629 / 1000000 : ℝ) * ((f19 w) * ((-(cut125 w))))))) + (((106979 / 500000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((249809 / 1000000 : ℝ) * ((f20 w) * ((-(cut84 w)))) + (48579 / 125000 : ℝ) * ((f20 w) * ((-(cut125 w)))))) + ((223 / 10000 : ℝ) * (((-(cut76 w))) * (cut126 w)) + ((15053 / 100000 : ℝ) * (((-(cut84 w))) * ((-(cut84 w)))) + (46393 / 1000000 : ℝ) * (((-(cut119 w))) * ((-(cut123 w)))))))) + ((((186809 / 1000000 : ℝ) * (((-(cut123 w))) * (cut126 w)) + (186919 / 1000000 : ℝ) * (((-(cut125 w))) * (cut126 w))) + ((41 / 1000000 : ℝ) * (((((6 * (w 0) + (-5) * (w 1)) + (5 * (w 2) + ((-4) * (w 3) + 3 * (w 4)))) + (((-5) * (w 5) + 6 * (w 6)) + ((-2) * (w 7) + ((-4) * (w 8) + 5 * (w 10)))))) ^ 2) + ((61 / 200000 : ℝ) * (((((8 * (w 0) + ((-6) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + (4 * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + ((-2) * (w 7) + (-5) * (w 8))) + (w 9 + (7 * (w 10) + w 12))))) ^ 2) + (1243 / 250000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + w 6) + ((-(w 8)) + w 10)))) ^ 2)))) + (((3483 / 16000000 : ℝ) * (w 0 * w 0) + ((381 / 800000 : ℝ) * (w 0 * w 1) + (3531 / 8000000 : ℝ) * (w 0 * w 2))) + ((1891 / 4000000 : ℝ) * (w 0 * w 3) + ((447 / 1000000 : ℝ) * (w 0 * w 4) + (3827 / 8000000 : ℝ) * (w 0 * w 5)))))))) + (((((((3487 / 8000000 : ℝ) * (w 0 * w 6) + (1859 / 4000000 : ℝ) * (w 0 * w 7)) + ((1897 / 4000000 : ℝ) * (w 0 * w 8) + ((913 / 2000000 : ℝ) * (w 0 * w 9) + (1751 / 4000000 : ℝ) * (w 0 * w 10)))) + (((367 / 800000 : ℝ) * (w 0 * w 11) + (3653 / 8000000 : ℝ) * (w 0 * w 12)) + ((3561 / 16000000 : ℝ) * (w 1 * w 1) + ((1897 / 4000000 : ℝ) * (w 1 * w 2) + (3581 / 8000000 : ℝ) * (w 1 * w 3))))) + ((((3743 / 8000000 : ℝ) * (w 1 * w 4) + (1769 / 4000000 : ℝ) * (w 1 * w 5)) + ((1907 / 4000000 : ℝ) * (w 1 * w 6) + ((3637 / 8000000 : ℝ) * (w 1 * w 7) + (717 / 1600000 : ℝ) * (w 1 * w 8)))) + (((3691 / 8000000 : ℝ) * (w 1 * w 9) + ((3789 / 8000000 : ℝ) * (w 1 * w 10) + (3661 / 8000000 : ℝ) * (w 1 * w 11))) + ((921 / 2000000 : ℝ) * (w 1 * w 12) + ((3579 / 16000000 : ℝ) * (w 2 * w 2) + (1883 / 4000000 : ℝ) * (w 2 * w 3)))))) + (((((449 / 1000000 : ℝ) * (w 2 * w 4) + (3779 / 8000000 : ℝ) * (w 2 * w 5)) + ((3511 / 8000000 : ℝ) * (w 2 * w 6) + ((1851 / 4000000 : ℝ) * (w 2 * w 7) + (1877 / 4000000 : ℝ) * (w 2 * w 8)))) + (((917 / 2000000 : ℝ) * (w 2 * w 9) + (1767 / 4000000 : ℝ) * (w 2 * w 10)) + ((367 / 800000 : ℝ) * (w 2 * w 11) + ((3661 / 8000000 : ℝ) * (w 2 * w 12) + (717 / 3200000 : ℝ) * (w 3 * w 3))))) + ((((3723 / 8000000 : ℝ) * (w 3 * w 4) + (1783 / 4000000 : ℝ) * (w 3 * w 5)) + ((1893 / 4000000 : ℝ) * (w 3 * w 6) + ((3641 / 8000000 : ℝ) * (w 3 * w 7) + (3597 / 8000000 : ℝ) * (w 3 * w 8)))) + (((3687 / 8000000 : ℝ) * (w 3 * w 9) + ((3777 / 8000000 : ℝ) * (w 3 * w 10) + (3673 / 8000000 : ℝ) * (w 3 * w 11))) + ((461 / 1000000 : ℝ) * (w 3 * w 12) + ((3621 / 16000000 : ℝ) * (w 4 * w 4) + (469 / 1000000 : ℝ) * (w 4 * w 5))))))) + ((((((893 / 2000000 : ℝ) * (w 4 * w 6) + (3691 / 8000000 : ℝ) * (w 4 * w 7)) + ((3727 / 8000000 : ℝ) * (w 4 * w 8) + ((3657 / 8000000 : ℝ) * (w 4 * w 9) + (719 / 1600000 : ℝ) * (w 4 * w 10)))) + (((147 / 320000 : ℝ) * (w 4 * w 11) + (1829 / 4000000 : ℝ) * (w 4 * w 12)) + ((3531 / 16000000 : ℝ) * (w 5 * w 5) + ((3831 / 8000000 : ℝ) * (w 5 * w 6) + (363 / 800000 : ℝ) * (w 5 * w 7))))) + ((((1781 / 4000000 : ℝ) * (w 5 * w 8) + (921 / 2000000 : ℝ) * (w 5 * w 9)) + ((1911 / 4000000 : ℝ) * (w 5 * w 10) + ((1831 / 4000000 : ℝ) * (w 5 * w 11) + (737 / 1600000 : ℝ) * (w 5 * w 12)))) + (((3491 / 16000000 : ℝ) * (w 6 * w 6) + ((1853 / 4000000 : ℝ) * (w 6 * w 7) + (379 / 800000 : ℝ) * (w 6 * w 8))) + ((91 / 200000 : ℝ) * (w 6 * w 9) + ((1753 / 4000000 : ℝ) * (w 6 * w 10) + (1833 / 4000000 : ℝ) * (w 6 * w 11)))))) + (((((3649 / 8000000 : ℝ) * (w 6 * w 12) + (3649 / 16000000 : ℝ) * (w 7 * w 7)) + ((3637 / 8000000 : ℝ) * (w 7 * w 8) + ((3671 / 8000000 : ℝ) * (w 7 * w 9) + (3713 / 8000000 : ℝ) * (w 7 * w 10)))) + (((3673 / 8000000 : ℝ) * (w 7 * w 11) + ((23 / 50000 : ℝ) * (w 7 * w 12) + (3593 / 16000000 : ℝ) * (w 8 * w 8))) + ((147 / 320000 : ℝ) * (w 8 * w 9) + ((3773 / 8000000 : ℝ) * (w 8 * w 10) + (3669 / 8000000 : ℝ) * (w 8 * w 11))))) + ((((919 / 2000000 : ℝ) * (w 8 * w 12) + (3677 / 16000000 : ℝ) * (w 9 * w 9)) + ((3647 / 8000000 : ℝ) * (w 9 * w 10) + ((3663 / 8000000 : ℝ) * (w 9 * w 11) + (367 / 800000 : ℝ) * (w 9 * w 12)))) + (((3537 / 16000000 : ℝ) * (w 10 * w 10) + ((733 / 1600000 : ℝ) * (w 10 * w 11) + (57 / 125000 : ℝ) * (w 10 * w 12))) + ((3681 / 16000000 : ℝ) * (w 11 * w 11) + ((229 / 500000 : ℝ) * (w 11 * w 12) + (3663 / 16000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h26)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h35)) (mul_nonneg (by norm_num) (mul_nonneg h2 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h42)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h17)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h27)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h42)) (mul_nonneg (by norm_num) (mul_nonneg h19 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h26 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h43)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (mul_nonneg (by norm_num) (mul_nonneg h28 h44))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h38 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h44)) (mul_nonneg (by norm_num) (mul_nonneg h43 h44))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126, take125_0, take125_1, take125_2, take125_3, take125_4, take125_5, take125_6, take125_7, take125_8, take125_9, take125_10, take125_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take125_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take125_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take125_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take125_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take125_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take125_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take125_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take125_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take125_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take125_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take125_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take125_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell125
end E128Session82f0.QFull
