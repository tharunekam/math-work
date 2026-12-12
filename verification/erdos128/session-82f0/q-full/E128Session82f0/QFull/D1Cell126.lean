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

def take126_0 (w : W) : W := fun i => match i.val with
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

def take126_1 (w : W) : W := fun i => match i.val with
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

def take126_2 (w : W) : W := fun i => match i.val with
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

def take126_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take126_4 (w : W) : W := fun i => match i.val with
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

def take126_5 (w : W) : W := fun i => match i.val with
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

def take126_6 (w : W) : W := fun i => match i.val with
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

def take126_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take126_8 (w : W) : W := fun i => match i.val with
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

def take126_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take126_10 (w : W) : W := fun i => match i.val with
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

def take126_11 (w : W) : W := fun i => match i.val with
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

def take126_12 (w : W) : W := fun i => match i.val with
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

def take126_13 (w : W) : W := fun i => match i.val with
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

def take126_14 (w : W) : W := fun i => match i.val with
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

theorem cell126 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ (-(cut119 w)))
    (_h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ cut121 w)
    (h41 : 0 ≤ (-(cut122 w)))
    (h42 : 0 ≤ (-(cut123 w)))
    (h43 : 0 ≤ (-(cut125 w)))
    (h44 : 0 ≤ (-(cut126 w))) : Good w := by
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
  have cap0 : ∀ i, 0 ≤ take126_0 w i ∧ take126_0 w i ≤ w i := by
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
  have mass0 : mass (take126_0 w) = mass w / 2 := by
    norm_num [mass, take126_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f6 w)) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f18 w))) + (((1 / 2 : ℝ) * ((-(cut84 w))) + (1 / 2 : ℝ) * (cut121 w)) + ((1 / 2 : ℝ) * ((-(cut126 w))) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut126 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap1 : ∀ i, 0 ≤ take126_1 w i ∧ take126_1 w i ≤ w i := by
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
  have mass1 : mass (take126_1 w) = mass w / 2 := by
    norm_num [mass, take126_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((-(cut84 w)) + ((-(cut119 w)) + (-(cut125 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap2 : ∀ i, 0 ≤ take126_2 w i ∧ take126_2 w i ≤ w i := by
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
  have mass2 : mass (take126_2 w) = mass w / 2 := by
    norm_num [mass, take126_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut125 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f14 w + f18 w)) + (f19 w + ((-(cut84 w)) + (-(cut125 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap3 : ∀ i, 0 ≤ take126_3 w i ∧ take126_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take126_3 w) = mass w / 2 := by
    norm_num [mass, take126_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f19 w)) + ((-(cut45 w)) + ((-(cut84 w)) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut126 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap4 : ∀ i, 0 ≤ take126_4 w i ∧ take126_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take126_4 w) = mass w / 2 := by
    norm_num [mass, take126_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap5 : ∀ i, 0 ≤ take126_5 w i ∧ take126_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take126_5 w) = mass w / 2 := by
    norm_num [mass, take126_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap6 : ∀ i, 0 ≤ take126_6 w i ∧ take126_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take126_6 w) = mass w / 2 := by
    norm_num [mass, take126_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi7 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f18 w + ((-(cut76 w)) + (-(cut126 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap7 : ∀ i, 0 ≤ take126_7 w i ∧ take126_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass7 : mass (take126_7 w) = mass w / 2 := by
    norm_num [mass, take126_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap8 : ∀ i, 0 ≤ take126_8 w i ∧ take126_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take126_8 w) = mass w / 2 := by
    norm_num [mass, take126_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap9 : ∀ i, 0 ≤ take126_9 w i ∧ take126_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take126_9 w) = mass w / 2 := by
    norm_num [mass, take126_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap10 : ∀ i, 0 ≤ take126_10 w i ∧ take126_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take126_10 w) = mass w / 2 := by
    norm_num [mass, take126_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi11 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut121 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap11 : ∀ i, 0 ≤ take126_11 w i ∧ take126_11 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take126_11 w) = mass w / 2 := by
    norm_num [mass, take126_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f18 w)) + ((f19 w + (-(cut84 w))) + ((-(cut126 w)) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut125 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap12 : ∀ i, 0 ≤ take126_12 w i ∧ take126_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take126_12 w) = mass w / 2 := by
    norm_num [mass, take126_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut123 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi13 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap13 : ∀ i, 0 ≤ take126_13 w i ∧ take126_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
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
  have mass13 : mass (take126_13 w) = mass w / 2 := by
    norm_num [mass, take126_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut123 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have hi14 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + ((1 / 2 : ℝ) * (f10 w) + ((1 / 4 : ℝ) * (f18 w) + (1 / 2 : ℝ) * (f19 w)))) + (((1 / 4 : ℝ) * (f20 w) + (1 / 2 : ℝ) * ((-(cut84 w)))) + ((1 / 2 : ℝ) * ((-(cut125 w))) + ((3 / 4 : ℝ) * ((-(cut126 w))) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126] ; ring
  have cap14 : ∀ i, 0 ≤ take126_14 w i ∧ take126_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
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
  have mass14 : mass (take126_14 w) = mass w / 2 := by
    norm_num [mass, take126_14] ; ring
  have square0 : 0 ≤ (71 / 100000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + (-3) * (w 3))) + ((w 4 + (-2) * (w 5)) + (3 * (w 6) + ((-2) * (w 8) + 2 * (w 10)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (161 / 50000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + (-2) * (w 3))) + ((w 4 + (-2) * (w 5)) + (2 * (w 6) + ((-(w 8)) + w 10))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((5341 / 25000 : ℝ) * (energy (take126_0 w)) + ((3057 / 100000 : ℝ) * (energy (take126_1 w)) + (4911 / 100000 : ℝ) * (energy (take126_2 w)))) + (((11593 / 100000 : ℝ) * (energy (take126_3 w)) + (191 / 1250 : ℝ) * (energy (take126_4 w))) + ((249 / 100000 : ℝ) * (energy (take126_5 w)) + (649 / 100000 : ℝ) * (energy (take126_6 w))))) + ((((399 / 100000 : ℝ) * (energy (take126_7 w)) + (3467 / 100000 : ℝ) * (energy (take126_8 w))) + ((777 / 100000 : ℝ) * (energy (take126_9 w)) + (13077 / 100000 : ℝ) * (energy (take126_10 w)))) + (((609 / 10000 : ℝ) * (energy (take126_11 w)) + (2491 / 20000 : ℝ) * (energy (take126_12 w))) + ((3467 / 100000 : ℝ) * (energy (take126_13 w)) + (633 / 20000 : ℝ) * (energy (take126_14 w)))))) := by
    calc
      0 ≤ ((((((((711 / 20000 : ℝ) * ((w 0) * ((-(cut123 w)))) + (6129 / 25000 : ℝ) * ((w 1) * (f2 w))) + ((213 / 25000 : ℝ) * ((w 2) * (f18 w)) + ((10947 / 50000 : ℝ) * ((w 2) * (f19 w)) + (1751 / 100000 : ℝ) * ((w 2) * ((-(cut84 w))))))) + (((1071 / 25000 : ℝ) * ((w 2) * (cut121 w)) + (2109 / 100000 : ℝ) * ((w 4) * (f10 w))) + ((81 / 2500 : ℝ) * ((w 4) * ((-(cut84 w)))) + ((11347 / 50000 : ℝ) * ((w 5) * (f2 w)) + (3861 / 100000 : ℝ) * ((w 5) * ((-(cut123 w)))))))) + ((((161 / 3125 : ℝ) * ((w 12) * (f20 w)) + (729 / 6250 : ℝ) * ((f0 w) * (f2 w))) + ((1929 / 50000 : ℝ) * ((f0 w) * (f20 w)) + ((2689 / 25000 : ℝ) * ((f1 w) * (f2 w)) + (359 / 100000 : ℝ) * ((f1 w) * (f20 w))))) + (((561 / 50000 : ℝ) * ((f1 w) * ((-(cut123 w)))) + (1521 / 25000 : ℝ) * ((f1 w) * ((-(cut125 w))))) + ((31 / 6250 : ℝ) * ((f1 w) * ((-(cut126 w)))) + ((4963 / 100000 : ℝ) * ((f2 w) * (f9 w)) + (1219 / 6250 : ℝ) * ((f2 w) * (f10 w))))))) + (((((256 / 3125 : ℝ) * ((f2 w) * (f11 w)) + (4477 / 50000 : ℝ) * ((f2 w) * (f14 w))) + ((7347 / 50000 : ℝ) * ((f2 w) * (f17 w)) + ((6167 / 50000 : ℝ) * ((f2 w) * (f19 w)) + (2331 / 50000 : ℝ) * ((f2 w) * (cut121 w))))) + (((303 / 10000 : ℝ) * ((f4 w) * (f10 w)) + (981 / 100000 : ℝ) * ((f4 w) * (f13 w))) + ((331 / 100000 : ℝ) * ((f5 w) * (f20 w)) + ((71 / 20000 : ℝ) * ((f5 w) * ((-(cut45 w)))) + (6969 / 100000 : ℝ) * ((f5 w) * ((-(cut123 w)))))))) + ((((709 / 25000 : ℝ) * ((f6 w) * (f6 w)) + (639 / 50000 : ℝ) * ((f6 w) * (f17 w))) + ((1361 / 50000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + ((5769 / 25000 : ℝ) * ((f6 w) * ((-(cut84 w)))) + (2529 / 20000 : ℝ) * ((f6 w) * (cut121 w))))) + (((3997 / 100000 : ℝ) * ((f6 w) * ((-(cut123 w)))) + ((4591 / 20000 : ℝ) * ((f6 w) * ((-(cut125 w)))) + (49771 / 100000 : ℝ) * ((f10 w) * (f10 w)))) + ((12839 / 50000 : ℝ) * ((f10 w) * (f15 w)) + ((1991 / 50000 : ℝ) * ((f10 w) * (f19 w)) + (89 / 12500 : ℝ) * ((f10 w) * (f20 w)))))))) + ((((((5029 / 25000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (3127 / 20000 : ℝ) * ((f10 w) * ((-(cut84 w))))) + ((7139 / 50000 : ℝ) * ((f10 w) * ((-(cut123 w)))) + ((6233 / 50000 : ℝ) * ((f10 w) * ((-(cut126 w)))) + (4037 / 100000 : ℝ) * ((f11 w) * ((-(cut84 w))))))) + (((5787 / 50000 : ℝ) * ((f12 w) * (f15 w)) + (987 / 10000 : ℝ) * ((f12 w) * ((-(cut126 w))))) + ((403 / 5000 : ℝ) * ((f13 w) * (f17 w)) + ((1181 / 12500 : ℝ) * ((f13 w) * ((-(cut125 w)))) + (3083 / 25000 : ℝ) * ((f13 w) * ((-(cut126 w)))))))) + ((((3039 / 100000 : ℝ) * ((f14 w) * (f18 w)) + (2307 / 50000 : ℝ) * ((f14 w) * (cut121 w))) + ((4293 / 25000 : ℝ) * ((f14 w) * ((-(cut125 w)))) + ((3523 / 50000 : ℝ) * ((f15 w) * ((-(cut84 w)))) + (1639 / 100000 : ℝ) * ((f18 w) * (f18 w))))) + (((3591 / 100000 : ℝ) * ((f18 w) * (f20 w)) + (9053 / 100000 : ℝ) * ((f18 w) * ((-(cut123 w))))) + ((1057 / 6250 : ℝ) * ((f19 w) * (f19 w)) + ((4443 / 100000 : ℝ) * ((f19 w) * (f20 w)) + (14283 / 50000 : ℝ) * ((f19 w) * (cut121 w))))))) + (((((26237 / 100000 : ℝ) * ((f19 w) * ((-(cut123 w)))) + (12443 / 50000 : ℝ) * ((f19 w) * ((-(cut126 w))))) + ((729 / 10000 : ℝ) * ((f20 w) * ((-(cut122 w)))) + ((244 / 3125 : ℝ) * ((f20 w) * ((-(cut125 w)))) + (5433 / 100000 : ℝ) * ((f20 w) * ((-(cut126 w))))))) + (((641 / 100000 : ℝ) * (((-(cut84 w))) * ((-(cut122 w)))) + (3481 / 50000 : ℝ) * (((-(cut84 w))) * ((-(cut123 w))))) + ((38839 / 100000 : ℝ) * (((-(cut84 w))) * ((-(cut126 w)))) + ((18009 / 100000 : ℝ) * (((-(cut119 w))) * ((-(cut123 w)))) + (1663 / 50000 : ℝ) * ((cut121 w) * ((-(cut126 w)))))))) + ((((8541 / 100000 : ℝ) * (((-(cut125 w))) * ((-(cut126 w)))) + (71 / 100000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + (-3) * (w 3))) + ((w 4 + (-2) * (w 5)) + (3 * (w 6) + ((-2) * (w 8) + 2 * (w 10)))))) ^ 2)) + ((161 / 50000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + (-2) * (w 3))) + ((w 4 + (-2) * (w 5)) + (2 * (w 6) + ((-(w 8)) + w 10))))) ^ 2) + ((143 / 1280000 : ℝ) * (w 0 * w 0) + (503 / 3200000 : ℝ) * (w 0 * w 1)))) + (((1115903 / 3200000 : ℝ) * (w 0 * w 2) + ((71 / 640000 : ℝ) * (w 0 * w 3) + (579 / 3200000 : ℝ) * (w 0 * w 4))) + ((307 / 3200000 : ℝ) * (w 0 * w 5) + ((587 / 3200000 : ℝ) * (w 0 * w 6) + (483 / 3200000 : ℝ) * (w 0 * w 7)))))))) + (((((((411 / 3200000 : ℝ) * (w 0 * w 8) + (583 / 3200000 : ℝ) * (w 0 * w 9)) + ((543 / 3200000 : ℝ) * (w 0 * w 10) + ((527 / 3200000 : ℝ) * (w 0 * w 11) + (467 / 3200000 : ℝ) * (w 0 * w 12)))) + (((547 / 6400000 : ℝ) * (w 1 * w 1) + (459 / 3200000 : ℝ) * (w 1 * w 2)) + ((591 / 3200000 : ℝ) * (w 1 * w 3) + ((99 / 640000 : ℝ) * (w 1 * w 4) + (543 / 3200000 : ℝ) * (w 1 * w 5))))) + ((((471 / 3200000 : ℝ) * (w 1 * w 6) + (99 / 640000 : ℝ) * (w 1 * w 7)) + ((519 / 3200000 : ℝ) * (w 1 * w 8) + ((563 / 3200000 : ℝ) * (w 1 * w 9) + (459 / 3200000 : ℝ) * (w 1 * w 10)))) + (((507 / 3200000 : ℝ) * (w 1 * w 11) + (511 / 3200000 : ℝ) * (w 1 * w 12)) + ((627 / 6400000 : ℝ) * (w 2 * w 2) + ((247287 / 3200000 : ℝ) * (w 2 * w 3) + (599 / 3200000 : ℝ) * (w 2 * w 4)))))) + (((((391 / 3200000 : ℝ) * (w 2 * w 5) + (639 / 3200000 : ℝ) * (w 2 * w 6)) + ((503 / 3200000 : ℝ) * (w 2 * w 7) + ((463 / 3200000 : ℝ) * (w 2 * w 8) + (539 / 3200000 : ℝ) * (w 2 * w 9)))) + (((119 / 640000 : ℝ) * (w 2 * w 10) + (483 / 3200000 : ℝ) * (w 2 * w 11)) + ((551 / 3200000 : ℝ) * (w 2 * w 12) + ((127 / 1280000 : ℝ) * (w 3 * w 3) + (19 / 128000 : ℝ) * (w 3 * w 4))))) + ((((651 / 3200000 : ℝ) * (w 3 * w 5) + (387 / 3200000 : ℝ) * (w 3 * w 6)) + ((507 / 3200000 : ℝ) * (w 3 * w 7) + ((119 / 640000 : ℝ) * (w 3 * w 8) + (511 / 3200000 : ℝ) * (w 3 * w 9)))) + (((471 / 3200000 : ℝ) * (w 3 * w 10) + ((487 / 3200000 : ℝ) * (w 3 * w 11) + (111 / 640000 : ℝ) * (w 3 * w 12))) + ((507 / 6400000 : ℝ) * (w 4 * w 4) + ((459 / 3200000 : ℝ) * (w 4 * w 5) + (611 / 3200000 : ℝ) * (w 4 * w 6))))))) + ((((((19 / 128000 : ℝ) * (w 4 * w 7) + (499 / 3200000 : ℝ) * (w 4 * w 8)) + ((447 / 3200000 : ℝ) * (w 4 * w 9) + ((567 / 3200000 : ℝ) * (w 4 * w 10) + (91 / 640000 : ℝ) * (w 4 * w 11)))) + (((619 / 3200000 : ℝ) * (w 4 * w 12) + (667 / 6400000 : ℝ) * (w 5 * w 5)) + ((87 / 640000 : ℝ) * (w 5 * w 6) + ((111 / 640000 : ℝ) * (w 5 * w 7) + (579 / 3200000 : ℝ) * (w 5 * w 8))))) + ((((99 / 640000 : ℝ) * (w 5 * w 9) + (91 / 640000 : ℝ) * (w 5 * w 10)) + ((107 / 640000 : ℝ) * (w 5 * w 11) + ((539 / 3200000 : ℝ) * (w 5 * w 12) + (651 / 6400000 : ℝ) * (w 6 * w 6)))) + (((579 / 3200000 : ℝ) * (w 6 * w 7) + ((443 / 3200000 : ℝ) * (w 6 * w 8) + (519 / 3200000 : ℝ) * (w 6 * w 9))) + ((607 / 3200000 : ℝ) * (w 6 * w 10) + ((527 / 3200000 : ℝ) * (w 6 * w 11) + (467 / 3200000 : ℝ) * (w 6 * w 12)))))) + (((((507 / 6400000 : ℝ) * (w 7 * w 7) + (531 / 3200000 : ℝ) * (w 7 * w 8)) + ((447 / 3200000 : ℝ) * (w 7 * w 9) + ((107 / 640000 : ℝ) * (w 7 * w 10) + (519 / 3200000 : ℝ) * (w 7 * w 11)))) + (((111 / 640000 : ℝ) * (w 7 * w 12) + (111 / 1280000 : ℝ) * (w 8 * w 8)) + ((107 / 640000 : ℝ) * (w 8 * w 9) + ((99 / 640000 : ℝ) * (w 8 * w 10) + (543 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((451 / 3200000 : ℝ) * (w 8 * w 12) + (103 / 1280000 : ℝ) * (w 9 * w 9)) + ((507 / 3200000 : ℝ) * (w 9 * w 10) + ((491 / 3200000 : ℝ) * (w 9 * w 11) + (559 / 3200000 : ℝ) * (w 9 * w 12)))) + (((563 / 6400000 : ℝ) * (w 10 * w 10) + ((483 / 3200000 : ℝ) * (w 10 * w 11) + (519 / 3200000 : ℝ) * (w 10 * w 12))) + ((531 / 6400000 : ℝ) * (w 11 * w 11) + ((107 / 640000 : ℝ) * (w 11 * w 12) + (411 / 6400000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h42)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h2 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h40)) (mul_nonneg (by norm_num) (mul_nonneg h4 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h24 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h43)) (mul_nonneg (by norm_num) (mul_nonneg h26 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h27 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h41)) (mul_nonneg (by norm_num) (mul_nonneg h37 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h44)) square0) (add_nonneg square1 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, cut126, take126_0, take126_1, take126_2, take126_3, take126_4, take126_5, take126_6, take126_7, take126_8, take126_9, take126_10, take126_11, take126_12, take126_13, take126_14] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take126_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take126_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take126_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take126_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take126_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take126_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take126_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take126_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take126_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take126_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take126_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take126_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take126_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take126_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take126_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14]
#print axioms cell126
end E128Session82f0.QFull
