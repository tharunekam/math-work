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

def take124_0 (w : W) : W := fun i => match i.val with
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

def take124_1 (w : W) : W := fun i => match i.val with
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

def take124_2 (w : W) : W := fun i => match i.val with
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

def take124_3 (w : W) : W := fun i => match i.val with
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

def take124_4 (w : W) : W := fun i => match i.val with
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

def take124_5 (w : W) : W := fun i => match i.val with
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

def take124_6 (w : W) : W := fun i => match i.val with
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

def take124_7 (w : W) : W := fun i => match i.val with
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

def take124_8 (w : W) : W := fun i => match i.val with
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

theorem cell124 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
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
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (h38 : 0 ≤ (-(cut119 w)))
    (h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ cut121 w)
    (h41 : 0 ≤ (-(cut122 w)))
    (h42 : 0 ≤ (-(cut123 w)))
    (h43 : 0 ≤ cut125 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi0 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut123 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap0 : ∀ i, 0 ≤ take124_0 w i ∧ take124_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take124_0 w) = mass w / 2 := by
    norm_num [mass, take124_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut122 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap1 : ∀ i, 0 ≤ take124_1 w i ∧ take124_1 w i ≤ w i := by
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
  have mass1 : mass (take124_1 w) = mass w / 2 := by
    norm_num [mass, take124_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi2 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap2 : ∀ i, 0 ≤ take124_2 w i ∧ take124_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take124_2 w) = mass w / 2 := by
    norm_num [mass, take124_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut76 w)) + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap3 : ∀ i, 0 ≤ take124_3 w i ∧ take124_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take124_3 w) = mass w / 2 := by
    norm_num [mass, take124_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap4 : ∀ i, 0 ≤ take124_4 w i ∧ take124_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take124_4 w) = mass w / 2 := by
    norm_num [mass, take124_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap5 : ∀ i, 0 ≤ take124_5 w i ∧ take124_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take124_5 w) = mass w / 2 := by
    norm_num [mass, take124_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut76 w)) + (-(cut84 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap6 : ∀ i, 0 ≤ take124_6 w i ∧ take124_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take124_6 w) = mass w / 2 := by
    norm_num [mass, take124_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut123 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap7 : ∀ i, 0 ≤ take124_7 w i ∧ take124_7 w i ≤ w i := by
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
  have mass7 : mass (take124_7 w) = mass w / 2 := by
    norm_num [mass, take124_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut123 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have hi8 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125] ; ring
  have cap8 : ∀ i, 0 ≤ take124_8 w i ∧ take124_8 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take124_8 w) = mass w / 2 := by
    norm_num [mass, take124_8] ; ring
  have square0 : 0 ≤ (21 / 20000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-2) * (w 3) + 2 * (w 4)))) + (((-3) * (w 5) + 2 * (w 6)) + ((-(w 7)) + ((-2) * (w 8) + 2 * (w 10)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (507 / 50000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + (-(w 3)))) + ((w 4 + (-(w 5))) + (w 6 + ((-(w 8)) + w 10))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (103 / 50000 : ℝ) * (((((4 * (w 0) + 3 * (w 2)) + ((-4) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-3) * (w 6) + (4 * (w 7) + w 8)) + ((-2) * (w 9) + (6 * (w 10) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (13 / 50000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + (3 * (w 3) + ((-3) * (w 4) + 3 * (w 5)))) + (((-3) * (w 7) + ((-8) * (w 8) + (-6) * (w 9))) + (w 10 + (6 * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (39 / 50000 : ℝ) * (((((4 * (w 0) + ((-5) * (w 1) + 5 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + (3 * (w 8) + (-(w 9)))) + ((-7) * (w 10) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((13549 / 100000 : ℝ) * (energy (take124_0 w)) + (5267 / 100000 : ℝ) * (energy (take124_1 w))) + ((146 / 3125 : ℝ) * (energy (take124_2 w)) + (7553 / 100000 : ℝ) * (energy (take124_3 w)))) + (((1323 / 50000 : ℝ) * (energy (take124_4 w)) + (12953 / 50000 : ℝ) * (energy (take124_5 w))) + ((4677 / 25000 : ℝ) * (energy (take124_6 w)) + ((9059 / 100000 : ℝ) * (energy (take124_7 w)) + (79 / 625 : ℝ) * (energy (take124_8 w)))))) := by
    calc
      0 ≤ ((((((((537 / 50000 : ℝ) * ((w 2) * (f0 w)) + (16579 / 100000 : ℝ) * ((w 2) * (f1 w))) + ((183 / 2500 : ℝ) * ((w 2) * (f2 w)) + ((11937 / 100000 : ℝ) * ((w 2) * (f10 w)) + (9869 / 50000 : ℝ) * ((w 2) * (f12 w))))) + (((421 / 20000 : ℝ) * ((w 2) * (f18 w)) + (12701 / 50000 : ℝ) * ((w 2) * (f19 w))) + ((593 / 25000 : ℝ) * ((w 4) * (f1 w)) + ((3167 / 50000 : ℝ) * ((w 4) * ((-(cut84 w)))) + (7601 / 100000 : ℝ) * ((w 4) * (cut121 w)))))) + ((((9607 / 100000 : ℝ) * ((w 5) * (f2 w)) + (209 / 3125 : ℝ) * ((w 5) * (f12 w))) + ((40329 / 100000 : ℝ) * ((w 11) * (f10 w)) + ((22177 / 100000 : ℝ) * ((f1 w) * (f20 w)) + (21269 / 100000 : ℝ) * ((f1 w) * ((-(cut123 w))))))) + (((14827 / 100000 : ℝ) * ((f2 w) * (f2 w)) + ((4891 / 25000 : ℝ) * ((f2 w) * (f4 w)) + (293 / 3125 : ℝ) * ((f2 w) * (f7 w)))) + ((67 / 6250 : ℝ) * ((f2 w) * (f8 w)) + ((6701 / 50000 : ℝ) * ((f2 w) * (f10 w)) + (797 / 20000 : ℝ) * ((f2 w) * (f14 w))))))) + (((((867 / 50000 : ℝ) * ((f2 w) * (f17 w)) + (13653 / 100000 : ℝ) * ((f2 w) * (f19 w))) + ((39 / 10000 : ℝ) * ((f2 w) * (f20 w)) + ((4029 / 50000 : ℝ) * ((f2 w) * (cut125 w)) + (471 / 5000 : ℝ) * ((f3 w) * (f20 w))))) + (((5047 / 50000 : ℝ) * ((f4 w) * (f10 w)) + ((519 / 5000 : ℝ) * ((f4 w) * (f13 w)) + (12759 / 100000 : ℝ) * ((f4 w) * (f19 w)))) + ((6531 / 100000 : ℝ) * ((f4 w) * (f20 w)) + ((6627 / 100000 : ℝ) * ((f4 w) * (cut121 w)) + (173 / 4000 : ℝ) * ((f4 w) * (cut125 w)))))) + ((((13709 / 100000 : ℝ) * ((f5 w) * (f20 w)) + (3167 / 25000 : ℝ) * ((f5 w) * (cut121 w))) + ((221 / 1250 : ℝ) * ((f5 w) * (cut125 w)) + ((391 / 20000 : ℝ) * ((f6 w) * (f7 w)) + (2719 / 100000 : ℝ) * ((f6 w) * (f17 w))))) + (((5063 / 100000 : ℝ) * ((f6 w) * (f19 w)) + ((91 / 12500 : ℝ) * ((f6 w) * ((-(cut84 w)))) + (9391 / 50000 : ℝ) * ((f6 w) * ((-(cut123 w)))))) + ((24051 / 100000 : ℝ) * ((f8 w) * (f10 w)) + ((1903 / 100000 : ℝ) * ((f8 w) * (f13 w)) + (8931 / 100000 : ℝ) * ((f8 w) * (f19 w)))))))) + ((((((8941 / 100000 : ℝ) * ((f8 w) * (f20 w)) + (10089 / 100000 : ℝ) * ((f8 w) * (cut121 w))) + ((31499 / 100000 : ℝ) * ((f8 w) * (cut125 w)) + ((28711 / 100000 : ℝ) * ((f10 w) * (f10 w)) + (17837 / 100000 : ℝ) * ((f10 w) * (f11 w))))) + (((727 / 50000 : ℝ) * ((f10 w) * (f17 w)) + (77 / 6250 : ℝ) * ((f10 w) * (f18 w))) + ((54943 / 100000 : ℝ) * ((f10 w) * ((-(cut84 w)))) + ((8737 / 100000 : ℝ) * ((f10 w) * ((-(cut120 w)))) + (24527 / 100000 : ℝ) * ((f10 w) * ((-(cut123 w)))))))) + ((((4897 / 25000 : ℝ) * ((f10 w) * (cut125 w)) + (871 / 25000 : ℝ) * ((f12 w) * (f15 w))) + ((127 / 2000 : ℝ) * ((f13 w) * (f15 w)) + ((1679 / 25000 : ℝ) * ((f13 w) * (f17 w)) + (8923 / 100000 : ℝ) * ((f13 w) * ((-(cut76 w))))))) + (((1349 / 50000 : ℝ) * ((f14 w) * (f18 w)) + ((4597 / 100000 : ℝ) * ((f15 w) * (f18 w)) + (6413 / 50000 : ℝ) * ((f15 w) * ((-(cut123 w)))))) + ((83 / 6250 : ℝ) * ((f17 w) * (f18 w)) + ((1561 / 50000 : ℝ) * ((f18 w) * (f20 w)) + (141 / 5000 : ℝ) * ((f18 w) * ((-(cut45 w))))))))) + (((((7999 / 100000 : ℝ) * ((f18 w) * ((-(cut76 w)))) + (7239 / 100000 : ℝ) * ((f18 w) * ((-(cut123 w))))) + ((9909 / 100000 : ℝ) * ((f19 w) * ((-(cut76 w)))) + ((1299 / 25000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + (14357 / 100000 : ℝ) * ((f19 w) * ((-(cut123 w))))))) + (((6171 / 50000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((2359 / 100000 : ℝ) * ((f20 w) * ((-(cut122 w)))) + (5997 / 100000 : ℝ) * (((-(cut0 w))) * ((-(cut84 w)))))) + ((7823 / 50000 : ℝ) * (((-(cut0 w))) * (cut125 w)) + ((881 / 12500 : ℝ) * (((-(cut84 w))) * ((-(cut84 w)))) + (13819 / 50000 : ℝ) * (((-(cut84 w))) * (cut125 w)))))) + ((((273 / 10000 : ℝ) * (((-(cut119 w))) * ((-(cut123 w)))) + (5629 / 25000 : ℝ) * (((-(cut120 w))) * (cut125 w))) + ((21 / 20000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-2) * (w 3) + 2 * (w 4)))) + (((-3) * (w 5) + 2 * (w 6)) + ((-(w 7)) + ((-2) * (w 8) + 2 * (w 10)))))) ^ 2) + ((507 / 50000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + (-(w 3)))) + ((w 4 + (-(w 5))) + (w 6 + ((-(w 8)) + w 10))))) ^ 2) + (103 / 50000 : ℝ) * (((((4 * (w 0) + 3 * (w 2)) + ((-4) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-3) * (w 6) + (4 * (w 7) + w 8)) + ((-2) * (w 9) + (6 * (w 10) + (-(w 12))))))) ^ 2)))) + (((13 / 50000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + (3 * (w 3) + ((-3) * (w 4) + 3 * (w 5)))) + (((-3) * (w 7) + ((-8) * (w 8) + (-6) * (w 9))) + (w 10 + (6 * (w 11) + 4 * (w 12)))))) ^ 2) + ((39 / 50000 : ℝ) * (((((4 * (w 0) + ((-5) * (w 1) + 5 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + (3 * (w 8) + (-(w 9)))) + ((-7) * (w 10) + (w 11 + (-(w 12))))))) ^ 2) + (1201 / 6400000 : ℝ) * (w 0 * w 0))) + ((1617 / 3200000 : ℝ) * (w 0 * w 1) + ((1173 / 3200000 : ℝ) * (w 0 * w 2) + (1513 / 3200000 : ℝ) * (w 0 * w 3)))))))) + (((((((1417 / 3200000 : ℝ) * (w 0 * w 4) + (1653 / 3200000 : ℝ) * (w 0 * w 5)) + ((857 / 3200000 : ℝ) * (w 0 * w 6) + ((1393 / 3200000 : ℝ) * (w 0 * w 7) + (1061 / 3200000 : ℝ) * (w 0 * w 8)))) + (((1181 / 3200000 : ℝ) * (w 0 * w 9) + (1861 / 3200000 : ℝ) * (w 0 * w 10)) + ((1473 / 3200000 : ℝ) * (w 0 * w 11) + ((1517 / 3200000 : ℝ) * (w 0 * w 12) + (1073 / 6400000 : ℝ) * (w 1 * w 1))))) + ((((1621 / 3200000 : ℝ) * (w 1 * w 2) + (1033 / 3200000 : ℝ) * (w 1 * w 3)) + ((1257 / 3200000 : ℝ) * (w 1 * w 4) + ((981 / 3200000 : ℝ) * (w 1 * w 5) + (1881 / 3200000 : ℝ) * (w 1 * w 6)))) + (((1361 / 3200000 : ℝ) * (w 1 * w 7) + ((1669 / 3200000 : ℝ) * (w 1 * w 8) + (1437 / 3200000 : ℝ) * (w 1 * w 9))) + ((901 / 3200000 : ℝ) * (w 1 * w 10) + ((1313 / 3200000 : ℝ) * (w 1 * w 11) + (1229 / 3200000 : ℝ) * (w 1 * w 12)))))) + (((((229 / 1280000 : ℝ) * (w 2 * w 2) + (1581 / 3200000 : ℝ) * (w 2 * w 3)) + ((1453 / 3200000 : ℝ) * (w 2 * w 4) + ((1721 / 3200000 : ℝ) * (w 2 * w 5) + (153 / 640000 : ℝ) * (w 2 * w 6)))) + (((1333 / 3200000 : ℝ) * (w 2 * w 7) + ((181 / 640000 : ℝ) * (w 2 * w 8) + (1153 / 3200000 : ℝ) * (w 2 * w 9))) + ((1897 / 3200000 : ℝ) * (w 2 * w 10) + ((1509 / 3200000 : ℝ) * (w 2 * w 11) + (1553 / 3200000 : ℝ) * (w 2 * w 12))))) + ((((1377 / 6400000 : ℝ) * (w 3 * w 3) + (1153 / 3200000 : ℝ) * (w 3 * w 4)) + ((53 / 128000 : ℝ) * (w 3 * w 5) + ((1777 / 3200000 : ℝ) * (w 3 * w 6) + (1129 / 3200000 : ℝ) * (w 3 * w 7)))) + (((1149 / 3200000 : ℝ) * (w 3 * w 8) + ((1141 / 3200000 : ℝ) * (w 3 * w 9) + (989 / 3200000 : ℝ) * (w 3 * w 10))) + ((13 / 25600 : ℝ) * (w 3 * w 11) + ((1477 / 3200000 : ℝ) * (w 3 * w 12) + (1313 / 6400000 : ℝ) * (w 4 * w 4))))))) + ((((((1101 / 3200000 : ℝ) * (w 4 * w 5) + (317 / 640000 : ℝ) * (w 4 * w 6)) + ((1513 / 3200000 : ℝ) * (w 4 * w 7) + ((1821 / 3200000 : ℝ) * (w 4 * w 8) + (61 / 128000 : ℝ) * (w 4 * w 9)))) + (((1021 / 3200000 : ℝ) * (w 4 * w 10) + ((229 / 640000 : ℝ) * (w 4 * w 11) + (9 / 25600 : ℝ) * (w 4 * w 12))) + ((1209 / 6400000 : ℝ) * (w 5 * w 5) + ((1821 / 3200000 : ℝ) * (w 5 * w 6) + (1173 / 3200000 : ℝ) * (w 5 * w 7))))) + ((((1193 / 3200000 : ℝ) * (w 5 * w 8) + (1121 / 3200000 : ℝ) * (w 5 * w 9)) + ((969 / 3200000 : ℝ) * (w 5 * w 10) + ((1637 / 3200000 : ℝ) * (w 5 * w 11) + (57 / 128000 : ℝ) * (w 5 * w 12)))) + (((577 / 6400000 : ℝ) * (w 6 * w 6) + ((261 / 640000 : ℝ) * (w 6 * w 7) + (1101 / 3200000 : ℝ) * (w 6 * w 8))) + ((1477 / 3200000 : ℝ) * (w 6 * w 9) + ((1901 / 3200000 : ℝ) * (w 6 * w 10) + (1257 / 3200000 : ℝ) * (w 6 * w 11)))))) + (((((1461 / 3200000 : ℝ) * (w 6 * w 12) + (317 / 1280000 : ℝ) * (w 7 * w 7)) + ((1669 / 3200000 : ℝ) * (w 7 * w 8) + ((1501 / 3200000 : ℝ) * (w 7 * w 9) + (1477 / 3200000 : ℝ) * (w 7 * w 10)))) + (((1121 / 3200000 : ℝ) * (w 7 * w 11) + ((233 / 640000 : ℝ) * (w 7 * w 12) + (2009 / 6400000 : ℝ) * (w 8 * w 8))) + ((1937 / 3200000 : ℝ) * (w 8 * w 9) + ((13 / 25600 : ℝ) * (w 8 * w 10) + (693 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((993 / 3200000 : ℝ) * (w 8 * w 12) + (1801 / 6400000 : ℝ) * (w 9 * w 9)) + ((1137 / 3200000 : ℝ) * (w 9 * w 10) + ((909 / 3200000 : ℝ) * (w 9 * w 11) + (1113 / 3200000 : ℝ) * (w 9 * w 12)))) + (((921 / 6400000 : ℝ) * (w 10 * w 10) + ((61 / 128000 : ℝ) * (w 10 * w 11) + (1249 / 3200000 : ℝ) * (w 10 * w 12))) + ((1809 / 6400000 : ℝ) * (w 11 * w 11) + ((1597 / 3200000 : ℝ) * (w 11 * w 12) + (1577 / 6400000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h13)) (mul_nonneg (by norm_num) (mul_nonneg h2 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h31)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h24))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h36)) (mul_nonneg (by norm_num) (mul_nonneg h31 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h42)) (mul_nonneg (by norm_num) (mul_nonneg h39 h43))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg square4 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut125, take124_0, take124_1, take124_2, take124_3, take124_4, take124_5, take124_6, take124_7, take124_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take124_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take124_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take124_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take124_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take124_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take124_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take124_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take124_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take124_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell124
end E128Session82f0.QFull
