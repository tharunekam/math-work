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

def take122_0 (w : W) : W := fun i => match i.val with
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

def take122_1 (w : W) : W := fun i => match i.val with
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

def take122_2 (w : W) : W := fun i => match i.val with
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

def take122_3 (w : W) : W := fun i => match i.val with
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

def take122_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take122_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take122_6 (w : W) : W := fun i => match i.val with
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

def take122_7 (w : W) : W := fun i => match i.val with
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

def take122_8 (w : W) : W := fun i => match i.val with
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

def take122_9 (w : W) : W := fun i => match i.val with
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

def take122_10 (w : W) : W := fun i => match i.val with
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

def take122_11 (w : W) : W := fun i => match i.val with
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

theorem cell122 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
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
    (h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ cut121 w)
    (h41 : 0 ≤ (-(cut122 w)))
    (h42 : 0 ≤ cut123 w)
    (h43 : 0 ≤ cut124 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9))) := by
    calc
      0 ≤ (cut123 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap0 : ∀ i, 0 ≤ take122_0 w i ∧ take122_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take122_0 w) = mass w / 2 := by
    norm_num [mass, take122_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi1 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap1 : ∀ i, 0 ≤ take122_1 w i ∧ take122_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take122_1 w) = mass w / 2 := by
    norm_num [mass, take122_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap2 : ∀ i, 0 ≤ take122_2 w i ∧ take122_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take122_2 w) = mass w / 2 := by
    norm_num [mass, take122_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut76 w)) + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap3 : ∀ i, 0 ≤ take122_3 w i ∧ take122_3 w i ≤ w i := by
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
  have mass3 : mass (take122_3 w) = mass w / 2 := by
    norm_num [mass, take122_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut45 w)) + (-(cut84 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap4 : ∀ i, 0 ≤ take122_4 w i ∧ take122_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take122_4 w) = mass w / 2 := by
    norm_num [mass, take122_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((-(cut84 w)) + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap5 : ∀ i, 0 ≤ take122_5 w i ∧ take122_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take122_5 w) = mass w / 2 := by
    norm_num [mass, take122_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap6 : ∀ i, 0 ≤ take122_6 w i ∧ take122_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take122_6 w) = mass w / 2 := by
    norm_num [mass, take122_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut120 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut123 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap7 : ∀ i, 0 ≤ take122_7 w i ∧ take122_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take122_7 w) = mass w / 2 := by
    norm_num [mass, take122_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi8 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap8 : ∀ i, 0 ≤ take122_8 w i ∧ take122_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take122_8 w) = mass w / 2 := by
    norm_num [mass, take122_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut76 w)) + (-(cut84 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap9 : ∀ i, 0 ≤ take122_9 w i ∧ take122_9 w i ≤ w i := by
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
  have mass9 : mass (take122_9 w) = mass w / 2 := by
    norm_num [mass, take122_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi10 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut121 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap10 : ∀ i, 0 ≤ take122_10 w i ∧ take122_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take122_10 w) = mass w / 2 := by
    norm_num [mass, take122_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut120 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have hi11 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut123 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124] ; ring
  have cap11 : ∀ i, 0 ≤ take122_11 w i ∧ take122_11 w i ≤ w i := by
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
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take122_11 w) = mass w / 2 := by
    norm_num [mass, take122_11] ; ring
  have square0 : 0 ≤ (273 / 500000 : ℝ) * (((((8 * (w 0) + ((-4) * (w 1) + 5 * (w 2))) + ((-7) * (w 3) + (4 * (w 4) + (-7) * (w 5)))) + ((5 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + (((-(w 9)) + 4 * (w 10)) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (453 / 500000 : ℝ) * (((((3 * (w 0) + (2 * (w 1) + w 2)) + ((-3) * (w 3) + (6 * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + (w 7 + w 8)) + (((-4) * (w 9) + (-2) * (w 10)) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (27 / 62500 : ℝ) * (((((4 * (w 0) + ((-4) * (w 1) + (-2) * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + w 6))) + ((3 * (w 7) + ((-2) * (w 8) + w 9)) + ((-3) * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((62067 / 1000000 : ℝ) * (energy (take122_0 w)) + ((39259 / 1000000 : ℝ) * (energy (take122_1 w)) + (75413 / 1000000 : ℝ) * (energy (take122_2 w)))) + ((41577 / 1000000 : ℝ) * (energy (take122_3 w)) + ((29389 / 1000000 : ℝ) * (energy (take122_4 w)) + (12237 / 500000 : ℝ) * (energy (take122_5 w))))) + (((202607 / 1000000 : ℝ) * (energy (take122_6 w)) + ((142693 / 1000000 : ℝ) * (energy (take122_7 w)) + (149341 / 1000000 : ℝ) * (energy (take122_8 w)))) + ((133073 / 1000000 : ℝ) * (energy (take122_9 w)) + ((42217 / 500000 : ℝ) * (energy (take122_10 w)) + (15673 / 1000000 : ℝ) * (energy (take122_11 w)))))) := by
    calc
      0 ≤ ((((((((14669 / 100000 : ℝ) * ((w 2) * (f10 w)) + (63747 / 1000000 : ℝ) * ((w 2) * (f12 w))) + ((1291 / 200000 : ℝ) * ((w 4) * (f10 w)) + ((13617 / 1000000 : ℝ) * ((w 4) * (f18 w)) + (141957 / 1000000 : ℝ) * ((w 6) * (f10 w))))) + (((13957 / 1000000 : ℝ) * ((w 8) * (f2 w)) + (58989 / 250000 : ℝ) * ((w 8) * (f10 w))) + ((206939 / 500000 : ℝ) * ((w 10) * (f10 w)) + ((68019 / 1000000 : ℝ) * ((w 10) * (f17 w)) + (11303 / 1000000 : ℝ) * ((w 10) * (f20 w)))))) + ((((77059 / 1000000 : ℝ) * ((w 10) * (cut121 w)) + (21257 / 125000 : ℝ) * ((w 12) * (f10 w))) + ((42333 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + ((997 / 500000 : ℝ) * ((f1 w) * (f2 w)) + (471 / 1000000 : ℝ) * ((f1 w) * (f19 w))))) + (((27893 / 500000 : ℝ) * ((f1 w) * (f20 w)) + ((5081 / 40000 : ℝ) * ((f1 w) * (cut121 w)) + (24009 / 1000000 : ℝ) * ((f2 w) * (f2 w)))) + ((26091 / 100000 : ℝ) * ((f2 w) * (f8 w)) + ((1394 / 15625 : ℝ) * ((f2 w) * (f13 w)) + (59413 / 1000000 : ℝ) * ((f2 w) * (f15 w))))))) + (((((42759 / 250000 : ℝ) * ((f2 w) * (f17 w)) + (65351 / 1000000 : ℝ) * ((f2 w) * (f18 w))) + ((10193 / 1000000 : ℝ) * ((f2 w) * ((-(cut76 w)))) + ((40977 / 500000 : ℝ) * ((f4 w) * (f18 w)) + (201167 / 1000000 : ℝ) * ((f4 w) * (f19 w))))) + (((51863 / 500000 : ℝ) * ((f4 w) * (cut121 w)) + (86807 / 1000000 : ℝ) * ((f5 w) * (f20 w))) + ((119697 / 1000000 : ℝ) * ((f5 w) * (cut121 w)) + ((8619 / 1000000 : ℝ) * ((f6 w) * (f6 w)) + (939 / 500000 : ℝ) * ((f6 w) * (f17 w)))))) + ((((569 / 4000 : ℝ) * ((f6 w) * (f19 w)) + (13 / 25000 : ℝ) * ((f6 w) * (f20 w))) + ((39193 / 250000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + ((1793 / 250000 : ℝ) * ((f6 w) * ((-(cut84 w)))) + (91629 / 500000 : ℝ) * ((f6 w) * (cut121 w))))) + (((1613 / 200000 : ℝ) * ((f6 w) * (cut123 w)) + ((9847 / 250000 : ℝ) * ((f8 w) * (f18 w)) + (179753 / 1000000 : ℝ) * ((f8 w) * (f20 w)))) + ((26791 / 250000 : ℝ) * ((f8 w) * (cut124 w)) + ((51699 / 1000000 : ℝ) * ((f9 w) * (f19 w)) + (751 / 62500 : ℝ) * ((f9 w) * ((-(cut84 w)))))))))) + ((((((59563 / 1000000 : ℝ) * ((f9 w) * (cut123 w)) + (961 / 31250 : ℝ) * ((f10 w) * (f16 w))) + ((98423 / 1000000 : ℝ) * ((f10 w) * (f17 w)) + ((286927 / 1000000 : ℝ) * ((f10 w) * (f19 w)) + (100801 / 1000000 : ℝ) * ((f10 w) * (f20 w))))) + (((256039 / 1000000 : ℝ) * ((f10 w) * ((-(cut84 w)))) + (125837 / 500000 : ℝ) * ((f10 w) * (cut123 w))) + ((15511 / 1000000 : ℝ) * ((f10 w) * (cut124 w)) + ((3589 / 200000 : ℝ) * ((f12 w) * (f15 w)) + (35437 / 200000 : ℝ) * ((f13 w) * (f17 w)))))) + ((((78137 / 1000000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (35833 / 200000 : ℝ) * ((f13 w) * ((-(cut76 w))))) + ((151891 / 1000000 : ℝ) * ((f15 w) * (f18 w)) + ((397 / 62500 : ℝ) * ((f15 w) * ((-(cut45 w)))) + (1933 / 500000 : ℝ) * ((f17 w) * (f18 w))))) + (((63423 / 500000 : ℝ) * ((f17 w) * (f19 w)) + ((2837 / 1000000 : ℝ) * ((f17 w) * ((-(cut84 w)))) + (7441 / 250000 : ℝ) * ((f17 w) * (cut124 w)))) + ((3381 / 1000000 : ℝ) * ((f18 w) * (f20 w)) + ((46941 / 1000000 : ℝ) * ((f18 w) * ((-(cut45 w)))) + (2113 / 1000000 : ℝ) * ((f18 w) * ((-(cut76 w))))))))) + (((((56969 / 500000 : ℝ) * ((f18 w) * ((-(cut120 w)))) + (3823 / 62500 : ℝ) * ((f18 w) * (cut121 w))) + ((35237 / 200000 : ℝ) * ((f19 w) * (f19 w)) + ((131551 / 1000000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + (148367 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut84 w))))))) + (((3113 / 20000 : ℝ) * (((-(cut0 w))) * (cut121 w)) + ((426141 / 1000000 : ℝ) * (((-(cut0 w))) * (cut123 w)) + (24401 / 500000 : ℝ) * (((-(cut45 w))) * ((-(cut119 w)))))) + ((859 / 31250 : ℝ) * (((-(cut45 w))) * ((-(cut122 w)))) + ((62693 / 500000 : ℝ) * (((-(cut45 w))) * (cut123 w)) + (29353 / 250000 : ℝ) * (((-(cut76 w))) * (cut121 w)))))) + ((((3463 / 100000 : ℝ) * (((-(cut76 w))) * (cut123 w)) + (16589 / 125000 : ℝ) * (((-(cut84 w))) * ((-(cut84 w))))) + ((273 / 500000 : ℝ) * (((((8 * (w 0) + ((-4) * (w 1) + 5 * (w 2))) + ((-7) * (w 3) + (4 * (w 4) + (-7) * (w 5)))) + ((5 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + (((-(w 9)) + 4 * (w 10)) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) + ((453 / 500000 : ℝ) * (((((3 * (w 0) + (2 * (w 1) + w 2)) + ((-3) * (w 3) + (6 * (w 4) + (-3) * (w 5)))) + (((-(w 6)) + (w 7 + w 8)) + (((-4) * (w 9) + (-2) * (w 10)) + ((-(w 11)) + w 12))))) ^ 2) + (27 / 62500 : ℝ) * (((((4 * (w 0) + ((-4) * (w 1) + (-2) * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + w 6))) + ((3 * (w 7) + ((-2) * (w 8) + w 9)) + ((-3) * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2)))) + (((4621 / 64000000 : ℝ) * (w 0 * w 0) + ((5493 / 32000000 : ℝ) * (w 0 * w 1) + (4601 / 32000000 : ℝ) * (w 0 * w 2))) + ((6489 / 32000000 : ℝ) * (w 0 * w 3) + ((897 / 6400000 : ℝ) * (w 0 * w 4) + (6569 / 32000000 : ℝ) * (w 0 * w 5)))))))) + (((((((4949 / 32000000 : ℝ) * (w 0 * w 6) + (5517 / 32000000 : ℝ) * (w 0 * w 7)) + ((5609 / 32000000 : ℝ) * (w 0 * w 8) + ((237 / 1280000 : ℝ) * (w 0 * w 9) + (4853 / 32000000 : ℝ) * (w 0 * w 10)))) + (((5437 / 32000000 : ℝ) * (w 0 * w 11) + (5589 / 32000000 : ℝ) * (w 0 * w 12)) + ((5469 / 64000000 : ℝ) * (w 1 * w 1) + ((5953 / 32000000 : ℝ) * (w 1 * w 2) + (5281 / 32000000 : ℝ) * (w 1 * w 3))))) + ((((5773 / 32000000 : ℝ) * (w 1 * w 4) + (5201 / 32000000 : ℝ) * (w 1 * w 5)) + ((229 / 1280000 : ℝ) * (w 1 * w 6) + ((5397 / 32000000 : ℝ) * (w 1 * w 7) + (5393 / 32000000 : ℝ) * (w 1 * w 8)))) + (((5453 / 32000000 : ℝ) * (w 1 * w 9) + ((6141 / 32000000 : ℝ) * (w 1 * w 10) + (5733 / 32000000 : ℝ) * (w 1 * w 11))) + ((1049 / 6400000 : ℝ) * (w 1 * w 12) + ((5093 / 64000000 : ℝ) * (w 2 * w 2) + (6117 / 32000000 : ℝ) * (w 2 * w 3)))))) + (((((1021 / 6400000 : ℝ) * (w 2 * w 4) + (1233 / 6400000 : ℝ) * (w 2 * w 5)) + ((5121 / 32000000 : ℝ) * (w 2 * w 6) + ((5177 / 32000000 : ℝ) * (w 2 * w 7) + (5813 / 32000000 : ℝ) * (w 2 * w 8)))) + (((5553 / 32000000 : ℝ) * (w 2 * w 9) + (1069 / 6400000 : ℝ) * (w 2 * w 10)) + ((5769 / 32000000 : ℝ) * (w 2 * w 11) + ((5121 / 32000000 : ℝ) * (w 2 * w 12) + (4517 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((6257 / 32000000 : ℝ) * (w 3 * w 4) + (4533 / 32000000 : ℝ) * (w 3 * w 5)) + ((6017 / 32000000 : ℝ) * (w 3 * w 6) + ((5657 / 32000000 : ℝ) * (w 3 * w 7) + (5237 / 32000000 : ℝ) * (w 3 * w 8)))) + (((1021 / 6400000 : ℝ) * (w 3 * w 9) + ((5889 / 32000000 : ℝ) * (w 3 * w 10) + (5417 / 32000000 : ℝ) * (w 3 * w 11))) + ((5697 / 32000000 : ℝ) * (w 3 * w 12) + ((921 / 12800000 : ℝ) * (w 4 * w 4) + (6273 / 32000000 : ℝ) * (w 4 * w 5))))))) + ((((((5261 / 32000000 : ℝ) * (w 4 * w 6) + (5029 / 32000000 : ℝ) * (w 4 * w 7)) + ((5697 / 32000000 : ℝ) * (w 4 * w 8) + ((5949 / 32000000 : ℝ) * (w 4 * w 9) + (5549 / 32000000 : ℝ) * (w 4 * w 10)))) + (((1169 / 6400000 : ℝ) * (w 4 * w 11) + (5069 / 32000000 : ℝ) * (w 4 * w 12)) + ((897 / 12800000 : ℝ) * (w 5 * w 5) + ((6001 / 32000000 : ℝ) * (w 5 * w 6) + (1141 / 6400000 : ℝ) * (w 5 * w 7))))) + ((((5221 / 32000000 : ℝ) * (w 5 * w 8) + (1037 / 6400000 : ℝ) * (w 5 * w 9)) + ((5809 / 32000000 : ℝ) * (w 5 * w 10) + ((5273 / 32000000 : ℝ) * (w 5 * w 11) + (5777 / 32000000 : ℝ) * (w 5 * w 12)))) + (((1017 / 12800000 : ℝ) * (w 6 * w 6) + ((5429 / 32000000 : ℝ) * (w 6 * w 7) + (5713 / 32000000 : ℝ) * (w 6 * w 8))) + ((5549 / 32000000 : ℝ) * (w 6 * w 9) + ((5053 / 32000000 : ℝ) * (w 6 * w 10) + (1089 / 6400000 : ℝ) * (w 6 * w 11)))))) + (((((5437 / 32000000 : ℝ) * (w 6 * w 12) + (5517 / 64000000 : ℝ) * (w 7 * w 7)) + ((5513 / 32000000 : ℝ) * (w 7 * w 8) + ((5669 / 32000000 : ℝ) * (w 7 * w 9) + (5109 / 32000000 : ℝ) * (w 7 * w 10)))) + (((5277 / 32000000 : ℝ) * (w 7 * w 11) + ((1137 / 6400000 : ℝ) * (w 7 * w 12) + (1089 / 12800000 : ℝ) * (w 8 * w 8))) + ((5441 / 32000000 : ℝ) * (w 8 * w 9) + ((5873 / 32000000 : ℝ) * (w 8 * w 10) + (5593 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((217 / 1280000 : ℝ) * (w 8 * w 12) + (5181 / 64000000 : ℝ) * (w 9 * w 9)) + ((5357 / 32000000 : ℝ) * (w 9 * w 10) + ((5333 / 32000000 : ℝ) * (w 9 * w 11) + (5677 / 32000000 : ℝ) * (w 9 * w 12)))) + (((5341 / 64000000 : ℝ) * (w 10 * w 10) + ((5733 / 32000000 : ℝ) * (w 10 * w 11) + (5117 / 32000000 : ℝ) * (w 10 * w 12))) + ((5613 / 64000000 : ℝ) * (w 11 * w 11) + ((1057 / 6400000 : ℝ) * (w 11 * w 12) + (5789 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h31)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h10 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h40)) (mul_nonneg (by norm_num) (mul_nonneg h12 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h31)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h40)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h37)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h35)) (mul_nonneg (by norm_num) (mul_nonneg h30 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (mul_nonneg (by norm_num) (mul_nonneg h30 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h42)) (mul_nonneg (by norm_num) (mul_nonneg h36 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h42)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut122, cut123, cut124, take122_0, take122_1, take122_2, take122_3, take122_4, take122_5, take122_6, take122_7, take122_8, take122_9, take122_10, take122_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take122_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take122_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take122_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take122_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take122_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take122_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take122_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take122_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take122_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take122_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take122_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take122_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell122
end E128Session82f0.QFull
