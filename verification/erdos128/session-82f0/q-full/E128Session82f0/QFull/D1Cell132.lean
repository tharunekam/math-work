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

def take132_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 7 + w 9)))
  | _ => 0

def take132_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take132_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take132_3 (w : W) : W := fun i => match i.val with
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

def take132_4 (w : W) : W := fun i => match i.val with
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

def take132_5 (w : W) : W := fun i => match i.val with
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

def take132_6 (w : W) : W := fun i => match i.val with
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

def take132_7 (w : W) : W := fun i => match i.val with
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

def take132_8 (w : W) : W := fun i => match i.val with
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

def take132_9 (w : W) : W := fun i => match i.val with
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

def take132_10 (w : W) : W := fun i => match i.val with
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

def take132_11 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell132 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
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
    (_h28 : 0 ≤ f15 w)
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
    (h40 : 0 ≤ (-(cut121 w)))
    (h41 : 0 ≤ (-(cut127 w)))
    (_h42 : 0 ≤ (-(cut128 w)))
    (h43 : 0 ≤ (-(cut129 w)))
    (h44 : 0 ≤ (-(cut130 w)))
    (h45 : 0 ≤ (-(cut131 w)))
    (h46 : 0 ≤ cut132 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 7 + w 9))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f12 w)) + ((-(cut84 w)) + ((-(cut121 w)) + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 7 + w 9)))) := by
    calc
      0 ≤ cut132 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap0 : ∀ i, 0 ≤ take132_0 w i ∧ take132_0 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take132_0 w) = mass w / 2 := by
    norm_num [mass, take132_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut131 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut132 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap1 : ∀ i, 0 ≤ take132_1 w i ∧ take132_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take132_1 w) = mass w / 2 := by
    norm_num [mass, take132_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f19 w + ((-(cut76 w)) + (-(cut84 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap2 : ∀ i, 0 ≤ take132_2 w i ∧ take132_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take132_2 w) = mass w / 2 := by
    norm_num [mass, take132_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap3 : ∀ i, 0 ≤ take132_3 w i ∧ take132_3 w i ≤ w i := by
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
  have mass3 : mass (take132_3 w) = mass w / 2 := by
    norm_num [mass, take132_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap4 : ∀ i, 0 ≤ take132_4 w i ∧ take132_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take132_4 w) = mass w / 2 := by
    norm_num [mass, take132_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut130 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap5 : ∀ i, 0 ≤ take132_5 w i ∧ take132_5 w i ≤ w i := by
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
  have mass5 : mass (take132_5 w) = mass w / 2 := by
    norm_num [mass, take132_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut130 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ ((-(cut84 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap6 : ∀ i, 0 ≤ take132_6 w i ∧ take132_6 w i ≤ w i := by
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
  have mass6 : mass (take132_6 w) = mass w / 2 := by
    norm_num [mass, take132_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap7 : ∀ i, 0 ≤ take132_7 w i ∧ take132_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take132_7 w) = mass w / 2 := by
    norm_num [mass, take132_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi8 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap8 : ∀ i, 0 ≤ take132_8 w i ∧ take132_8 w i ≤ w i := by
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
  have mass8 : mass (take132_8 w) = mass w / 2 := by
    norm_num [mass, take132_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap9 : ∀ i, 0 ≤ take132_9 w i ∧ take132_9 w i ≤ w i := by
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
  have mass9 : mass (take132_9 w) = mass w / 2 := by
    norm_num [mass, take132_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap10 : ∀ i, 0 ≤ take132_10 w i ∧ take132_10 w i ≤ w i := by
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
  have mass10 : mass (take132_10 w) = mass w / 2 := by
    norm_num [mass, take132_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut132 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut131 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap11 : ∀ i, 0 ≤ take132_11 w i ∧ take132_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take132_11 w) = mass w / 2 := by
    norm_num [mass, take132_11] ; ring
  have square0 : 0 ≤ (99 / 200000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((2 * (w 6) + (w 7 + (-4) * (w 8))) + ((-2) * (w 9) + ((-(w 10)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (5491 / 250000 : ℝ) * ((((w 0 + ((-(w 3)) + w 4)) + ((-(w 8)) + ((-(w 9)) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (357 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (2 * (w 2) + (-(w 4)))) + (((-2) * (w 8) + w 9) + (6 * (w 10) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (861 / 1000000 : ℝ) * (((((6 * (w 0) + w 1) + (2 * (w 2) + ((-5) * (w 3) + 2 * (w 4)))) + (((-5) * (w 5) + (2 * (w 6) + 3 * (w 7))) + (4 * (w 8) + ((-5) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (21 / 250000 : ℝ) * (((((8 * (w 0) + (w 1 + 3 * (w 2))) + ((-7) * (w 3) + (3 * (w 4) + (-6) * (w 5)))) + ((3 * (w 6) + (4 * (w 7) + 5 * (w 8))) + ((-(w 9)) + ((-6) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((18733 / 1000000 : ℝ) * (energy (take132_0 w)) + ((148027 / 1000000 : ℝ) * (energy (take132_1 w)) + (132591 / 1000000 : ℝ) * (energy (take132_2 w)))) + ((29339 / 500000 : ℝ) * (energy (take132_3 w)) + ((32793 / 500000 : ℝ) * (energy (take132_4 w)) + (9883 / 200000 : ℝ) * (energy (take132_5 w))))) + (((7589 / 500000 : ℝ) * (energy (take132_6 w)) + ((145441 / 1000000 : ℝ) * (energy (take132_7 w)) + (21879 / 125000 : ℝ) * (energy (take132_8 w)))) + ((150971 / 1000000 : ℝ) * (energy (take132_9 w)) + ((33293 / 1000000 : ℝ) * (energy (take132_10 w)) + (1411 / 200000 : ℝ) * (energy (take132_11 w)))))) := by
    calc
      0 ≤ ((((((((14687 / 125000 : ℝ) * ((w 0) * ((-(cut121 w)))) + (69991 / 1000000 : ℝ) * ((w 0) * (cut132 w))) + ((63589 / 1000000 : ℝ) * ((w 2) * (f10 w)) + ((11399 / 1000000 : ℝ) * ((w 3) * (f6 w)) + (54069 / 500000 : ℝ) * ((w 3) * ((-(cut121 w))))))) + (((9959 / 250000 : ℝ) * ((w 4) * (f2 w)) + (51417 / 1000000 : ℝ) * ((w 5) * (f9 w))) + ((28451 / 500000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((37141 / 1000000 : ℝ) * ((w 5) * ((-(cut131 w)))) + (74967 / 500000 : ℝ) * ((w 10) * (f6 w)))))) + ((((177 / 15625 : ℝ) * ((w 10) * (f8 w)) + (24227 / 125000 : ℝ) * ((w 10) * (cut132 w))) + ((2521 / 62500 : ℝ) * ((w 11) * (f10 w)) + ((1847 / 12500 : ℝ) * ((f0 w) * ((-(cut84 w)))) + (68219 / 250000 : ℝ) * ((f1 w) * (f2 w))))) + (((141663 / 1000000 : ℝ) * ((f1 w) * (f20 w)) + ((513 / 4000 : ℝ) * ((f1 w) * ((-(cut84 w)))) + (96997 / 1000000 : ℝ) * ((f2 w) * (f3 w)))) + ((201987 / 1000000 : ℝ) * ((f2 w) * (f4 w)) + ((16079 / 500000 : ℝ) * ((f2 w) * (f6 w)) + (21907 / 250000 : ℝ) * ((f2 w) * (f8 w))))))) + (((((26429 / 125000 : ℝ) * ((f2 w) * (f10 w)) + (24389 / 200000 : ℝ) * ((f2 w) * (f20 w))) + ((5887 / 62500 : ℝ) * ((f2 w) * ((-(cut121 w)))) + ((51179 / 1000000 : ℝ) * ((f2 w) * ((-(cut127 w)))) + (67303 / 500000 : ℝ) * ((f2 w) * ((-(cut129 w))))))) + (((386823 / 1000000 : ℝ) * ((f2 w) * ((-(cut130 w)))) + (627763 / 1000000 : ℝ) * ((f2 w) * ((-(cut131 w))))) + ((1097 / 200000 : ℝ) * ((f3 w) * (f20 w)) + ((15257 / 500000 : ℝ) * ((f4 w) * (f10 w)) + (44357 / 500000 : ℝ) * ((f4 w) * (f19 w)))))) + ((((1813 / 250000 : ℝ) * ((f6 w) * (f8 w)) + (27223 / 1000000 : ℝ) * ((f6 w) * (f9 w))) + ((19491 / 1000000 : ℝ) * ((f6 w) * (f10 w)) + ((9059 / 1000000 : ℝ) * ((f6 w) * (f12 w)) + (55371 / 1000000 : ℝ) * ((f6 w) * (f16 w))))) + (((126609 / 1000000 : ℝ) * ((f6 w) * (f20 w)) + ((4691 / 200000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (24117 / 1000000 : ℝ) * ((f7 w) * ((-(cut121 w)))))) + ((163599 / 1000000 : ℝ) * ((f8 w) * (f12 w)) + ((34131 / 500000 : ℝ) * ((f8 w) * (f13 w)) + (4573 / 31250 : ℝ) * ((f8 w) * (f18 w)))))))) + ((((((3073 / 20000 : ℝ) * ((f8 w) * (f20 w)) + (47673 / 1000000 : ℝ) * ((f9 w) * ((-(cut84 w))))) + ((126939 / 200000 : ℝ) * ((f10 w) * (f10 w)) + ((313373 / 500000 : ℝ) * ((f10 w) * (f13 w)) + (54221 / 250000 : ℝ) * ((f10 w) * (f14 w))))) + (((1943 / 250000 : ℝ) * ((f10 w) * (f18 w)) + (3721 / 1000000 : ℝ) * ((f10 w) * (f20 w))) + ((9037 / 50000 : ℝ) * ((f10 w) * ((-(cut84 w)))) + ((74503 / 500000 : ℝ) * ((f10 w) * ((-(cut121 w)))) + (44749 / 1000000 : ℝ) * ((f10 w) * ((-(cut130 w)))))))) + ((((35409 / 500000 : ℝ) * ((f12 w) * ((-(cut121 w)))) + (66229 / 200000 : ℝ) * ((f13 w) * ((-(cut45 w))))) + ((336799 / 1000000 : ℝ) * ((f13 w) * ((-(cut76 w)))) + ((100261 / 1000000 : ℝ) * ((f13 w) * (cut132 w)) + (85889 / 1000000 : ℝ) * ((f14 w) * ((-(cut84 w))))))) + (((273437 / 1000000 : ℝ) * ((f16 w) * ((-(cut121 w)))) + ((52259 / 1000000 : ℝ) * ((f17 w) * (f18 w)) + (37239 / 500000 : ℝ) * ((f18 w) * ((-(cut45 w)))))) + ((11601 / 250000 : ℝ) * ((f18 w) * ((-(cut76 w)))) + ((66239 / 1000000 : ℝ) * ((f19 w) * ((-(cut84 w)))) + (23681 / 62500 : ℝ) * ((f19 w) * ((-(cut127 w))))))))) + (((((48661 / 1000000 : ℝ) * ((f19 w) * ((-(cut130 w)))) + (123501 / 1000000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((4331 / 500000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((14169 / 100000 : ℝ) * ((f20 w) * ((-(cut84 w)))) + (32211 / 500000 : ℝ) * ((f20 w) * ((-(cut121 w))))))) + (((74549 / 500000 : ℝ) * ((f20 w) * ((-(cut130 w)))) + ((75837 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut84 w)))) + (148319 / 1000000 : ℝ) * (((-(cut84 w))) * ((-(cut84 w)))))) + ((39 / 4000 : ℝ) * (((-(cut84 w))) * (cut132 w)) + ((403729 / 1000000 : ℝ) * (((-(cut121 w))) * ((-(cut131 w)))) + (5731 / 125000 : ℝ) * (((-(cut127 w))) * ((-(cut131 w)))))))) + ((((99 / 200000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((2 * (w 6) + (w 7 + (-4) * (w 8))) + ((-2) * (w 9) + ((-(w 10)) + 2 * (w 12)))))) ^ 2) + (5491 / 250000 : ℝ) * ((((w 0 + ((-(w 3)) + w 4)) + ((-(w 8)) + ((-(w 9)) + w 12)))) ^ 2)) + ((357 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (2 * (w 2) + (-(w 4)))) + (((-2) * (w 8) + w 9) + (6 * (w 10) + (-(w 12)))))) ^ 2) + ((861 / 1000000 : ℝ) * (((((6 * (w 0) + w 1) + (2 * (w 2) + ((-5) * (w 3) + 2 * (w 4)))) + (((-5) * (w 5) + (2 * (w 6) + 3 * (w 7))) + (4 * (w 8) + ((-5) * (w 11) + (-(w 12))))))) ^ 2) + (21 / 250000 : ℝ) * (((((8 * (w 0) + (w 1 + 3 * (w 2))) + ((-7) * (w 3) + (3 * (w 4) + (-6) * (w 5)))) + ((3 * (w 6) + (4 * (w 7) + 5 * (w 8))) + ((-(w 9)) + ((-6) * (w 11) + (-(w 12))))))) ^ 2)))) + (((3141 / 64000000 : ℝ) * (w 0 * w 0) + ((4073 / 32000000 : ℝ) * (w 0 * w 1) + (3653 / 32000000 : ℝ) * (w 0 * w 2))) + ((4513 / 32000000 : ℝ) * (w 0 * w 3) + ((3461 / 32000000 : ℝ) * (w 0 * w 4) + (4289 / 32000000 : ℝ) * (w 0 * w 5)))))))) + (((((((3641 / 32000000 : ℝ) * (w 0 * w 6) + (149 / 1280000 : ℝ) * (w 0 * w 7)) + ((4313 / 32000000 : ℝ) * (w 0 * w 8) + ((4253 / 32000000 : ℝ) * (w 0 * w 9) + (4181 / 32000000 : ℝ) * (w 0 * w 10)))) + (((4029 / 32000000 : ℝ) * (w 0 * w 11) + (3733 / 32000000 : ℝ) * (w 0 * w 12)) + ((3789 / 64000000 : ℝ) * (w 1 * w 1) + ((3913 / 32000000 : ℝ) * (w 1 * w 2) + (3781 / 32000000 : ℝ) * (w 1 * w 3))))) + ((((821 / 6400000 : ℝ) * (w 1 * w 4) + (3781 / 32000000 : ℝ) * (w 1 * w 5)) + ((4061 / 32000000 : ℝ) * (w 1 * w 6) + ((4017 / 32000000 : ℝ) * (w 1 * w 7) + (3741 / 32000000 : ℝ) * (w 1 * w 8)))) + (((3809 / 32000000 : ℝ) * (w 1 * w 9) + ((3769 / 32000000 : ℝ) * (w 1 * w 10) + (781 / 6400000 : ℝ) * (w 1 * w 11))) + ((4089 / 32000000 : ℝ) * (w 1 * w 12) + ((3909 / 64000000 : ℝ) * (w 2 * w 2) + (4129 / 32000000 : ℝ) * (w 2 * w 3)))))) + (((((3749 / 32000000 : ℝ) * (w 2 * w 4) + (4033 / 32000000 : ℝ) * (w 2 * w 5)) + ((3833 / 32000000 : ℝ) * (w 2 * w 6) + ((3853 / 32000000 : ℝ) * (w 2 * w 7) + (3961 / 32000000 : ℝ) * (w 2 * w 8)))) + (((4061 / 32000000 : ℝ) * (w 2 * w 9) + (4117 / 32000000 : ℝ) * (w 2 * w 10)) + ((4061 / 32000000 : ℝ) * (w 2 * w 11) + ((3861 / 32000000 : ℝ) * (w 2 * w 12) + (3389 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((169 / 1280000 : ℝ) * (w 3 * w 4) + (729 / 6400000 : ℝ) * (w 3 * w 5)) + ((4277 / 32000000 : ℝ) * (w 3 * w 6) + ((821 / 6400000 : ℝ) * (w 3 * w 7) + (3733 / 32000000 : ℝ) * (w 3 * w 8)))) + (((3641 / 32000000 : ℝ) * (w 3 * w 9) + ((153 / 1280000 : ℝ) * (w 3 * w 10) + (3833 / 32000000 : ℝ) * (w 3 * w 11))) + ((4113 / 32000000 : ℝ) * (w 3 * w 12) + ((3589 / 64000000 : ℝ) * (w 4 * w 4) + (169 / 1280000 : ℝ) * (w 4 * w 5))))))) + ((((((3737 / 32000000 : ℝ) * (w 4 * w 6) + (3789 / 32000000 : ℝ) * (w 4 * w 7)) + ((4313 / 32000000 : ℝ) * (w 4 * w 8) + ((4093 / 32000000 : ℝ) * (w 4 * w 9) + (157 / 1280000 : ℝ) * (w 4 * w 10)))) + (((4029 / 32000000 : ℝ) * (w 4 * w 11) + (753 / 6400000 : ℝ) * (w 4 * w 12)) + ((3773 / 64000000 : ℝ) * (w 5 * w 5) + ((817 / 6400000 : ℝ) * (w 5 * w 6) + (4073 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((3669 / 32000000 : ℝ) * (w 5 * w 8) + (741 / 6400000 : ℝ) * (w 5 * w 9)) + ((3889 / 32000000 : ℝ) * (w 5 * w 10) + ((3897 / 32000000 : ℝ) * (w 5 * w 11) + (4049 / 32000000 : ℝ) * (w 5 * w 12)))) + (((3693 / 64000000 : ℝ) * (w 6 * w 6) + ((3809 / 32000000 : ℝ) * (w 6 * w 7) + (809 / 6400000 : ℝ) * (w 6 * w 8))) + ((4113 / 32000000 : ℝ) * (w 6 * w 9) + ((3977 / 32000000 : ℝ) * (w 6 * w 10) + (797 / 6400000 : ℝ) * (w 6 * w 11)))))) + (((((757 / 6400000 : ℝ) * (w 6 * w 12) + (3861 / 64000000 : ℝ) * (w 7 * w 7)) + ((4033 / 32000000 : ℝ) * (w 7 * w 8) + ((4037 / 32000000 : ℝ) * (w 7 * w 9) + (793 / 6400000 : ℝ) * (w 7 * w 10)))) + (((801 / 6400000 : ℝ) * (w 7 * w 11) + ((761 / 6400000 : ℝ) * (w 7 * w 12) + (3373 / 64000000 : ℝ) * (w 8 * w 8))) + ((3793 / 32000000 : ℝ) * (w 8 * w 9) + ((3593 / 32000000 : ℝ) * (w 8 * w 10) + (797 / 6400000 : ℝ) * (w 8 * w 11))))) + ((((4137 / 32000000 : ℝ) * (w 8 * w 12) + (3829 / 64000000 : ℝ) * (w 9 * w 9)) + ((3917 / 32000000 : ℝ) * (w 9 * w 10) + ((3829 / 32000000 : ℝ) * (w 9 * w 11) + (3981 / 32000000 : ℝ) * (w 9 * w 12)))) + (((4453 / 64000000 : ℝ) * (w 10 * w 10) + ((3917 / 32000000 : ℝ) * (w 10 * w 11) + (3909 / 32000000 : ℝ) * (w 10 * w 12))) + ((3829 / 64000000 : ℝ) * (w 11 * w 11) + ((3917 / 32000000 : ℝ) * (w 11 * w 12) + (3877 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h40)) (mul_nonneg (by norm_num) (mul_nonneg h0 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h19)) (mul_nonneg (by norm_num) (mul_nonneg h3 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h45)) (mul_nonneg (by norm_num) (mul_nonneg h10 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h21)) (mul_nonneg (by norm_num) (mul_nonneg h10 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h37)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h25)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h46)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h45)) (mul_nonneg (by norm_num) (mul_nonneg h41 h45)))))) (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132, take132_0, take132_1, take132_2, take132_3, take132_4, take132_5, take132_6, take132_7, take132_8, take132_9, take132_10, take132_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take132_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take132_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take132_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take132_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take132_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take132_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take132_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take132_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take132_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take132_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take132_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take132_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell132
end E128Session82f0.QFull
