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

def take133_0 (w : W) : W := fun i => match i.val with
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

def take133_1 (w : W) : W := fun i => match i.val with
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

def take133_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take133_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take133_4 (w : W) : W := fun i => match i.val with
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

def take133_5 (w : W) : W := fun i => match i.val with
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

def take133_6 (w : W) : W := fun i => match i.val with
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

def take133_7 (w : W) : W := fun i => match i.val with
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

def take133_8 (w : W) : W := fun i => match i.val with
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

def take133_9 (w : W) : W := fun i => match i.val with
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

def take133_10 (w : W) : W := fun i => match i.val with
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

def take133_11 (w : W) : W := fun i => match i.val with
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

def take133_12 (w : W) : W := fun i => match i.val with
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

theorem cell133 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ (-(cut84 w)))
    (_h38 : 0 ≤ (-(cut119 w)))
    (h39 : 0 ≤ (-(cut120 w)))
    (h40 : 0 ≤ (-(cut121 w)))
    (h41 : 0 ≤ (-(cut127 w)))
    (_h42 : 0 ≤ (-(cut128 w)))
    (h43 : 0 ≤ (-(cut129 w)))
    (h44 : 0 ≤ (-(cut130 w)))
    (_h45 : 0 ≤ (-(cut131 w)))
    (h46 : 0 ≤ (-(cut132 w))) : Good w := by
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
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 7 + w 9)))) := by
    calc
      0 ≤ ((-(cut84 w)) + ((-(cut121 w)) + (-(cut128 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap0 : ∀ i, 0 ≤ take133_0 w i ∧ take133_0 w i ≤ w i := by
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
  have mass0 : mass (take133_0 w) = mass w / 2 := by
    norm_num [mass, take133_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f8 w + f10 w)) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap1 : ∀ i, 0 ≤ take133_1 w i ∧ take133_1 w i ≤ w i := by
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
  have mass1 : mass (take133_1 w) = mass w / 2 := by
    norm_num [mass, take133_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut132 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f16 w)) + ((f19 w + (-(cut84 w))) + ((-(cut121 w)) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap2 : ∀ i, 0 ≤ take133_2 w i ∧ take133_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take133_2 w) = mass w / 2 := by
    norm_num [mass, take133_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut132 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap3 : ∀ i, 0 ≤ take133_3 w i ∧ take133_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take133_3 w) = mass w / 2 := by
    norm_num [mass, take133_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap4 : ∀ i, 0 ≤ take133_4 w i ∧ take133_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take133_4 w) = mass w / 2 := by
    norm_num [mass, take133_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((-(cut84 w)) + ((-(cut129 w)) + (-(cut132 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap5 : ∀ i, 0 ≤ take133_5 w i ∧ take133_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take133_5 w) = mass w / 2 := by
    norm_num [mass, take133_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((2 / 3 : ℝ) * (f1 w) + ((2 / 3 : ℝ) * (f8 w) + (2 / 3 : ℝ) * ((-(cut0 w))))) + (((1 / 3 : ℝ) * ((-(cut121 w))) + (1 / 3 : ℝ) * ((-(cut127 w)))) + ((1 / 3 : ℝ) * ((-(cut130 w))) + (1 / 3 : ℝ) * ((-(cut132 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap6 : ∀ i, 0 ≤ take133_6 w i ∧ take133_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take133_6 w) = mass w / 2 := by
    norm_num [mass, take133_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut119 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap7 : ∀ i, 0 ≤ take133_7 w i ∧ take133_7 w i ≤ w i := by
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
  have mass7 : mass (take133_7 w) = mass w / 2 := by
    norm_num [mass, take133_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut121 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f16 w)) + ((-(cut84 w)) + ((-(cut121 w)) + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap8 : ∀ i, 0 ≤ take133_8 w i ∧ take133_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take133_8 w) = mass w / 2 := by
    norm_num [mass, take133_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f18 w)) + (f19 w + ((-(cut76 w)) + (-(cut132 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap9 : ∀ i, 0 ≤ take133_9 w i ∧ take133_9 w i ≤ w i := by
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
  have mass9 : mass (take133_9 w) = mass w / 2 := by
    norm_num [mass, take133_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi10 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut84 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap10 : ∀ i, 0 ≤ take133_10 w i ∧ take133_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take133_10 w) = mass w / 2 := by
    norm_num [mass, take133_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi11 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap11 : ∀ i, 0 ≤ take133_11 w i ∧ take133_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take133_11 w) = mass w / 2 := by
    norm_num [mass, take133_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f8 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f15 w))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut0 w)))) + ((1 / 2 : ℝ) * ((-(cut45 w))) + (1 / 2 : ℝ) * ((-(cut121 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have hi12 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f13 w + ((-(cut84 w)) + (-(cut121 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132] ; ring
  have cap12 : ∀ i, 0 ≤ take133_12 w i ∧ take133_12 w i ≤ w i := by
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
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take133_12 w) = mass w / 2 := by
    norm_num [mass, take133_12] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((2671 / 62500 : ℝ) * (energy (take133_0 w)) + ((2247 / 40000 : ℝ) * (energy (take133_1 w)) + (147509 / 1000000 : ℝ) * (energy (take133_2 w)))) + ((231 / 5000 : ℝ) * (energy (take133_3 w)) + ((1073 / 1000000 : ℝ) * (energy (take133_4 w)) + (1147 / 500000 : ℝ) * (energy (take133_5 w))))) + (((35139 / 500000 : ℝ) * (energy (take133_6 w)) + ((2703 / 40000 : ℝ) * (energy (take133_7 w)) + (52249 / 500000 : ℝ) * (energy (take133_8 w)))) + (((4799 / 125000 : ℝ) * (energy (take133_9 w)) + (193153 / 1000000 : ℝ) * (energy (take133_10 w))) + ((205279 / 1000000 : ℝ) * (energy (take133_11 w)) + (12419 / 500000 : ℝ) * (energy (take133_12 w)))))) := by
    calc
      0 ≤ ((((((((122421 / 1000000 : ℝ) * ((w 1) * ((-(cut84 w)))) + (480433 / 1000000 : ℝ) * ((w 2) * (f9 w))) + ((426193 / 1000000 : ℝ) * ((w 2) * (f10 w)) + ((363 / 100000 : ℝ) * ((w 2) * (f16 w)) + (208373 / 1000000 : ℝ) * ((w 2) * (f19 w))))) + (((3391 / 1000000 : ℝ) * ((w 5) * (f7 w)) + (17937 / 1000000 : ℝ) * ((w 5) * (f8 w))) + ((9287 / 125000 : ℝ) * ((w 5) * (f9 w)) + ((10689 / 62500 : ℝ) * ((w 5) * ((-(cut45 w)))) + (2999 / 250000 : ℝ) * ((w 5) * ((-(cut76 w)))))))) + ((((3963 / 250000 : ℝ) * ((w 5) * ((-(cut132 w)))) + (9293 / 250000 : ℝ) * ((w 6) * ((-(cut121 w))))) + ((147 / 500000 : ℝ) * ((w 10) * (f6 w)) + ((38333 / 200000 : ℝ) * ((w 12) * (f2 w)) + (25041 / 500000 : ℝ) * ((w 12) * ((-(cut84 w))))))) + (((216199 / 1000000 : ℝ) * ((f1 w) * (f2 w)) + ((71081 / 500000 : ℝ) * ((f1 w) * (f20 w)) + (54811 / 500000 : ℝ) * ((f2 w) * (f4 w)))) + ((13523 / 200000 : ℝ) * ((f2 w) * (f10 w)) + ((3891 / 125000 : ℝ) * ((f2 w) * (f13 w)) + (65997 / 1000000 : ℝ) * ((f2 w) * (f14 w))))))) + (((((3 / 50 : ℝ) * ((f2 w) * (f15 w)) + (289807 / 1000000 : ℝ) * ((f2 w) * (f16 w))) + ((1501 / 250000 : ℝ) * ((f2 w) * (f20 w)) + ((70343 / 1000000 : ℝ) * ((f2 w) * ((-(cut45 w)))) + (10367 / 62500 : ℝ) * ((f2 w) * ((-(cut120 w))))))) + (((138981 / 1000000 : ℝ) * ((f2 w) * ((-(cut121 w)))) + (177803 / 1000000 : ℝ) * ((f2 w) * ((-(cut129 w))))) + ((37001 / 500000 : ℝ) * ((f3 w) * (f20 w)) + ((21559 / 500000 : ℝ) * ((f4 w) * (f20 w)) + (21901 / 500000 : ℝ) * ((f6 w) * (f13 w)))))) + ((((4589 / 1000000 : ℝ) * ((f6 w) * (f18 w)) + (124733 / 500000 : ℝ) * ((f6 w) * (f19 w))) + ((41043 / 250000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + ((18709 / 1000000 : ℝ) * ((f6 w) * ((-(cut132 w)))) + (6601 / 1000000 : ℝ) * ((f7 w) * ((-(cut121 w))))))) + (((76543 / 500000 : ℝ) * ((f8 w) * (f13 w)) + ((98901 / 500000 : ℝ) * ((f8 w) * (f18 w)) + (14871 / 200000 : ℝ) * ((f8 w) * (f19 w)))) + ((106327 / 1000000 : ℝ) * ((f8 w) * (f20 w)) + ((19121 / 62500 : ℝ) * ((f8 w) * ((-(cut132 w)))) + (23773 / 1000000 : ℝ) * ((f9 w) * (f13 w)))))))) + ((((((673 / 500000 : ℝ) * ((f10 w) * (f14 w)) + (13557 / 200000 : ℝ) * ((f10 w) * (f15 w))) + ((72687 / 1000000 : ℝ) * ((f10 w) * (f20 w)) + ((17 / 2000 : ℝ) * ((f10 w) * ((-(cut76 w)))) + (8413 / 125000 : ℝ) * ((f10 w) * ((-(cut84 w))))))) + (((31317 / 62500 : ℝ) * ((f10 w) * ((-(cut121 w)))) + (215227 / 1000000 : ℝ) * ((f10 w) * ((-(cut130 w))))) + ((3451 / 15625 : ℝ) * ((f10 w) * ((-(cut132 w)))) + ((83787 / 250000 : ℝ) * ((f13 w) * (f17 w)) + (16897 / 62500 : ℝ) * ((f13 w) * ((-(cut76 w)))))))) + ((((165437 / 1000000 : ℝ) * ((f14 w) * ((-(cut84 w)))) + (11411 / 100000 : ℝ) * ((f14 w) * ((-(cut121 w))))) + ((76543 / 500000 : ℝ) * ((f15 w) * (f15 w)) + ((3429 / 100000 : ℝ) * ((f15 w) * (f18 w)) + (2399 / 40000 : ℝ) * ((f15 w) * ((-(cut130 w))))))) + (((18709 / 1000000 : ℝ) * ((f15 w) * ((-(cut132 w)))) + ((575827 / 1000000 : ℝ) * ((f16 w) * ((-(cut121 w)))) + (3133 / 200000 : ℝ) * ((f17 w) * ((-(cut121 w)))))) + ((70061 / 1000000 : ℝ) * ((f17 w) * ((-(cut127 w)))) + ((13133 / 250000 : ℝ) * ((f18 w) * ((-(cut45 w)))) + (38943 / 250000 : ℝ) * ((f18 w) * ((-(cut84 w))))))))) + (((((76523 / 1000000 : ℝ) * ((f18 w) * ((-(cut127 w)))) + (96793 / 1000000 : ℝ) * ((f18 w) * ((-(cut130 w))))) + ((28907 / 500000 : ℝ) * ((f18 w) * ((-(cut132 w)))) + ((250587 / 500000 : ℝ) * ((f19 w) * ((-(cut121 w)))) + (91173 / 1000000 : ℝ) * ((f20 w) * ((-(cut84 w))))))) + (((2027 / 100000 : ℝ) * ((f20 w) * ((-(cut129 w)))) + (55169 / 1000000 : ℝ) * ((f20 w) * ((-(cut130 w))))) + ((72359 / 500000 : ℝ) * (((-(cut0 w))) * ((-(cut121 w)))) + ((1141 / 125000 : ℝ) * (((-(cut45 w))) * ((-(cut84 w)))) + (1557 / 40000 : ℝ) * (((-(cut76 w))) * ((-(cut121 w)))))))) + ((((18353 / 500000 : ℝ) * (((-(cut84 w))) * ((-(cut84 w)))) + (97 / 500000 : ℝ) * (((-(cut84 w))) * ((-(cut129 w))))) + ((5603 / 100000 : ℝ) * (((-(cut84 w))) * ((-(cut130 w)))) + ((22339 / 1000000 : ℝ) * (((-(cut132 w))) * ((-(cut132 w)))) + (3 / 2000000 : ℝ) * (w 0 * w 0)))) + (((9 / 4000000 : ℝ) * (w 0 * w 1) + ((5917 / 1000000 : ℝ) * (w 0 * w 2) + (11 / 4000000 : ℝ) * (w 0 * w 3))) + ((1 / 250000 : ℝ) * (w 0 * w 4) + ((41 / 8000000 : ℝ) * (w 0 * w 5) + (1 / 200000 : ℝ) * (w 0 * w 6)))))))) + (((((((29 / 8000000 : ℝ) * (w 0 * w 7) + (17 / 4000000 : ℝ) * (w 0 * w 8)) + ((11 / 8000000 : ℝ) * (w 0 * w 9) + ((23 / 4000000 : ℝ) * (w 0 * w 10) + (1 / 250000 : ℝ) * (w 0 * w 11)))) + (((17 / 4000000 : ℝ) * (w 0 * w 12) + (3 / 4000000 : ℝ) * (w 1 * w 1)) + ((9 / 4000000 : ℝ) * (w 1 * w 2) + ((3 / 1000000 : ℝ) * (w 1 * w 3) + (21 / 4000000 : ℝ) * (w 1 * w 4))))) + ((((43 / 8000000 : ℝ) * (w 1 * w 5) + (17 / 4000000 : ℝ) * (w 1 * w 6)) + ((31 / 8000000 : ℝ) * (w 1 * w 7) + ((7 / 2000000 : ℝ) * (w 1 * w 8) + (13 / 8000000 : ℝ) * (w 1 * w 9)))) + (((7 / 1000000 : ℝ) * (w 1 * w 10) + ((13 / 4000000 : ℝ) * (w 1 * w 11) + (11 / 2000000 : ℝ) * (w 1 * w 12))) + ((3 / 2000000 : ℝ) * (w 2 * w 2) + ((3 / 800000 : ℝ) * (w 2 * w 3) + (1 / 200000 : ℝ) * (w 2 * w 4)))))) + (((((41 / 8000000 : ℝ) * (w 2 * w 5) + (1 / 200000 : ℝ) * (w 2 * w 6)) + ((29 / 8000000 : ℝ) * (w 2 * w 7) + ((13 / 4000000 : ℝ) * (w 2 * w 8) + (27 / 8000000 : ℝ) * (w 2 * w 9)))) + (((23 / 4000000 : ℝ) * (w 2 * w 10) + (3 / 1000000 : ℝ) * (w 2 * w 11)) + ((13 / 4000000 : ℝ) * (w 2 * w 12) + ((9 / 4000000 : ℝ) * (w 3 * w 3) + (23 / 4000000 : ℝ) * (w 3 * w 4))))) + ((((39 / 8000000 : ℝ) * (w 3 * w 5) + (19 / 4000000 : ℝ) * (w 3 * w 6)) + ((27 / 8000000 : ℝ) * (w 3 * w 7) + ((3 / 1000000 : ℝ) * (w 3 * w 8) + (33 / 8000000 : ℝ) * (w 3 * w 9)))) + (((11 / 2000000 : ℝ) * (w 3 * w 10) + ((7 / 4000000 : ℝ) * (w 3 * w 11) + (3 / 1000000 : ℝ) * (w 3 * w 12))) + ((1 / 400000 : ℝ) * (w 4 * w 4) + ((1 / 320000 : ℝ) * (w 4 * w 5) + (1 / 500000 : ℝ) * (w 4 * w 6))))))) + ((((((29 / 8000000 : ℝ) * (w 4 * w 7) + (1 / 800000 : ℝ) * (w 4 * w 8)) + ((7 / 1600000 : ℝ) * (w 4 * w 9) + ((11 / 4000000 : ℝ) * (w 4 * w 10) + (1 / 500000 : ℝ) * (w 4 * w 11)))) + (((13 / 4000000 : ℝ) * (w 4 * w 12) + (13 / 8000000 : ℝ) * (w 5 * w 5)) + ((9 / 8000000 : ℝ) * (w 5 * w 6) + ((3 / 800000 : ℝ) * (w 5 * w 7) + (27 / 8000000 : ℝ) * (w 5 * w 8))))) + ((((9 / 2000000 : ℝ) * (w 5 * w 9) + (3 / 1600000 : ℝ) * (w 5 * w 10)) + ((1 / 320000 : ℝ) * (w 5 * w 11) + ((27 / 8000000 : ℝ) * (w 5 * w 12) + (1 / 2000000 : ℝ) * (w 6 * w 6)))) + (((29 / 8000000 : ℝ) * (w 6 * w 7) + ((17 / 4000000 : ℝ) * (w 6 * w 8) + (7 / 1600000 : ℝ) * (w 6 * w 9))) + ((7 / 4000000 : ℝ) * (w 6 * w 10) + ((3 / 1000000 : ℝ) * (w 6 * w 11) + (21 / 4000000 : ℝ) * (w 6 * w 12)))))) + (((((17 / 8000000 : ℝ) * (w 7 * w 7) + (23 / 8000000 : ℝ) * (w 7 * w 8)) + ((1 / 250000 : ℝ) * (w 7 * w 9) + ((19 / 8000000 : ℝ) * (w 7 * w 10) + (9 / 1600000 : ℝ) * (w 7 * w 11)))) + (((3 / 1600000 : ℝ) * (w 7 * w 12) + (11 / 4000000 : ℝ) * (w 8 * w 8)) + ((21 / 8000000 : ℝ) * (w 8 * w 9) + ((1 / 250000 : ℝ) * (w 8 * w 10) + (17 / 4000000 : ℝ) * (w 8 * w 11))))) + ((((9 / 2000000 : ℝ) * (w 8 * w 12) + (3 / 1600000 : ℝ) * (w 9 * w 9)) + ((41 / 8000000 : ℝ) * (w 9 * w 10) + ((7 / 1600000 : ℝ) * (w 9 * w 11) + (29 / 8000000 : ℝ) * (w 9 * w 12)))) + (((1 / 4000000 : ℝ) * (w 10 * w 10) + ((11 / 4000000 : ℝ) * (w 10 * w 11) + (3 / 1000000 : ℝ) * (w 10 * w 12))) + ((7 / 2000000 : ℝ) * (w 11 * w 11) + ((1 / 800000 : ℝ) * (w 11 * w 12) + (11 / 4000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h37)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h29)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h20)) (mul_nonneg (by norm_num) (mul_nonneg h5 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h46)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h15)) (mul_nonneg (by norm_num) (mul_nonneg h12 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h46)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h46)) (mul_nonneg (by norm_num) (mul_nonneg h22 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h27 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (mul_nonneg (by norm_num) (mul_nonneg h30 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h41)) (mul_nonneg (by norm_num) (mul_nonneg h31 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h36 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h46 h46)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut119, cut120, cut121, cut127, cut128, cut129, cut130, cut131, cut132, take133_0, take133_1, take133_2, take133_3, take133_4, take133_5, take133_6, take133_7, take133_8, take133_9, take133_10, take133_11, take133_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take133_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take133_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take133_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take133_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take133_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take133_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take133_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take133_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take133_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take133_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take133_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take133_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take133_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell133
end E128Session82f0.QFull
