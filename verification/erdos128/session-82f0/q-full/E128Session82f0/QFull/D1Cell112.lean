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

def take112_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))

def take112_1 (w : W) : W := fun i => match i.val with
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

def take112_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take112_3 (w : W) : W := fun i => match i.val with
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

def take112_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take112_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take112_6 (w : W) : W := fun i => match i.val with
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

def take112_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take112_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take112_9 (w : W) : W := fun i => match i.val with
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

theorem cell112 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ (-(cut108 w)))
    (_h42 : 0 ≤ cut110 w)
    (h43 : 0 ≤ (-(cut111 w)))
    (h44 : 0 ≤ (-(cut112 w)))
    (h45 : 0 ≤ (-(cut114 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f0 w) + ((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f7 w))) + (((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * ((-(cut88 w)))) + ((1 / 2 : ℝ) * (cut107 w) + (1 / 2 : ℝ) * ((-(cut111 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap0 : ∀ i, 0 ≤ take112_0 w i ∧ take112_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take112_0 w) = mass w / 2 := by
    norm_num [mass, take112_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ cut110 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap1 : ∀ i, 0 ≤ take112_1 w i ∧ take112_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take112_1 w) = mass w / 2 := by
    norm_num [mass, take112_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut112 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap2 : ∀ i, 0 ≤ take112_2 w i ∧ take112_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take112_2 w) = mass w / 2 := by
    norm_num [mass, take112_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap3 : ∀ i, 0 ≤ take112_3 w i ∧ take112_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take112_3 w) = mass w / 2 := by
    norm_num [mass, take112_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap4 : ∀ i, 0 ≤ take112_4 w i ∧ take112_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take112_4 w) = mass w / 2 := by
    norm_num [mass, take112_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap5 : ∀ i, 0 ≤ take112_5 w i ∧ take112_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take112_5 w) = mass w / 2 := by
    norm_num [mass, take112_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap6 : ∀ i, 0 ≤ take112_6 w i ∧ take112_6 w i ≤ w i := by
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
  have mass6 : mass (take112_6 w) = mass w / 2 := by
    norm_num [mass, take112_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut112 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap7 : ∀ i, 0 ≤ take112_7 w i ∧ take112_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take112_7 w) = mass w / 2 := by
    norm_num [mass, take112_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut110 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap8 : ∀ i, 0 ≤ take112_8 w i ∧ take112_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take112_8 w) = mass w / 2 := by
    norm_num [mass, take112_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut114 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114] ; ring
  have cap9 : ∀ i, 0 ≤ take112_9 w i ∧ take112_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take112_9 w) = mass w / 2 := by
    norm_num [mass, take112_9] ; ring
  have square0 : 0 ≤ (191 / 500000 : ℝ) * (((((7 * (w 0) + ((-3) * (w 1) + 6 * (w 2))) + ((-8) * (w 3) + (2 * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + ((-6) * (w 8) + w 9)) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (991 / 1000000 : ℝ) * (((((5 * (w 0) + w 2) + ((-4) * (w 4) + ((-(w 5)) + 2 * (w 6)))) + ((2 * (w 7) + ((-2) * (w 8) + 3 * (w 9))) + (w 10 + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1067 / 1000000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + (-2) * (w 2))) + ((-2) * (w 3) + (4 * (w 4) + 3 * (w 6)))) + ((w 7 + ((-4) * (w 8) + (-(w 9)))) + ((-4) * (w 10) + (w 11 + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (337 / 500000 : ℝ) * (((((8 * (w 0) + (-3) * (w 1)) + (w 2 + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + (-6) * (w 8)) + (2 * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (229 / 1000000 : ℝ) * (((((5 * (w 0) + (5 * (w 1) + 7 * (w 2))) + ((-3) * (w 3) + ((-5) * (w 4) + (-5) * (w 5)))) + (((-8) * (w 6) + (7 * (w 7) + 3 * (w 8))) + ((-7) * (w 9) + (2 * (w 10) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((50861 / 1000000 : ℝ) * (energy (take112_0 w)) + (1091 / 100000 : ℝ) * (energy (take112_1 w))) + ((6771 / 100000 : ℝ) * (energy (take112_2 w)) + ((93631 / 1000000 : ℝ) * (energy (take112_3 w)) + (22777 / 100000 : ℝ) * (energy (take112_4 w))))) + (((126287 / 1000000 : ℝ) * (energy (take112_5 w)) + (1339 / 40000 : ℝ) * (energy (take112_6 w))) + ((116193 / 1000000 : ℝ) * (energy (take112_7 w)) + ((56203 / 1000000 : ℝ) * (energy (take112_8 w)) + (678 / 3125 : ℝ) * (energy (take112_9 w)))))) := by
    calc
      0 ≤ ((((((((51979 / 500000 : ℝ) * ((w 3) * (f8 w)) + (9887 / 1000000 : ℝ) * ((w 3) * (f15 w))) + ((4803 / 50000 : ℝ) * ((w 3) * (cut84 w)) + ((10729 / 200000 : ℝ) * ((w 3) * ((-(cut88 w)))) + (15099 / 200000 : ℝ) * ((w 5) * (f10 w))))) + (((50611 / 1000000 : ℝ) * ((w 5) * (f12 w)) + (14233 / 500000 : ℝ) * ((w 5) * (f14 w))) + ((49911 / 500000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((37149 / 500000 : ℝ) * ((w 5) * (cut107 w)) + (69689 / 1000000 : ℝ) * ((w 5) * ((-(cut114 w)))))))) + ((((15351 / 500000 : ℝ) * ((f0 w) * (f14 w)) + (49109 / 500000 : ℝ) * ((f0 w) * (f20 w))) + ((23119 / 1000000 : ℝ) * ((f0 w) * ((-(cut88 w)))) + ((961 / 25000 : ℝ) * ((f1 w) * (f14 w)) + (38111 / 250000 : ℝ) * ((f1 w) * (f20 w))))) + (((8373 / 500000 : ℝ) * ((f1 w) * ((-(cut114 w)))) + ((18619 / 1000000 : ℝ) * ((f2 w) * (f2 w)) + (2553 / 250000 : ℝ) * ((f2 w) * (f6 w)))) + ((280421 / 1000000 : ℝ) * ((f2 w) * (f8 w)) + ((584 / 15625 : ℝ) * ((f2 w) * (f9 w)) + (233059 / 1000000 : ℝ) * ((f2 w) * (f10 w))))))) + (((((27129 / 1000000 : ℝ) * ((f2 w) * (f11 w)) + (3979 / 12500 : ℝ) * ((f2 w) * (f16 w))) + ((94013 / 500000 : ℝ) * ((f2 w) * (f18 w)) + ((23381 / 250000 : ℝ) * ((f2 w) * (f20 w)) + (63059 / 250000 : ℝ) * ((f2 w) * ((-(cut0 w))))))) + (((148347 / 1000000 : ℝ) * ((f2 w) * (cut107 w)) + (236171 / 1000000 : ℝ) * ((f2 w) * ((-(cut111 w))))) + ((22631 / 500000 : ℝ) * ((f2 w) * ((-(cut112 w)))) + ((16387 / 1000000 : ℝ) * ((f3 w) * (f19 w)) + (43657 / 500000 : ℝ) * ((f5 w) * (f6 w)))))) + ((((50511 / 200000 : ℝ) * ((f5 w) * (f19 w)) + (20901 / 125000 : ℝ) * ((f5 w) * (f20 w))) + ((55759 / 1000000 : ℝ) * ((f6 w) * (f20 w)) + ((54693 / 500000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (8283 / 200000 : ℝ) * ((f6 w) * ((-(cut88 w))))))) + (((1013 / 200000 : ℝ) * ((f6 w) * (cut107 w)) + ((35561 / 500000 : ℝ) * ((f6 w) * ((-(cut112 w)))) + (120073 / 1000000 : ℝ) * ((f7 w) * (f20 w)))) + ((125409 / 1000000 : ℝ) * ((f8 w) * (cut107 w)) + ((1039 / 1000000 : ℝ) * ((f9 w) * (f20 w)) + (1523 / 100000 : ℝ) * ((f9 w) * ((-(cut112 w)))))))))) + ((((((110941 / 1000000 : ℝ) * ((f10 w) * (f14 w)) + (6397 / 200000 : ℝ) * ((f10 w) * (f19 w))) + ((1921 / 50000 : ℝ) * ((f10 w) * (f20 w)) + ((172737 / 1000000 : ℝ) * ((f10 w) * (cut107 w)) + (16899 / 1000000 : ℝ) * ((f10 w) * ((-(cut112 w))))))) + (((11847 / 250000 : ℝ) * ((f12 w) * (cut107 w)) + (22627 / 1000000 : ℝ) * ((f12 w) * ((-(cut112 w))))) + ((1343 / 31250 : ℝ) * ((f13 w) * (f14 w)) + ((20817 / 250000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (5189 / 250000 : ℝ) * ((f13 w) * (cut107 w)))))) + ((((102321 / 1000000 : ℝ) * ((f14 w) * (f16 w)) + (14699 / 1000000 : ℝ) * ((f14 w) * (cut84 w))) + ((1371 / 500000 : ℝ) * ((f14 w) * ((-(cut111 w)))) + ((110221 / 500000 : ℝ) * ((f16 w) * (f19 w)) + (9199 / 1000000 : ℝ) * ((f16 w) * ((-(cut45 w))))))) + (((24367 / 1000000 : ℝ) * ((f16 w) * ((-(cut88 w)))) + ((2421 / 250000 : ℝ) * ((f19 w) * (f20 w)) + (6831 / 100000 : ℝ) * ((f19 w) * ((-(cut45 w)))))) + ((104683 / 500000 : ℝ) * ((f19 w) * ((-(cut88 w)))) + ((12869 / 200000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (35513 / 1000000 : ℝ) * ((f20 w) * ((-(cut88 w))))))))) + (((((133189 / 1000000 : ℝ) * ((f20 w) * ((-(cut108 w)))) + (3553 / 500000 : ℝ) * (((-(cut0 w))) * ((-(cut88 w))))) + ((63877 / 1000000 : ℝ) * (((-(cut45 w))) * ((-(cut108 w)))) + ((63159 / 1000000 : ℝ) * (((-(cut45 w))) * ((-(cut111 w)))) + (5547 / 250000 : ℝ) * (((-(cut45 w))) * ((-(cut112 w))))))) + (((12117 / 250000 : ℝ) * ((cut84 w) * (cut107 w)) + ((14309 / 250000 : ℝ) * ((cut84 w) * ((-(cut112 w)))) + (191867 / 1000000 : ℝ) * (((-(cut88 w))) * (cut107 w)))) + ((42537 / 500000 : ℝ) * (((-(cut88 w))) * ((-(cut108 w)))) + ((67457 / 500000 : ℝ) * ((cut107 w) * (cut107 w)) + (132057 / 1000000 : ℝ) * ((cut107 w) * ((-(cut114 w)))))))) + ((((26003 / 1000000 : ℝ) * (((-(cut111 w))) * ((-(cut114 w)))) + (191 / 500000 : ℝ) * (((((7 * (w 0) + ((-3) * (w 1) + 6 * (w 2))) + ((-8) * (w 3) + (2 * (w 4) + (-4) * (w 5)))) + ((8 * (w 6) + ((-6) * (w 8) + w 9)) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2)) + ((991 / 1000000 : ℝ) * (((((5 * (w 0) + w 2) + ((-4) * (w 4) + ((-(w 5)) + 2 * (w 6)))) + ((2 * (w 7) + ((-2) * (w 8) + 3 * (w 9))) + (w 10 + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) + ((1067 / 1000000 : ℝ) * (((((2 * (w 0) + ((-2) * (w 1) + (-2) * (w 2))) + ((-2) * (w 3) + (4 * (w 4) + 3 * (w 6)))) + ((w 7 + ((-4) * (w 8) + (-(w 9)))) + ((-4) * (w 10) + (w 11 + 2 * (w 12)))))) ^ 2) + (337 / 500000 : ℝ) * (((((8 * (w 0) + (-3) * (w 1)) + (w 2 + (2 * (w 4) + (-2) * (w 5)))) + ((4 * (w 6) + (-6) * (w 8)) + (2 * (w 10) + ((-3) * (w 11) + 4 * (w 12)))))) ^ 2)))) + (((229 / 1000000 : ℝ) * (((((5 * (w 0) + (5 * (w 1) + 7 * (w 2))) + ((-3) * (w 3) + ((-5) * (w 4) + (-5) * (w 5)))) + (((-8) * (w 6) + (7 * (w 7) + 3 * (w 8))) + ((-7) * (w 9) + (2 * (w 10) + (-4) * (w 11)))))) ^ 2) + ((607 / 12800000 : ℝ) * (w 0 * w 0) + (2771 / 32000000 : ℝ) * (w 0 * w 1))) + ((2099 / 32000000 : ℝ) * (w 0 * w 2) + ((3379 / 32000000 : ℝ) * (w 0 * w 3) + (1999 / 32000000 : ℝ) * (w 0 * w 4)))))))) + (((((((2423 / 32000000 : ℝ) * (w 0 * w 5) + (1503 / 32000000 : ℝ) * (w 0 * w 6)) + ((2951 / 32000000 : ℝ) * (w 0 * w 7) + ((2527 / 32000000 : ℝ) * (w 0 * w 8) + (2047 / 32000000 : ℝ) * (w 0 * w 9)))) + (((2387 / 32000000 : ℝ) * (w 0 * w 10) + (447 / 6400000 : ℝ) * (w 0 * w 11)) + ((2843 / 32000000 : ℝ) * (w 0 * w 12) + ((2827 / 64000000 : ℝ) * (w 1 * w 1) + (131 / 1280000 : ℝ) * (w 1 * w 2))))) + ((((1867 / 32000000 : ℝ) * (w 1 * w 3) + (2087 / 32000000 : ℝ) * (w 1 * w 4)) + ((1967 / 32000000 : ℝ) * (w 1 * w 5) + ((2167 / 32000000 : ℝ) * (w 1 * w 6) + (2751 / 32000000 : ℝ) * (w 1 * w 7)))) + (((2583 / 32000000 : ℝ) * (w 1 * w 8) + ((2167 / 32000000 : ℝ) * (w 1 * w 9) + (527 / 6400000 : ℝ) * (w 1 * w 10))) + ((1939 / 32000000 : ℝ) * (w 1 * w 11) + ((471 / 6400000 : ℝ) * (w 1 * w 12) + (2379 / 64000000 : ℝ) * (w 2 * w 2)))))) + (((((131 / 1280000 : ℝ) * (w 2 * w 3) + (1671 / 32000000 : ℝ) * (w 2 * w 4)) + ((2511 / 32000000 : ℝ) * (w 2 * w 5) + ((759 / 32000000 : ℝ) * (w 2 * w 6) + (119 / 1280000 : ℝ) * (w 2 * w 7)))) + (((3383 / 32000000 : ℝ) * (w 2 * w 8) + ((1847 / 32000000 : ℝ) * (w 2 * w 9) + (99 / 1280000 : ℝ) * (w 2 * w 10))) + ((2611 / 32000000 : ℝ) * (w 2 * w 11) + ((2163 / 32000000 : ℝ) * (w 2 * w 12) + (1227 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((2791 / 32000000 : ℝ) * (w 3 * w 4) + (2864751 / 32000000 : ℝ) * (w 3 * w 5)) + ((3927 / 32000000 : ℝ) * (w 3 * w 6) + ((87 / 1280000 : ℝ) * (w 3 * w 7) + (1431 / 32000000 : ℝ) * (w 3 * w 8)))) + (((2871 / 32000000 : ℝ) * (w 3 * w 9) + ((2827 / 32000000 : ℝ) * (w 3 * w 10) + (1747 / 32000000 : ℝ) * (w 3 * w 11))) + ((107 / 1280000 : ℝ) * (w 3 * w 12) + ((123 / 2560000 : ℝ) * (w 4 * w 4) + (2859 / 32000000 : ℝ) * (w 4 * w 5))))))) + ((((((2739 / 32000000 : ℝ) * (w 4 * w 6) + (2043 / 32000000 : ℝ) * (w 4 * w 7)) + ((2131 / 32000000 : ℝ) * (w 4 * w 8) + ((2611 / 32000000 : ℝ) * (w 4 * w 9) + (411 / 6400000 : ℝ) * (w 4 * w 10)))) + (((3151 / 32000000 : ℝ) * (w 4 * w 11) + (2479 / 32000000 : ℝ) * (w 4 * w 12)) + ((2451 / 64000000 : ℝ) * (w 5 * w 5) + ((3419 / 32000000 : ℝ) * (w 5 * w 6) + (2019 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((1979 / 32000000 : ℝ) * (w 5 * w 8) + (2907 / 32000000 : ℝ) * (w 5 * w 9)) + ((2447 / 32000000 : ℝ) * (w 5 * w 10) + ((2423 / 32000000 : ℝ) * (w 5 * w 11) + (491 / 6400000 : ℝ) * (w 5 * w 12)))) + (((91 / 2560000 : ℝ) * (w 6 * w 6) + ((1899 / 32000000 : ℝ) * (w 6 * w 7) + (2627 / 32000000 : ℝ) * (w 6 * w 8))) + ((583 / 6400000 : ℝ) * (w 6 * w 9) + ((1943 / 32000000 : ℝ) * (w 6 * w 10) + (3391 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((499 / 6400000 : ℝ) * (w 6 * w 12) + (3059 / 64000000 : ℝ) * (w 7 * w 7)) + ((2571 / 32000000 : ℝ) * (w 7 * w 8) + ((1963 / 32000000 : ℝ) * (w 7 * w 9) + (2559 / 32000000 : ℝ) * (w 7 * w 10)))) + (((411 / 6400000 : ℝ) * (w 7 * w 11) + ((2471 / 32000000 : ℝ) * (w 7 * w 12) + (2659 / 64000000 : ℝ) * (w 8 * w 8))) + ((2339 / 32000000 : ℝ) * (w 8 * w 9) + ((2807 / 32000000 : ℝ) * (w 8 * w 10) + (403 / 6400000 : ℝ) * (w 8 * w 11))))) + ((((2207 / 32000000 : ℝ) * (w 8 * w 12) + (3043 / 64000000 : ℝ) * (w 9 * w 9)) + ((2327 / 32000000 : ℝ) * (w 9 * w 10) + ((2623 / 32000000 : ℝ) * (w 9 * w 11) + (2399 / 32000000 : ℝ) * (w 9 * w 12)))) + (((2763 / 64000000 : ℝ) * (w 10 * w 10) + ((2387 / 32000000 : ℝ) * (w 10 * w 11) + (2387 / 32000000 : ℝ) * (w 10 * w 12))) + ((2587 / 64000000 : ℝ) * (w 11 * w 11) + ((479 / 6400000 : ℝ) * (w 11 * w 12) + (2779 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h39)) (mul_nonneg (by norm_num) (mul_nonneg h5 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h40)) (mul_nonneg (by norm_num) (mul_nonneg h5 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h27)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h44)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h44)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (mul_nonneg (by norm_num) (mul_nonneg h25 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h29 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (mul_nonneg (by norm_num) (mul_nonneg h35 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h44)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h45)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut114, take112_0, take112_1, take112_2, take112_3, take112_4, take112_5, take112_6, take112_7, take112_8, take112_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take112_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take112_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take112_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take112_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take112_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take112_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take112_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take112_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take112_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take112_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell112
end E128Session82f0.QFull
