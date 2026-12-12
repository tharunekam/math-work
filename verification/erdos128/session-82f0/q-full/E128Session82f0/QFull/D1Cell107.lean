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

def take107_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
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
  | 11 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take107_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take107_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 11 => w 11
  | _ => 0

def take107_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take107_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take107_5 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | _ => w 12

def take107_6 (w : W) : W := fun i => match i.val with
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

def take107_7 (w : W) : W := fun i => match i.val with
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

theorem cell107 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h24 : 0 ≤ f11 w)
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
    (h36 : 0 ≤ (-(cut76 w)))
    (_h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ cut108 w)
    (h42 : 0 ≤ (-(cut109 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap0 : ∀ i, 0 ≤ take107_0 w i ∧ take107_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take107_0 w) = mass w / 2 := by
    norm_num [mass, take107_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut109 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap1 : ∀ i, 0 ≤ take107_1 w i ∧ take107_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take107_1 w) = mass w / 2 := by
    norm_num [mass, take107_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap2 : ∀ i, 0 ≤ take107_2 w i ∧ take107_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take107_2 w) = mass w / 2 := by
    norm_num [mass, take107_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi3 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap3 : ∀ i, 0 ≤ take107_3 w i ∧ take107_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take107_3 w) = mass w / 2 := by
    norm_num [mass, take107_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f9 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap4 : ∀ i, 0 ≤ take107_4 w i ∧ take107_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take107_4 w) = mass w / 2 := by
    norm_num [mass, take107_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap5 : ∀ i, 0 ≤ take107_5 w i ∧ take107_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take107_5 w) = mass w / 2 := by
    norm_num [mass, take107_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap6 : ∀ i, 0 ≤ take107_6 w i ∧ take107_6 w i ≤ w i := by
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
  have mass6 : mass (take107_6 w) = mass w / 2 := by
    norm_num [mass, take107_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut109 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap7 : ∀ i, 0 ≤ take107_7 w i ∧ take107_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take107_7 w) = mass w / 2 := by
    norm_num [mass, take107_7] ; ring
  have square0 : 0 ≤ (577 / 200000 : ℝ) * ((((2 * (w 0) + (w 2 + (-2) * (w 4))) + ((w 7 + (-(w 8))) + (w 10 + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (3323 / 1000000 : ℝ) * (((((w 0 + (-4) * (w 1)) + (w 2 + (-(w 3)))) + ((w 6 + (-2) * (w 7)) + (2 * (w 8) + (6 * (w 9) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((7239 / 1000000 : ℝ) * (energy (take107_0 w)) + (18377 / 1000000 : ℝ) * (energy (take107_1 w))) + ((51417 / 250000 : ℝ) * (energy (take107_2 w)) + (209921 / 1000000 : ℝ) * (energy (take107_3 w)))) + (((1333 / 100000 : ℝ) * (energy (take107_4 w)) + (12623 / 250000 : ℝ) * (energy (take107_5 w))) + ((191861 / 1000000 : ℝ) * (energy (take107_6 w)) + (37889 / 125000 : ℝ) * (energy (take107_7 w))))) := by
    calc
      0 ≤ ((((((((11573 / 31250 : ℝ) * ((w 0) * (f7 w)) + (27309 / 1000000 : ℝ) * ((w 0) * (f8 w))) + ((50277 / 250000 : ℝ) * ((w 0) * (f9 w)) + ((139129 / 1000000 : ℝ) * ((w 0) * (f19 w)) + (11789 / 500000 : ℝ) * ((w 0) * ((-(cut88 w))))))) + (((25009 / 500000 : ℝ) * ((w 0) * (cut108 w)) + (51847 / 1000000 : ℝ) * ((w 0) * ((-(cut109 w))))) + ((3557 / 200000 : ℝ) * ((w 3) * (f7 w)) + ((181 / 1000000 : ℝ) * ((w 3) * (f10 w)) + (16179 / 1000000 : ℝ) * ((w 3) * ((-(cut88 w)))))))) + ((((20641 / 250000 : ℝ) * ((w 4) * (f3 w)) + (11087 / 250000 : ℝ) * ((w 4) * (f5 w))) + ((68457 / 1000000 : ℝ) * ((w 4) * (f20 w)) + ((2431 / 200000 : ℝ) * ((w 4) * ((-(cut45 w)))) + (2159 / 200000 : ℝ) * ((w 5) * (f7 w))))) + (((15729 / 500000 : ℝ) * ((w 5) * (f12 w)) + ((14543 / 1000000 : ℝ) * ((w 5) * (f14 w)) + (111 / 1000000 : ℝ) * ((w 5) * (f15 w)))) + ((1717 / 500000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((16281 / 500000 : ℝ) * ((w 12) * (f20 w)) + (1377 / 15625 : ℝ) * ((f0 w) * (f5 w))))))) + (((((59 / 10000 : ℝ) * ((f0 w) * (f14 w)) + (1801 / 1000000 : ℝ) * ((f0 w) * (f20 w))) + ((151101 / 1000000 : ℝ) * ((f1 w) * (f2 w)) + ((40651 / 1000000 : ℝ) * ((f1 w) * (f14 w)) + (39941 / 500000 : ℝ) * ((f1 w) * (f19 w))))) + (((308207 / 1000000 : ℝ) * ((f1 w) * (f20 w)) + ((8461 / 500000 : ℝ) * ((f1 w) * ((-(cut45 w)))) + (21869 / 500000 : ℝ) * ((f1 w) * ((-(cut88 w)))))) + ((919 / 40000 : ℝ) * ((f1 w) * (cut108 w)) + ((79697 / 1000000 : ℝ) * ((f2 w) * (f2 w)) + (218943 / 1000000 : ℝ) * ((f2 w) * (f6 w)))))) + ((((56267 / 1000000 : ℝ) * ((f2 w) * (f9 w)) + (398569 / 1000000 : ℝ) * ((f2 w) * (f10 w))) + ((115253 / 200000 : ℝ) * ((f2 w) * (f16 w)) + ((75413 / 1000000 : ℝ) * ((f2 w) * (f18 w)) + (21371 / 500000 : ℝ) * ((f2 w) * (f20 w))))) + (((12163 / 1000000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((6893 / 250000 : ℝ) * ((f2 w) * ((-(cut88 w)))) + (2359 / 500000 : ℝ) * ((f3 w) * (f3 w)))) + ((2159 / 1000000 : ℝ) * ((f3 w) * (f12 w)) + ((9711 / 250000 : ℝ) * ((f3 w) * (f15 w)) + (2089 / 125000 : ℝ) * ((f3 w) * (f20 w)))))))) + ((((((38011 / 1000000 : ℝ) * ((f3 w) * ((-(cut45 w)))) + (50053 / 500000 : ℝ) * ((f3 w) * ((-(cut76 w))))) + ((479 / 100000 : ℝ) * ((f5 w) * (f6 w)) + ((6397 / 200000 : ℝ) * ((f5 w) * (f8 w)) + (22237 / 1000000 : ℝ) * ((f5 w) * (f19 w))))) + (((151181 / 500000 : ℝ) * ((f5 w) * (f20 w)) + (6653 / 200000 : ℝ) * ((f5 w) * ((-(cut88 w))))) + ((6159 / 62500 : ℝ) * ((f6 w) * (f6 w)) + ((54771 / 500000 : ℝ) * ((f6 w) * (f7 w)) + (150637 / 1000000 : ℝ) * ((f6 w) * (f20 w)))))) + ((((2221 / 50000 : ℝ) * ((f7 w) * (f10 w)) + (413 / 10000 : ℝ) * ((f7 w) * (cut107 w))) + ((83127 / 1000000 : ℝ) * ((f8 w) * (f20 w)) + ((27779 / 1000000 : ℝ) * ((f9 w) * (f9 w)) + (26523 / 1000000 : ℝ) * ((f9 w) * ((-(cut88 w))))))) + (((490351 / 1000000 : ℝ) * ((f10 w) * (f14 w)) + ((3941 / 1000000 : ℝ) * ((f10 w) * (f19 w)) + (2367 / 1000000 : ℝ) * ((f10 w) * ((-(cut85 w)))))) + ((319 / 1250 : ℝ) * ((f10 w) * ((-(cut109 w)))) + ((60521 / 1000000 : ℝ) * ((f12 w) * (f13 w)) + (1349 / 250000 : ℝ) * ((f13 w) * (f14 w))))))) + (((((719 / 62500 : ℝ) * ((f13 w) * (f19 w)) + (7371 / 250000 : ℝ) * ((f13 w) * ((-(cut76 w))))) + ((6461 / 40000 : ℝ) * ((f14 w) * (f16 w)) + ((621 / 2000 : ℝ) * ((f14 w) * (f19 w)) + (609 / 250000 : ℝ) * ((f15 w) * (f19 w))))) + (((81687 / 500000 : ℝ) * ((f16 w) * (f19 w)) + ((15893 / 200000 : ℝ) * ((f16 w) * ((-(cut76 w)))) + (4731 / 200000 : ℝ) * ((f18 w) * ((-(cut88 w)))))) + ((10031 / 62500 : ℝ) * ((f19 w) * (f20 w)) + ((2467 / 500000 : ℝ) * ((f19 w) * ((-(cut0 w)))) + (35061 / 1000000 : ℝ) * ((f19 w) * ((-(cut85 w)))))))) + ((((11671 / 250000 : ℝ) * ((f19 w) * ((-(cut88 w)))) + (63337 / 200000 : ℝ) * ((f19 w) * (cut108 w))) + ((20159 / 250000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((11479 / 500000 : ℝ) * (((-(cut0 w))) * ((-(cut88 w)))) + (8767 / 62500 : ℝ) * ((cut107 w) * (cut108 w))))) + (((577 / 200000 : ℝ) * ((((2 * (w 0) + (w 2 + (-2) * (w 4))) + ((w 7 + (-(w 8))) + (w 10 + (-(w 11)))))) ^ 2) + ((3323 / 1000000 : ℝ) * (((((w 0 + (-4) * (w 1)) + (w 2 + (-(w 3)))) + ((w 6 + (-2) * (w 7)) + (2 * (w 8) + (6 * (w 9) + (-2) * (w 12)))))) ^ 2) + (1829 / 32000000 : ℝ) * (w 0 * w 0))) + ((1751 / 16000000 : ℝ) * (w 0 * w 1) + ((1849 / 16000000 : ℝ) * (w 0 * w 2) + (1787 / 16000000 : ℝ) * (w 0 * w 3)))))))) + (((((((1793 / 16000000 : ℝ) * (w 0 * w 4) + (1817 / 16000000 : ℝ) * (w 0 * w 5)) + ((1829 / 16000000 : ℝ) * (w 0 * w 6) + ((363 / 3200000 : ℝ) * (w 0 * w 7) + (1837 / 16000000 : ℝ) * (w 0 * w 8)))) + (((379 / 3200000 : ℝ) * (w 0 * w 9) + (1789 / 16000000 : ℝ) * (w 0 * w 10)) + ((1823 / 16000000 : ℝ) * (w 0 * w 11) + ((1759 / 16000000 : ℝ) * (w 0 * w 12) + (1993 / 32000000 : ℝ) * (w 1 * w 1))))) + ((((1771 / 16000000 : ℝ) * (w 1 * w 2) + (1869 / 16000000 : ℝ) * (w 1 * w 3)) + ((1811 / 16000000 : ℝ) * (w 1 * w 4) + ((367 / 3200000 : ℝ) * (w 1 * w 5) + (1783 / 16000000 : ℝ) * (w 1 * w 6)))) + (((1929 / 16000000 : ℝ) * (w 1 * w 7) + ((1711 / 16000000 : ℝ) * (w 1 * w 8) + (1497 / 16000000 : ℝ) * (w 1 * w 9))) + ((1807 / 16000000 : ℝ) * (w 1 * w 10) + ((73 / 640000 : ℝ) * (w 1 * w 11) + (381 / 3200000 : ℝ) * (w 1 * w 12)))))) + (((((1837 / 32000000 : ℝ) * (w 2 * w 2) + (1823 / 16000000 : ℝ) * (w 2 * w 3)) + ((1829 / 16000000 : ℝ) * (w 2 * w 4) + ((1821 / 16000000 : ℝ) * (w 2 * w 5) + (1833 / 16000000 : ℝ) * (w 2 * w 6)))) + (((351 / 3200000 : ℝ) * (w 2 * w 7) + ((1841 / 16000000 : ℝ) * (w 2 * w 8) + (1883 / 16000000 : ℝ) * (w 2 * w 9))) + ((1809 / 16000000 : ℝ) * (w 2 * w 10) + ((359 / 3200000 : ℝ) * (w 2 * w 11) + (1811 / 16000000 : ℝ) * (w 2 * w 12))))) + ((((1873 / 32000000 : ℝ) * (w 3 * w 3) + (1847 / 16000000 : ℝ) * (w 3 * w 4)) + ((5646063 / 16000000 : ℝ) * (w 3 * w 5) + ((1787 / 16000000 : ℝ) * (w 3 * w 6) + (1821 / 16000000 : ℝ) * (w 3 * w 7)))) + (((1779 / 16000000 : ℝ) * (w 3 * w 8) + ((1741 / 16000000 : ℝ) * (w 3 * w 9) + (1811 / 16000000 : ℝ) * (w 3 * w 10))) + ((1781 / 16000000 : ℝ) * (w 3 * w 11) + ((1861 / 16000000 : ℝ) * (w 3 * w 12) + (1853 / 32000000 : ℝ) * (w 4 * w 4))))))) + ((((((1781 / 16000000 : ℝ) * (w 4 * w 5) + (1793 / 16000000 : ℝ) * (w 4 * w 6)) + ((1779 / 16000000 : ℝ) * (w 4 * w 7) + ((1817 / 16000000 : ℝ) * (w 4 * w 8) + (1827 / 16000000 : ℝ) * (w 4 * w 9)))) + (((1801 / 16000000 : ℝ) * (w 4 * w 10) + ((1787 / 16000000 : ℝ) * (w 4 * w 11) + (367 / 3200000 : ℝ) * (w 4 * w 12))) + ((1773 / 32000000 : ℝ) * (w 5 * w 5) + ((357 / 3200000 : ℝ) * (w 5 * w 6) + (1803 / 16000000 : ℝ) * (w 5 * w 7))))) + ((((1793 / 16000000 : ℝ) * (w 5 * w 8) + (367 / 3200000 : ℝ) * (w 5 * w 9)) + ((1809 / 16000000 : ℝ) * (w 5 * w 10) + ((359 / 3200000 : ℝ) * (w 5 * w 11) + (1811 / 16000000 : ℝ) * (w 5 * w 12)))) + (((1797 / 32000000 : ℝ) * (w 6 * w 6) + ((1783 / 16000000 : ℝ) * (w 6 * w 7) + (1821 / 16000000 : ℝ) * (w 6 * w 8))) + ((1911 / 16000000 : ℝ) * (w 6 * w 9) + ((361 / 3200000 : ℝ) * (w 6 * w 10) + (1807 / 16000000 : ℝ) * (w 6 * w 11)))))) + (((((71 / 640000 : ℝ) * (w 6 * w 12) + (1833 / 32000000 : ℝ) * (w 7 * w 7)) + ((1791 / 16000000 : ℝ) * (w 7 * w 8) + ((1641 / 16000000 : ℝ) * (w 7 * w 9) + (1823 / 16000000 : ℝ) * (w 7 * w 10)))) + (((1809 / 16000000 : ℝ) * (w 7 * w 11) + ((1873 / 16000000 : ℝ) * (w 7 * w 12) + (369 / 6400000 : ℝ) * (w 8 * w 8))) + ((1983 / 16000000 : ℝ) * (w 8 * w 9) + ((1797 / 16000000 : ℝ) * (w 8 * w 10) + (363 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((347 / 3200000 : ℝ) * (w 8 * w 12) + (2249 / 32000000 : ℝ) * (w 9 * w 9)) + ((1823 / 16000000 : ℝ) * (w 9 * w 10) + ((1809 / 16000000 : ℝ) * (w 9 * w 11) + (333 / 3200000 : ℝ) * (w 9 * w 12)))) + (((1813 / 32000000 : ℝ) * (w 10 * w 10) + ((363 / 3200000 : ℝ) * (w 10 * w 11) + (1799 / 16000000 : ℝ) * (w 10 * w 12))) + ((1817 / 32000000 : ℝ) * (w 11 * w 11) + ((1817 / 16000000 : ℝ) * (w 11 * w 12) + (1881 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h0 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h41)) (mul_nonneg (by norm_num) (mul_nonneg h0 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (mul_nonneg (by norm_num) (mul_nonneg h4 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h18))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h27)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h14 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h16 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h28)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (mul_nonneg (by norm_num) (mul_nonneg h16 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h22)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h26)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h32)) (mul_nonneg (by norm_num) (mul_nonneg h26 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h31 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))))) (add_nonneg (add_nonneg square0 (add_nonneg square1 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109, take107_0, take107_1, take107_2, take107_3, take107_4, take107_5, take107_6, take107_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take107_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take107_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take107_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take107_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take107_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take107_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take107_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take107_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell107
end E128Session82f0.QFull
