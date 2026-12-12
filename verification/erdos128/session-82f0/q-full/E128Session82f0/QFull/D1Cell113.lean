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

def take113_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take113_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))

def take113_2 (w : W) : W := fun i => match i.val with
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

def take113_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take113_4 (w : W) : W := fun i => match i.val with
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

def take113_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take113_6 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))

def take113_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take113_8 (w : W) : W := fun i => match i.val with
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

theorem cell113 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ (-(cut108 w)))
    (h42 : 0 ≤ (-(cut110 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + (f7 w + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * (cut107 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap0 : ∀ i, 0 ≤ take113_0 w i ∧ take113_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take113_0 w) = mass w / 2 := by
    norm_num [mass, take113_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f14 w)) + (cut107 w + (2 * ((-(cut108 w))) + (-(cut110 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap1 : ∀ i, 0 ≤ take113_1 w i ∧ take113_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take113_1 w) = mass w / 2 := by
    norm_num [mass, take113_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + (f7 w + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * (cut107 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap2 : ∀ i, 0 ≤ take113_2 w i ∧ take113_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take113_2 w) = mass w / 2 := by
    norm_num [mass, take113_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f13 w)) + ((-(cut108 w)) + ((-(cut110 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut110 w)) + (w 2 + w 3)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap3 : ∀ i, 0 ≤ take113_3 w i ∧ take113_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
  have mass3 : mass (take113_3 w) = mass w / 2 := by
    norm_num [mass, take113_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f13 w + ((-(cut108 w)) + (-(cut110 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut85 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap4 : ∀ i, 0 ≤ take113_4 w i ∧ take113_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take113_4 w) = mass w / 2 := by
    norm_num [mass, take113_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f13 w + ((-(cut108 w)) + (-(cut110 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi5 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f5 w + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * (cut107 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap5 : ∀ i, 0 ≤ take113_5 w i ∧ take113_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take113_5 w) = mass w / 2 := by
    norm_num [mass, take113_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + 2 * (f10 w)) + (f13 w + ((-(cut108 w)) + (-(cut110 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap6 : ∀ i, 0 ≤ take113_6 w i ∧ take113_6 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take113_6 w) = mass w / 2 := by
    norm_num [mass, take113_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap7 : ∀ i, 0 ≤ take113_7 w i ∧ take113_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass7 : mass (take113_7 w) = mass w / 2 := by
    norm_num [mass, take113_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + (f7 w + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * (cut107 w) + (1 / 2 : ℝ) * ((-(cut110 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110] ; ring
  have cap8 : ∀ i, 0 ≤ take113_8 w i ∧ take113_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take113_8 w) = mass w / 2 := by
    norm_num [mass, take113_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((7 / 100 : ℝ) * (energy (take113_0 w)) + (11 / 125 : ℝ) * (energy (take113_1 w))) + ((29 / 1000 : ℝ) * (energy (take113_2 w)) + (29 / 200 : ℝ) * (energy (take113_3 w)))) + (((71 / 500 : ℝ) * (energy (take113_4 w)) + (11 / 1000 : ℝ) * (energy (take113_5 w))) + ((19 / 1000 : ℝ) * (energy (take113_6 w)) + ((79 / 500 : ℝ) * (energy (take113_7 w)) + (169 / 500 : ℝ) * (energy (take113_8 w)))))) := by
    calc
      0 ≤ ((((((((63 / 250 : ℝ) * ((w 0) * (f7 w)) + (91 / 500 : ℝ) * ((w 0) * ((-(cut108 w))))) + ((177 / 500 : ℝ) * ((w 2) * (f6 w)) + (177 / 500 : ℝ) * ((w 3) * (f6 w)))) + (((39 / 500 : ℝ) * ((w 7) * ((-(cut110 w)))) + (251 / 1000 : ℝ) * ((w 11) * (f20 w))) + ((33 / 1000 : ℝ) * ((f0 w) * (f20 w)) + ((181 / 1000 : ℝ) * ((f0 w) * ((-(cut110 w)))) + (49 / 200 : ℝ) * ((f1 w) * (f2 w)))))) + ((((4 / 125 : ℝ) * ((f1 w) * (f20 w)) + (3 / 200 : ℝ) * ((f1 w) * ((-(cut110 w))))) + ((79 / 200 : ℝ) * ((f2 w) * (f2 w)) + (11 / 125 : ℝ) * ((f2 w) * (f5 w)))) + (((257 / 1000 : ℝ) * ((f2 w) * (f6 w)) + (69 / 500 : ℝ) * ((f2 w) * (f13 w))) + ((203 / 500 : ℝ) * ((f2 w) * (f18 w)) + ((21 / 250 : ℝ) * ((f2 w) * (f19 w)) + (67 / 250 : ℝ) * ((f2 w) * (f20 w))))))) + (((((13 / 250 : ℝ) * ((f2 w) * (cut84 w)) + (19 / 500 : ℝ) * ((f2 w) * ((-(cut108 w))))) + ((13 / 20 : ℝ) * ((f2 w) * ((-(cut110 w)))) + (27 / 1000 : ℝ) * ((f3 w) * (f14 w)))) + (((181 / 1000 : ℝ) * ((f4 w) * ((-(cut110 w)))) + (29 / 100 : ℝ) * ((f5 w) * (f6 w))) + ((59 / 500 : ℝ) * ((f5 w) * (f7 w)) + ((257 / 1000 : ℝ) * ((f5 w) * (f10 w)) + (79 / 250 : ℝ) * ((f5 w) * (f13 w)))))) + ((((29 / 100 : ℝ) * ((f5 w) * (f20 w)) + (209 / 1000 : ℝ) * ((f5 w) * (cut107 w))) + ((717 / 1000 : ℝ) * ((f5 w) * ((-(cut110 w)))) + ((11 / 1000 : ℝ) * ((f6 w) * (f7 w)) + (43 / 500 : ℝ) * ((f6 w) * (f10 w))))) + (((21 / 1000 : ℝ) * ((f6 w) * (f14 w)) + (241 / 1000 : ℝ) * ((f6 w) * (f19 w))) + ((23 / 1000 : ℝ) * ((f6 w) * ((-(cut110 w)))) + ((201 / 500 : ℝ) * ((f7 w) * (cut107 w)) + (21 / 1000 : ℝ) * ((f9 w) * (cut107 w)))))))) + ((((((107 / 1000 : ℝ) * ((f10 w) * (f10 w)) + (1 / 200 : ℝ) * ((f10 w) * (f11 w))) + ((209 / 1000 : ℝ) * ((f10 w) * (f14 w)) + (43 / 500 : ℝ) * ((f10 w) * (f19 w)))) + (((21 / 500 : ℝ) * ((f10 w) * (f20 w)) + (34 / 125 : ℝ) * ((f10 w) * ((-(cut110 w))))) + ((59 / 500 : ℝ) * ((f13 w) * (f13 w)) + ((107 / 1000 : ℝ) * ((f13 w) * (f14 w)) + (11 / 50 : ℝ) * ((f13 w) * (cut84 w)))))) + ((((2 / 125 : ℝ) * ((f14 w) * (f20 w)) + (27 / 1000 : ℝ) * ((f14 w) * (cut107 w))) + ((43 / 250 : ℝ) * ((f14 w) * ((-(cut108 w)))) + (327 / 1000 : ℝ) * ((f14 w) * ((-(cut110 w)))))) + (((181 / 1000 : ℝ) * ((f15 w) * ((-(cut110 w)))) + (11 / 1000 : ℝ) * ((f18 w) * (f20 w))) + ((231 / 1000 : ℝ) * ((f19 w) * (f20 w)) + ((627 / 1000 : ℝ) * ((f19 w) * (cut107 w)) + (84 / 125 : ℝ) * ((f19 w) * ((-(cut110 w))))))))) + (((((33 / 1000 : ℝ) * ((f20 w) * ((-(cut88 w)))) + (391 / 1000 : ℝ) * (((-(cut108 w))) * ((-(cut108 w))))) + ((403 / 1000 : ℝ) * (((-(cut108 w))) * ((-(cut110 w)))) + (137 / 16000 : ℝ) * (w 0 * w 0))) + (((11 / 2000 : ℝ) * (w 0 * w 1) + (1397 / 4000 : ℝ) * (w 0 * w 2)) + ((21 / 4000 : ℝ) * (w 0 * w 3) + ((51 / 8000 : ℝ) * (w 0 * w 4) + (41 / 8000 : ℝ) * (w 0 * w 5))))) + ((((41 / 8000 : ℝ) * (w 0 * w 6) + (1 / 160 : ℝ) * (w 0 * w 7)) + ((41 / 8000 : ℝ) * (w 0 * w 8) + ((29 / 4000 : ℝ) * (w 0 * w 9) + (49 / 8000 : ℝ) * (w 0 * w 10)))) + (((11 / 2000 : ℝ) * (w 0 * w 11) + (13 / 2000 : ℝ) * (w 0 * w 12)) + ((47 / 16000 : ℝ) * (w 1 * w 1) + ((9 / 1600 : ℝ) * (w 1 * w 2) + (9 / 1600 : ℝ) * (w 1 * w 3)))))))) + (((((((23 / 4000 : ℝ) * (w 1 * w 4) + (11 / 2000 : ℝ) * (w 1 * w 5)) + ((11 / 2000 : ℝ) * (w 1 * w 6) + (53 / 8000 : ℝ) * (w 1 * w 7))) + (((11 / 2000 : ℝ) * (w 1 * w 8) + (53 / 8000 : ℝ) * (w 1 * w 9)) + ((11 / 2000 : ℝ) * (w 1 * w 10) + ((11 / 1600 : ℝ) * (w 1 * w 11) + (47 / 8000 : ℝ) * (w 1 * w 12))))) + ((((27 / 16000 : ℝ) * (w 2 * w 2) + (27 / 8000 : ℝ) * (w 2 * w 3)) + ((9 / 2000 : ℝ) * (w 2 * w 4) + (29 / 4000 : ℝ) * (w 2 * w 5))) + (((29 / 4000 : ℝ) * (w 2 * w 6) + (43 / 8000 : ℝ) * (w 2 * w 7)) + ((1 / 160 : ℝ) * (w 2 * w 8) + ((43 / 8000 : ℝ) * (w 2 * w 9) + (1 / 160 : ℝ) * (w 2 * w 10)))))) + (((((53 / 8000 : ℝ) * (w 2 * w 11) + (9 / 1600 : ℝ) * (w 2 * w 12)) + ((27 / 16000 : ℝ) * (w 3 * w 3) + (9 / 2000 : ℝ) * (w 3 * w 4))) + (((61 / 160 : ℝ) * (w 3 * w 5) + (29 / 4000 : ℝ) * (w 3 * w 6)) + ((43 / 8000 : ℝ) * (w 3 * w 7) + ((1 / 160 : ℝ) * (w 3 * w 8) + (43 / 8000 : ℝ) * (w 3 * w 9))))) + ((((1 / 160 : ℝ) * (w 3 * w 10) + (53 / 8000 : ℝ) * (w 3 * w 11)) + ((9 / 1600 : ℝ) * (w 3 * w 12) + ((9 / 3200 : ℝ) * (w 4 * w 4) + (51 / 8000 : ℝ) * (w 4 * w 5)))) + (((51 / 8000 : ℝ) * (w 4 * w 6) + (9 / 2000 : ℝ) * (w 4 * w 7)) + ((51 / 8000 : ℝ) * (w 4 * w 8) + ((9 / 2000 : ℝ) * (w 4 * w 9) + (51 / 8000 : ℝ) * (w 4 * w 10))))))) + ((((((23 / 4000 : ℝ) * (w 4 * w 11) + (23 / 4000 : ℝ) * (w 4 * w 12)) + ((57 / 16000 : ℝ) * (w 5 * w 5) + (57 / 8000 : ℝ) * (w 5 * w 6))) + (((17 / 4000 : ℝ) * (w 5 * w 7) + (49 / 8000 : ℝ) * (w 5 * w 8)) + ((17 / 4000 : ℝ) * (w 5 * w 9) + ((57 / 8000 : ℝ) * (w 5 * w 10) + (7 / 2000 : ℝ) * (w 5 * w 11))))) + ((((13 / 2000 : ℝ) * (w 5 * w 12) + (57 / 16000 : ℝ) * (w 6 * w 6)) + ((17 / 4000 : ℝ) * (w 6 * w 7) + ((49 / 8000 : ℝ) * (w 6 * w 8) + (17 / 4000 : ℝ) * (w 6 * w 9)))) + (((57 / 8000 : ℝ) * (w 6 * w 10) + (7 / 2000 : ℝ) * (w 6 * w 11)) + ((13 / 2000 : ℝ) * (w 6 * w 12) + ((43 / 16000 : ℝ) * (w 7 * w 7) + (1 / 160 : ℝ) * (w 7 * w 8)))))) + (((((51 / 8000 : ℝ) * (w 7 * w 9) + (17 / 4000 : ℝ) * (w 7 * w 10)) + ((53 / 8000 : ℝ) * (w 7 * w 11) + (9 / 1600 : ℝ) * (w 7 * w 12))) + (((41 / 16000 : ℝ) * (w 8 * w 8) + (21 / 4000 : ℝ) * (w 8 * w 9)) + ((49 / 8000 : ℝ) * (w 8 * w 10) + ((9 / 2000 : ℝ) * (w 8 * w 11) + (13 / 2000 : ℝ) * (w 8 * w 12))))) + ((((59 / 16000 : ℝ) * (w 9 * w 9) + (17 / 4000 : ℝ) * (w 9 * w 10)) + ((69 / 8000 : ℝ) * (w 9 * w 11) + ((37 / 8000 : ℝ) * (w 9 * w 12) + (57 / 16000 : ℝ) * (w 10 * w 10)))) + (((9 / 2000 : ℝ) * (w 10 * w 11) + (11 / 2000 : ℝ) * (w 10 * w 12)) + ((47 / 16000 : ℝ) * (w 11 * w 11) + ((39 / 8000 : ℝ) * (w 11 * w 12) + (47 / 16000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h19)) (mul_nonneg (by norm_num) (mul_nonneg h3 h19)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h42)) (mul_nonneg (by norm_num) (mul_nonneg h11 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (mul_nonneg (by norm_num) (mul_nonneg h16 h27)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h42)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h27)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h24))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h41)) (mul_nonneg (by norm_num) (mul_nonneg h27 h42)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h41 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h42)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, take113_0, take113_1, take113_2, take113_3, take113_4, take113_5, take113_6, take113_7, take113_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take113_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take113_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take113_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take113_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take113_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take113_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take113_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take113_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take113_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell113
end E128Session82f0.QFull
