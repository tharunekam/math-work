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

def take106_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10)))
  | _ => 0

def take106_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 8 + w 11))

def take106_2 (w : W) : W := fun i => match i.val with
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

def take106_3 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))

def take106_4 (w : W) : W := fun i => match i.val with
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

def take106_5 (w : W) : W := fun i => match i.val with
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

def take106_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12)))
  | _ => w 12

def take106_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take106_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell106 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ cut108 w)
    (h42 : 0 ≤ cut109 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (cut109 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ ((f7 w + (f10 w + f14 w)) + ((f19 w + (-(cut45 w))) + (cut109 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap0 : ∀ i, 0 ≤ take106_0 w i ∧ take106_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take106_0 w) = mass w / 2 := by
    norm_num [mass, take106_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + w 11)) := by
    calc
      0 ≤ (f7 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + w 11))) := by
    calc
      0 ≤ cut109 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap1 : ∀ i, 0 ≤ take106_1 w i ∧ take106_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take106_1 w) = mass w / 2 := by
    norm_num [mass, take106_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f6 w + (2 * (f7 w) + f19 w)) + (cut108 w + (cut109 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (cut109 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap2 : ∀ i, 0 ≤ take106_2 w i ∧ take106_2 w i ≤ w i := by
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
  have mass2 : mass (take106_2 w) = mass w / 2 := by
    norm_num [mass, take106_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f6 w + 2 * (f7 w)) + (f19 w + (cut108 w + cut109 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + (f7 w + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (f20 w)) + ((3 / 2 : ℝ) * (cut109 w) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap3 : ∀ i, 0 ≤ take106_3 w i ∧ take106_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take106_3 w) = mass w / 2 := by
    norm_num [mass, take106_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi4 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap4 : ∀ i, 0 ≤ take106_4 w i ∧ take106_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take106_4 w) = mass w / 2 := by
    norm_num [mass, take106_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((((1 / 7 : ℝ) * (f5 w) + ((6 / 7 : ℝ) * (f6 w) + (11 / 7 : ℝ) * (f7 w))) + ((2 / 7 : ℝ) * (f12 w) + ((2 / 7 : ℝ) * (f13 w) + (1 / 7 : ℝ) * (f16 w)))) + (((1 / 7 : ℝ) * (f18 w) + ((2 / 7 : ℝ) * (f19 w) + (5 / 7 : ℝ) * (f20 w))) + ((2 / 7 : ℝ) * ((-(cut88 w))) + ((10 / 7 : ℝ) * (cut109 w) + (1 / 28 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi5 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap5 : ∀ i, 0 ≤ take106_5 w i ∧ take106_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take106_5 w) = mass w / 2 := by
    norm_num [mass, take106_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12))) := by
    calc
      0 ≤ (((f6 w + 3 * (f7 w)) + (f11 w + f14 w)) + ((2 * (f19 w) + (-(cut45 w))) + (2 * (cut108 w) + 2 * (cut109 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut109 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap6 : ∀ i, 0 ≤ take106_6 w i ∧ take106_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take106_6 w) = mass w / 2 := by
    norm_num [mass, take106_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ cut108 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f6 w) + 2 * (f7 w)) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f16 w))) + ((f19 w + (1 / 2 : ℝ) * (f20 w)) + ((1 / 2 : ℝ) * (cut108 w) + ((3 / 2 : ℝ) * (cut109 w) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap7 : ∀ i, 0 ≤ take106_7 w i ∧ take106_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take106_7 w) = mass w / 2 := by
    norm_num [mass, take106_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f6 w + (f7 w + f16 w)) + (f19 w + (cut108 w + cut109 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f7 w) + f11 w) + (f19 w + (cut108 w + cut109 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109] ; ring
  have cap8 : ∀ i, 0 ≤ take106_8 w i ∧ take106_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take106_8 w) = mass w / 2 := by
    norm_num [mass, take106_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((11 / 1000 : ℝ) * (energy (take106_0 w)) + (187 / 1000 : ℝ) * (energy (take106_1 w))) + ((13 / 100 : ℝ) * (energy (take106_2 w)) + (22 / 125 : ℝ) * (energy (take106_3 w)))) + (((11 / 50 : ℝ) * (energy (take106_4 w)) + (6 / 125 : ℝ) * (energy (take106_5 w))) + ((23 / 500 : ℝ) * (energy (take106_6 w)) + ((8 / 125 : ℝ) * (energy (take106_7 w)) + (59 / 500 : ℝ) * (energy (take106_8 w)))))) := by
    calc
      0 ≤ ((((((((669 / 1000 : ℝ) * ((w 0) * (f7 w)) + (413 / 1000 : ℝ) * ((w 0) * (f9 w))) + ((23 / 1000 : ℝ) * ((w 0) * (f10 w)) + (7 / 200 : ℝ) * ((w 0) * (f20 w)))) + (((33 / 125 : ℝ) * ((w 0) * ((-(cut45 w)))) + (17 / 1000 : ℝ) * ((w 0) * (cut84 w))) + ((129 / 1000 : ℝ) * ((w 0) * ((-(cut88 w)))) + ((21 / 250 : ℝ) * ((w 0) * (cut108 w)) + (233 / 1000 : ℝ) * ((w 0) * (cut109 w)))))) + ((((101 / 500 : ℝ) * ((w 5) * (f12 w)) + (53 / 1000 : ℝ) * ((w 5) * (f19 w))) + ((17 / 1000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((19 / 200 : ℝ) * ((w 5) * ((-(cut85 w)))) + (211 / 1000 : ℝ) * ((w 6) * (cut109 w))))) + (((347 / 1000 : ℝ) * ((f1 w) * (f20 w)) + (63 / 1000 : ℝ) * ((f1 w) * (cut107 w))) + ((121 / 500 : ℝ) * ((f1 w) * (cut109 w)) + ((41 / 500 : ℝ) * ((f2 w) * (f6 w)) + (333 / 1000 : ℝ) * ((f2 w) * (f7 w))))))) + (((((19 / 125 : ℝ) * ((f2 w) * (f13 w)) + (19 / 125 : ℝ) * ((f2 w) * (f18 w))) + ((4 / 25 : ℝ) * ((f2 w) * (f19 w)) + ((209 / 1000 : ℝ) * ((f2 w) * (f20 w)) + (39 / 100 : ℝ) * ((f2 w) * (cut108 w))))) + (((13 / 25 : ℝ) * ((f2 w) * (cut109 w)) + (407 / 1000 : ℝ) * ((f5 w) * (f20 w))) + ((9 / 100 : ℝ) * ((f5 w) * ((-(cut45 w)))) + ((83 / 500 : ℝ) * ((f5 w) * (cut108 w)) + (333 / 1000 : ℝ) * ((f5 w) * (cut109 w)))))) + ((((219 / 1000 : ℝ) * ((f6 w) * (f6 w)) + (81 / 1000 : ℝ) * ((f6 w) * (f9 w))) + ((47 / 250 : ℝ) * ((f6 w) * (f16 w)) + ((29 / 250 : ℝ) * ((f6 w) * (f19 w)) + (9 / 100 : ℝ) * ((f6 w) * (f20 w))))) + (((3 / 100 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (117 / 1000 : ℝ) * ((f6 w) * (cut108 w))) + ((1 / 10 : ℝ) * ((f7 w) * (f7 w)) + ((193 / 500 : ℝ) * ((f7 w) * (f13 w)) + (607 / 1000 : ℝ) * ((f7 w) * (f14 w)))))))) + ((((((29 / 1000 : ℝ) * ((f7 w) * ((-(cut45 w)))) + (17 / 1000 : ℝ) * ((f8 w) * (f8 w))) + ((99 / 1000 : ℝ) * ((f9 w) * (cut108 w)) + ((3 / 100 : ℝ) * ((f10 w) * ((-(cut45 w)))) + (1 / 250 : ℝ) * ((f10 w) * (cut109 w))))) + (((379 / 1000 : ℝ) * ((f13 w) * (f14 w)) + (133 / 1000 : ℝ) * ((f13 w) * (f20 w))) + ((219 / 1000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + ((6 / 125 : ℝ) * ((f13 w) * (cut107 w)) + (183 / 1000 : ℝ) * ((f13 w) * (cut108 w)))))) + ((((87 / 250 : ℝ) * ((f13 w) * (cut109 w)) + (17 / 1000 : ℝ) * ((f14 w) * (f16 w))) + ((1 / 4 : ℝ) * ((f14 w) * (f18 w)) + ((381 / 1000 : ℝ) * ((f14 w) * (f20 w)) + (303 / 1000 : ℝ) * ((f14 w) * ((-(cut45 w))))))) + (((66 / 125 : ℝ) * ((f14 w) * (cut108 w)) + (1119 / 1000 : ℝ) * ((f14 w) * (cut109 w))) + ((1 / 125 : ℝ) * ((f15 w) * (f20 w)) + ((309 / 1000 : ℝ) * ((f16 w) * (cut109 w)) + (157 / 500 : ℝ) * ((f19 w) * (f19 w))))))) + (((((63 / 1000 : ℝ) * ((f19 w) * (f20 w)) + (157 / 1000 : ℝ) * ((f19 w) * ((-(cut45 w))))) + ((23 / 1000 : ℝ) * ((f19 w) * (cut107 w)) + ((117 / 250 : ℝ) * ((f19 w) * (cut108 w)) + (11 / 200 : ℝ) * ((f20 w) * ((-(cut76 w))))))) + (((1 / 100 : ℝ) * (((-(cut0 w))) * (cut108 w)) + (17 / 200 : ℝ) * (((-(cut45 w))) * (cut108 w))) + ((23 / 250 : ℝ) * ((cut108 w) * (cut108 w)) + ((161 / 500 : ℝ) * ((cut109 w) * (cut109 w)) + (159 / 64000 : ℝ) * (w 0 * w 0))))) + ((((27 / 6400 : ℝ) * (w 0 * w 1) + (223 / 32000 : ℝ) * (w 0 * w 2)) + ((51 / 6400 : ℝ) * (w 0 * w 3) + ((283 / 32000 : ℝ) * (w 0 * w 4) + (11 / 1280 : ℝ) * (w 0 * w 5)))) + (((263 / 32000 : ℝ) * (w 0 * w 6) + (51 / 6400 : ℝ) * (w 0 * w 7)) + ((211 / 32000 : ℝ) * (w 0 * w 8) + ((199 / 32000 : ℝ) * (w 0 * w 9) + (11 / 1280 : ℝ) * (w 0 * w 10)))))))) + (((((((187 / 32000 : ℝ) * (w 0 * w 11) + (39 / 6400 : ℝ) * (w 0 * w 12)) + ((7 / 2560 : ℝ) * (w 1 * w 1) + ((231 / 32000 : ℝ) * (w 1 * w 2) + (231 / 32000 : ℝ) * (w 1 * w 3)))) + (((259 / 32000 : ℝ) * (w 1 * w 4) + (219 / 32000 : ℝ) * (w 1 * w 5)) + ((207 / 32000 : ℝ) * (w 1 * w 6) + ((231 / 32000 : ℝ) * (w 1 * w 7) + (187 / 32000 : ℝ) * (w 1 * w 8))))) + ((((239 / 32000 : ℝ) * (w 1 * w 9) + (251 / 32000 : ℝ) * (w 1 * w 10)) + ((39 / 6400 : ℝ) * (w 1 * w 11) + ((203 / 32000 : ℝ) * (w 1 * w 12) + (223 / 64000 : ℝ) * (w 2 * w 2)))) + (((223 / 32000 : ℝ) * (w 2 * w 3) + (219 / 32000 : ℝ) * (w 2 * w 4)) + ((179 / 32000 : ℝ) * (w 2 * w 5) + ((167 / 32000 : ℝ) * (w 2 * w 6) + (223 / 32000 : ℝ) * (w 2 * w 7)))))) + (((((179 / 32000 : ℝ) * (w 2 * w 8) + (231 / 32000 : ℝ) * (w 2 * w 9)) + ((179 / 32000 : ℝ) * (w 2 * w 10) + ((219 / 32000 : ℝ) * (w 2 * w 11) + (39 / 6400 : ℝ) * (w 2 * w 12)))) + (((223 / 64000 : ℝ) * (w 3 * w 3) + (219 / 32000 : ℝ) * (w 3 * w 4)) + ((1267 / 32000 : ℝ) * (w 3 * w 5) + ((167 / 32000 : ℝ) * (w 3 * w 6) + (223 / 32000 : ℝ) * (w 3 * w 7))))) + ((((179 / 32000 : ℝ) * (w 3 * w 8) + (231 / 32000 : ℝ) * (w 3 * w 9)) + ((179 / 32000 : ℝ) * (w 3 * w 10) + ((219 / 32000 : ℝ) * (w 3 * w 11) + (39 / 6400 : ℝ) * (w 3 * w 12)))) + (((43 / 12800 : ℝ) * (w 4 * w 4) + (207 / 32000 : ℝ) * (w 4 * w 5)) + ((39 / 6400 : ℝ) * (w 4 * w 6) + ((219 / 32000 : ℝ) * (w 4 * w 7) + (207 / 32000 : ℝ) * (w 4 * w 8))))))) + ((((((39 / 6400 : ℝ) * (w 4 * w 9) + (7 / 1280 : ℝ) * (w 4 * w 10)) + ((43 / 6400 : ℝ) * (w 4 * w 11) + ((191 / 32000 : ℝ) * (w 4 * w 12) + (199 / 64000 : ℝ) * (w 5 * w 5)))) + (((187 / 32000 : ℝ) * (w 5 * w 6) + (211 / 32000 : ℝ) * (w 5 * w 7)) + ((231 / 32000 : ℝ) * (w 5 * w 8) + ((219 / 32000 : ℝ) * (w 5 * w 9) + (199 / 32000 : ℝ) * (w 5 * w 10))))) + ((((239 / 32000 : ℝ) * (w 5 * w 11) + (43 / 6400 : ℝ) * (w 5 * w 12)) + ((7 / 2560 : ℝ) * (w 6 * w 6) + ((199 / 32000 : ℝ) * (w 6 * w 7) + (251 / 32000 : ℝ) * (w 6 * w 8)))) + (((207 / 32000 : ℝ) * (w 6 * w 9) + (219 / 32000 : ℝ) * (w 6 * w 10)) + ((259 / 32000 : ℝ) * (w 6 * w 11) + ((47 / 6400 : ℝ) * (w 6 * w 12) + (223 / 64000 : ℝ) * (w 7 * w 7)))))) + (((((211 / 32000 : ℝ) * (w 7 * w 8) + (199 / 32000 : ℝ) * (w 7 * w 9)) + ((179 / 32000 : ℝ) * (w 7 * w 10) + ((219 / 32000 : ℝ) * (w 7 * w 11) + (39 / 6400 : ℝ) * (w 7 * w 12)))) + (((263 / 64000 : ℝ) * (w 8 * w 8) + (219 / 32000 : ℝ) * (w 8 * w 9)) + ((263 / 32000 : ℝ) * (w 8 * w 10) + ((239 / 32000 : ℝ) * (w 8 * w 11) + (43 / 6400 : ℝ) * (w 8 * w 12))))) + ((((7 / 2560 : ℝ) * (w 9 * w 9) + (187 / 32000 : ℝ) * (w 9 * w 10)) + ((163 / 32000 : ℝ) * (w 9 * w 11) + ((47 / 6400 : ℝ) * (w 9 * w 12) + (199 / 64000 : ℝ) * (w 10 * w 10)))) + (((239 / 32000 : ℝ) * (w 10 * w 11) + (43 / 6400 : ℝ) * (w 10 * w 12)) + ((43 / 12800 : ℝ) * (w 11 * w 11) + ((191 / 32000 : ℝ) * (w 11 * w 12) + (231 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h0 h33)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h35)) (mul_nonneg (by norm_num) (mul_nonneg h0 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h41)) (mul_nonneg (by norm_num) (mul_nonneg h0 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h18 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h42)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h41)) (mul_nonneg (by norm_num) (mul_nonneg h27 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h41)) (mul_nonneg (by norm_num) (mul_nonneg h35 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut109, take106_0, take106_1, take106_2, take106_3, take106_4, take106_5, take106_6, take106_7, take106_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take106_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take106_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take106_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take106_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take106_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take106_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take106_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take106_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take106_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell106
end E128Session82f0.QFull
