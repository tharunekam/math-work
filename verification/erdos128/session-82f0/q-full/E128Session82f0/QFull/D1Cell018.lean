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

def take018_0 (w : W) : W := fun i => match i.val with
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

def take018_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))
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

def take018_2 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))

def take018_3 (w : W) : W := fun i => match i.val with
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

def take018_4 (w : W) : W := fun i => match i.val with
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

def take018_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take018_6 (w : W) : W := fun i => match i.val with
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

def take018_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take018_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell018 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (_h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ cut20 w) : Good w := by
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
      0 ≤ ((f0 w + (f2 w + f9 w)) + (f17 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 9)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap0 : ∀ i, 0 ≤ take018_0 w i ∧ take018_0 w i ≤ w i := by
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
  have mass0 : mass (take018_0 w) = mass w / 2 := by
    norm_num [mass, take018_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((2 / 5 : ℝ) * (f0 w) + (1 / 5 : ℝ) * (f2 w)) + ((3 / 5 : ℝ) * (f6 w) + ((1 / 5 : ℝ) * (f10 w) + (2 / 5 : ℝ) * (f17 w)))) + (((1 / 5 : ℝ) * (f20 w) + (2 / 5 : ℝ) * ((-(cut1 w)))) + (cut20 w + ((3 / 5 : ℝ) * (w 6) + (1 / 40 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f19 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap1 : ∀ i, 0 ≤ take018_1 w i ∧ take018_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
  have mass1 : mass (take018_1 w) = mass w / 2 := by
    norm_num [mass, take018_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f9 w)) + (f17 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap2 : ∀ i, 0 ≤ take018_2 w i ∧ take018_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take018_2 w) = mass w / 2 := by
    norm_num [mass, take018_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f12 w)) + (f17 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap3 : ∀ i, 0 ≤ take018_3 w i ∧ take018_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take018_3 w) = mass w / 2 := by
    norm_num [mass, take018_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap4 : ∀ i, 0 ≤ take018_4 w i ∧ take018_4 w i ≤ w i := by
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
  have mass4 : mass (take018_4 w) = mass w / 2 := by
    norm_num [mass, take018_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f12 w))) + (((3 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * (f19 w)) + (cut20 w + (1 / 2 : ℝ) * (w 6)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi5 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut20 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap5 : ∀ i, 0 ≤ take018_5 w i ∧ take018_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take018_5 w) = mass w / 2 := by
    norm_num [mass, take018_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f17 w)) + (f19 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut20 w + (w 6 + w 7)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap6 : ∀ i, 0 ≤ take018_6 w i ∧ take018_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take018_6 w) = mass w / 2 := by
    norm_num [mass, take018_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((2 / 5 : ℝ) * (f0 w) + (1 / 5 : ℝ) * (f2 w)) + ((3 / 5 : ℝ) * (f6 w) + ((1 / 5 : ℝ) * (f10 w) + (2 / 5 : ℝ) * (f17 w)))) + (((1 / 5 : ℝ) * (f20 w) + (2 / 5 : ℝ) * ((-(cut1 w)))) + (cut20 w + ((3 / 5 : ℝ) * (w 6) + (1 / 40 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap7 : ∀ i, 0 ≤ take018_7 w i ∧ take018_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take018_7 w) = mass w / 2 := by
    norm_num [mass, take018_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f19 w + ((-(cut1 w)) + cut20 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((7 / 9 : ℝ) * (f0 w) + ((5 / 9 : ℝ) * (f2 w) + (4 / 9 : ℝ) * (f4 w))) + ((1 / 9 : ℝ) * (f6 w) + ((2 / 3 : ℝ) * (f12 w) + (2 / 9 : ℝ) * (f19 w)))) + (((1 / 9 : ℝ) * (f20 w) + ((2 / 9 : ℝ) * (cut13 w) + (5 / 9 : ℝ) * (cut20 w))) + ((2 / 9 : ℝ) * (w 4) + ((1 / 9 : ℝ) * (w 6) + (1 / 72 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20] ; ring
  have cap8 : ∀ i, 0 ≤ take018_8 w i ∧ take018_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take018_8 w) = mass w / 2 := by
    norm_num [mass, take018_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((11 / 100 : ℝ) * (energy (take018_0 w)) + (7 / 50 : ℝ) * (energy (take018_1 w))) + ((6 / 125 : ℝ) * (energy (take018_2 w)) + (81 / 1000 : ℝ) * (energy (take018_3 w)))) + (((219 / 1000 : ℝ) * (energy (take018_4 w)) + (309 / 1000 : ℝ) * (energy (take018_5 w))) + ((1 / 125 : ℝ) * (energy (take018_6 w)) + ((1 / 50 : ℝ) * (energy (take018_7 w)) + (13 / 200 : ℝ) * (energy (take018_8 w)))))) := by
    calc
      0 ≤ ((((((((219 / 500 : ℝ) * ((w 1) * (f2 w)) + (219 / 500 : ℝ) * ((w 1) * (f10 w))) + ((1 / 100 : ℝ) * ((w 1) * (f12 w)) + (29 / 200 : ℝ) * ((w 1) * (f19 w)))) + (((37 / 1000 : ℝ) * ((w 2) * (f2 w)) + (4 / 25 : ℝ) * ((w 4) * (f2 w))) + ((73 / 500 : ℝ) * ((w 4) * (f6 w)) + ((34 / 125 : ℝ) * ((w 4) * (cut20 w)) + (7 / 40 : ℝ) * ((w 5) * (f2 w)))))) + ((((7 / 200 : ℝ) * ((w 6) * (f0 w)) + (1 / 25 : ℝ) * ((w 6) * (f2 w))) + ((69 / 1000 : ℝ) * ((w 6) * (f3 w)) + ((7 / 200 : ℝ) * ((w 6) * (f4 w)) + (161 / 500 : ℝ) * ((w 6) * (f6 w))))) + (((21 / 500 : ℝ) * ((w 6) * (cut13 w)) + (1 / 125 : ℝ) * ((w 6) * (cut20 w))) + ((87 / 500 : ℝ) * ((w 7) * (f2 w)) + ((573 / 1000 : ℝ) * ((w 7) * (cut20 w)) + (21 / 250 : ℝ) * ((w 8) * (f2 w))))))) + (((((29 / 500 : ℝ) * ((w 10) * (f2 w)) + (13 / 1000 : ℝ) * ((f0 w) * (f2 w))) + ((73 / 1000 : ℝ) * ((f0 w) * (f10 w)) + (121 / 500 : ℝ) * ((f0 w) * (f12 w)))) + (((27 / 1000 : ℝ) * ((f1 w) * (cut20 w)) + (63 / 250 : ℝ) * ((f2 w) * (f4 w))) + ((27 / 1000 : ℝ) * ((f2 w) * (f19 w)) + ((121 / 500 : ℝ) * ((f2 w) * (cut0 w)) + (4 / 25 : ℝ) * ((f2 w) * (cut13 w)))))) + ((((33 / 500 : ℝ) * ((f3 w) * (cut20 w)) + (59 / 250 : ℝ) * ((f4 w) * (f9 w))) + ((12 / 125 : ℝ) * ((f4 w) * (f10 w)) + ((47 / 125 : ℝ) * ((f4 w) * (f19 w)) + (17 / 1000 : ℝ) * ((f4 w) * (f20 w))))) + (((191 / 1000 : ℝ) * ((f6 w) * (f6 w)) + (73 / 500 : ℝ) * ((f6 w) * (cut13 w))) + ((17 / 1000 : ℝ) * ((f7 w) * (f10 w)) + ((11 / 250 : ℝ) * ((f7 w) * (f20 w)) + (107 / 250 : ℝ) * ((f8 w) * (f12 w)))))))) + ((((((147 / 500 : ℝ) * ((f8 w) * (f19 w)) + (19 / 125 : ℝ) * ((f8 w) * (cut20 w))) + ((113 / 1000 : ℝ) * ((f9 w) * (f10 w)) + (39 / 250 : ℝ) * ((f9 w) * (f14 w)))) + (((309 / 500 : ℝ) * ((f9 w) * (f16 w)) + (9 / 40 : ℝ) * ((f9 w) * (f17 w))) + ((127 / 500 : ℝ) * ((f9 w) * (f20 w)) + ((183 / 500 : ℝ) * ((f9 w) * (cut0 w)) + (219 / 1000 : ℝ) * ((f10 w) * (f17 w)))))) + ((((39 / 100 : ℝ) * ((f10 w) * (cut20 w)) + (163 / 1000 : ℝ) * ((f12 w) * (f12 w))) + ((567 / 1000 : ℝ) * ((f12 w) * (f17 w)) + ((59 / 500 : ℝ) * ((f12 w) * (f19 w)) + (39 / 250 : ℝ) * ((f12 w) * ((-(cut1 w))))))) + (((359 / 1000 : ℝ) * ((f12 w) * (cut20 w)) + (1 / 8 : ℝ) * ((f13 w) * (cut20 w))) + ((17 / 500 : ℝ) * ((f16 w) * (f16 w)) + ((37 / 200 : ℝ) * ((f16 w) * ((-(cut1 w)))) + (97 / 1000 : ℝ) * ((f16 w) * (cut20 w))))))) + (((((73 / 250 : ℝ) * ((f17 w) * (f17 w)) + (7 / 125 : ℝ) * ((f17 w) * ((-(cut1 w))))) + ((129 / 1000 : ℝ) * ((f19 w) * (f19 w)) + ((11 / 200 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (231 / 500 : ℝ) * ((f20 w) * ((-(cut1 w))))))) + (((9 / 50 : ℝ) * ((f20 w) * (cut20 w)) + (53 / 125 : ℝ) * ((cut13 w) * (cut20 w))) + ((221 / 64000 : ℝ) * (w 0 * w 0) + ((209 / 32000 : ℝ) * (w 0 * w 1) + (189 / 32000 : ℝ) * (w 0 * w 2))))) + ((((209 / 32000 : ℝ) * (w 0 * w 3) + (209 / 32000 : ℝ) * (w 0 * w 4)) + ((193 / 32000 : ℝ) * (w 0 * w 5) + ((189 / 32000 : ℝ) * (w 0 * w 6) + (9 / 1280 : ℝ) * (w 0 * w 7)))) + (((189 / 32000 : ℝ) * (w 0 * w 8) + (9 / 1280 : ℝ) * (w 0 * w 9)) + ((193 / 32000 : ℝ) * (w 0 * w 10) + ((213 / 32000 : ℝ) * (w 0 * w 11) + (173 / 32000 : ℝ) * (w 0 * w 12)))))))) + (((((((197 / 64000 : ℝ) * (w 1 * w 1) + (177 / 32000 : ℝ) * (w 1 * w 2)) + ((12421 / 32000 : ℝ) * (w 1 * w 3) + (197 / 32000 : ℝ) * (w 1 * w 4))) + (((213 / 32000 : ℝ) * (w 1 * w 5) + (209 / 32000 : ℝ) * (w 1 * w 6)) + ((213 / 32000 : ℝ) * (w 1 * w 7) + ((209 / 32000 : ℝ) * (w 1 * w 8) + (213 / 32000 : ℝ) * (w 1 * w 9))))) + ((((213 / 32000 : ℝ) * (w 1 * w 10) + (201 / 32000 : ℝ) * (w 1 * w 11)) + ((193 / 32000 : ℝ) * (w 1 * w 12) + ((221 / 64000 : ℝ) * (w 2 * w 2) + (209 / 32000 : ℝ) * (w 2 * w 3)))) + (((209 / 32000 : ℝ) * (w 2 * w 4) + (193 / 32000 : ℝ) * (w 2 * w 5)) + ((189 / 32000 : ℝ) * (w 2 * w 6) + ((193 / 32000 : ℝ) * (w 2 * w 7) + (189 / 32000 : ℝ) * (w 2 * w 8)))))) + (((((9 / 1280 : ℝ) * (w 2 * w 9) + (193 / 32000 : ℝ) * (w 2 * w 10)) + ((213 / 32000 : ℝ) * (w 2 * w 11) + ((173 / 32000 : ℝ) * (w 2 * w 12) + (197 / 64000 : ℝ) * (w 3 * w 3)))) + (((197 / 32000 : ℝ) * (w 3 * w 4) + (213 / 32000 : ℝ) * (w 3 * w 5)) + ((209 / 32000 : ℝ) * (w 3 * w 6) + ((149 / 32000 : ℝ) * (w 3 * w 7) + (209 / 32000 : ℝ) * (w 3 * w 8))))) + ((((181 / 32000 : ℝ) * (w 3 * w 9) + (213 / 32000 : ℝ) * (w 3 * w 10)) + ((201 / 32000 : ℝ) * (w 3 * w 11) + ((9 / 1280 : ℝ) * (w 3 * w 12) + (197 / 64000 : ℝ) * (w 4 * w 4)))) + (((213 / 32000 : ℝ) * (w 4 * w 5) + (1501 / 6400 : ℝ) * (w 4 * w 6)) + ((149 / 32000 : ℝ) * (w 4 * w 7) + ((209 / 32000 : ℝ) * (w 4 * w 8) + (181 / 32000 : ℝ) * (w 4 * w 9))))))) + ((((((213 / 32000 : ℝ) * (w 4 * w 10) + (201 / 32000 : ℝ) * (w 4 * w 11)) + ((9 / 1280 : ℝ) * (w 4 * w 12) + (229 / 64000 : ℝ) * (w 5 * w 5))) + (((9 / 1280 : ℝ) * (w 5 * w 6) + (197 / 32000 : ℝ) * (w 5 * w 7)) + ((257 / 32000 : ℝ) * (w 5 * w 8) + ((33 / 6400 : ℝ) * (w 5 * w 9) + (229 / 32000 : ℝ) * (w 5 * w 10))))) + ((((217 / 32000 : ℝ) * (w 5 * w 11) + (241 / 32000 : ℝ) * (w 5 * w 12)) + ((9629 / 64000 : ℝ) * (w 6 * w 6) + ((9 / 1280 : ℝ) * (w 6 * w 7) + (221 / 32000 : ℝ) * (w 6 * w 8)))) + (((193 / 32000 : ℝ) * (w 6 * w 9) + (9 / 1280 : ℝ) * (w 6 * w 10)) + ((49 / 6400 : ℝ) * (w 6 * w 11) + ((41 / 6400 : ℝ) * (w 6 * w 12) + (229 / 64000 : ℝ) * (w 7 * w 7)))))) + (((((9 / 1280 : ℝ) * (w 7 * w 8) + (197 / 32000 : ℝ) * (w 7 * w 9)) + ((197 / 32000 : ℝ) * (w 7 * w 10) + ((217 / 32000 : ℝ) * (w 7 * w 11) + (209 / 32000 : ℝ) * (w 7 * w 12)))) + (((221 / 64000 : ℝ) * (w 8 * w 8) + (193 / 32000 : ℝ) * (w 8 * w 9)) + ((9 / 1280 : ℝ) * (w 8 * w 10) + ((213 / 32000 : ℝ) * (w 8 * w 11) + (41 / 6400 : ℝ) * (w 8 * w 12))))) + ((((293 / 64000 : ℝ) * (w 9 * w 9) + (33 / 6400 : ℝ) * (w 9 * w 10)) + ((37 / 6400 : ℝ) * (w 9 * w 11) + ((177 / 32000 : ℝ) * (w 9 * w 12) + (229 / 64000 : ℝ) * (w 10 * w 10)))) + (((37 / 6400 : ℝ) * (w 10 * w 11) + (273 / 32000 : ℝ) * (w 10 * w 12)) + ((41 / 12800 : ℝ) * (w 11 * w 11) + ((197 / 32000 : ℝ) * (w 11 * w 12) + (253 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h25)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h39)) (mul_nonneg (by norm_num) (mul_nonneg h5 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h13)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (mul_nonneg (by norm_num) (mul_nonneg h6 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h37)) (mul_nonneg (by norm_num) (mul_nonneg h6 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h39)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h25)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h39)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h29)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h25 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h39)) (mul_nonneg (by norm_num) (mul_nonneg h26 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (mul_nonneg (by norm_num) (mul_nonneg h29 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h37 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, take018_0, take018_1, take018_2, take018_3, take018_4, take018_5, take018_6, take018_7, take018_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take018_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take018_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take018_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take018_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take018_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take018_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take018_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take018_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take018_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell018
end E128Session82f0.QFull
