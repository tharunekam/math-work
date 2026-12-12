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

def take041_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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

def take041_1 (w : W) : W := fun i => match i.val with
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

def take041_2 (w : W) : W := fun i => match i.val with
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

def take041_3 (w : W) : W := fun i => match i.val with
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

def take041_4 (w : W) : W := fun i => match i.val with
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

def take041_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell041 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (_h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ (-(cut34 w)))
    (h41 : 0 ≤ cut42 w)
    (h42 : 0 ≤ cut43 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi0 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f19 w + ((-(cut1 w)) + (-(cut34 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap0 : ∀ i, 0 ≤ take041_0 w i ∧ take041_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take041_0 w) = mass w / 2 := by
    norm_num [mass, take041_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap1 : ∀ i, 0 ≤ take041_1 w i ∧ take041_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take041_1 w) = mass w / 2 := by
    norm_num [mass, take041_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap2 : ∀ i, 0 ≤ take041_2 w i ∧ take041_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take041_2 w) = mass w / 2 := by
    norm_num [mass, take041_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap3 : ∀ i, 0 ≤ take041_3 w i ∧ take041_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take041_3 w) = mass w / 2 := by
    norm_num [mass, take041_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi4 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap4 : ∀ i, 0 ≤ take041_4 w i ∧ take041_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
  have mass4 : mass (take041_4 w) = mass w / 2 := by
    norm_num [mass, take041_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have hi5 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f19 w + ((-(cut1 w)) + cut42 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43] ; ring
  have cap5 : ∀ i, 0 ≤ take041_5 w i ∧ take041_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take041_5 w) = mass w / 2 := by
    norm_num [mass, take041_5] ; ring
  have square0 : 0 ≤ (21 / 100000 : ℝ) * (((((5 * (w 0) + ((-8) * (w 1) + 7 * (w 2))) + ((-6) * (w 3) + (w 4 + (-6) * (w 5)))) + ((2 * (w 6) + ((-2) * (w 7) + w 9)) + (8 * (w 10) + (4 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (419 / 100000 : ℝ) * ((((w 0 + ((-(w 1)) + w 2)) + ((-(w 3)) + ((-(w 5)) + w 10)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (3719 / 500000 : ℝ) * (((((2 * (w 0) + (w 1 + w 2)) + ((-(w 3)) + ((-(w 4)) + w 5))) + ((3 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + ((-(w 10)) + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((1819 / 1000000 : ℝ) * (energy (take041_0 w)) + ((7017 / 100000 : ℝ) * (energy (take041_1 w)) + (67873 / 1000000 : ℝ) * (energy (take041_2 w)))) + ((2476 / 15625 : ℝ) * (energy (take041_3 w)) + ((7567 / 20000 : ℝ) * (energy (take041_4 w)) + (80831 / 250000 : ℝ) * (energy (take041_5 w))))) := by
    calc
      0 ≤ ((((((((21229 / 1000000 : ℝ) * ((w 1) * (f19 w)) + (70841 / 1000000 : ℝ) * ((w 3) * (f2 w))) + ((103803 / 500000 : ℝ) * ((w 3) * (f8 w)) + ((23957 / 1000000 : ℝ) * ((w 3) * (f16 w)) + (8289 / 500000 : ℝ) * ((w 3) * (cut0 w))))) + (((61767 / 1000000 : ℝ) * ((w 3) * ((-(cut1 w)))) + ((374223 / 1000000 : ℝ) * ((w 6) * (f1 w)) + (4969 / 1000000 : ℝ) * ((w 6) * (f7 w)))) + ((2201 / 25000 : ℝ) * ((w 6) * (f19 w)) + ((99997 / 1000000 : ℝ) * ((w 6) * (cut0 w)) + (5138 / 15625 : ℝ) * ((w 12) * (f2 w)))))) + ((((191039 / 1000000 : ℝ) * ((w 12) * (f20 w)) + (28919 / 200000 : ℝ) * ((w 12) * (cut43 w))) + ((368439 / 1000000 : ℝ) * ((f0 w) * (f2 w)) + ((13921 / 250000 : ℝ) * ((f0 w) * (f10 w)) + (1883 / 62500 : ℝ) * ((f0 w) * (f18 w))))) + (((62857 / 500000 : ℝ) * ((f0 w) * (f19 w)) + ((37317 / 200000 : ℝ) * ((f0 w) * (f20 w)) + (95989 / 250000 : ℝ) * ((f0 w) * (cut0 w)))) + ((139211 / 1000000 : ℝ) * ((f1 w) * ((-(cut34 w)))) + ((81923 / 1000000 : ℝ) * ((f1 w) * (cut43 w)) + (104499 / 500000 : ℝ) * ((f2 w) * (f2 w))))))) + (((((35483 / 500000 : ℝ) * ((f2 w) * (f4 w)) + (33053 / 100000 : ℝ) * ((f2 w) * (f9 w))) + ((78419 / 500000 : ℝ) * ((f2 w) * (f16 w)) + ((262037 / 1000000 : ℝ) * ((f2 w) * (f18 w)) + (8637 / 125000 : ℝ) * ((f2 w) * (f19 w))))) + (((109967 / 500000 : ℝ) * ((f2 w) * (f20 w)) + ((15613 / 250000 : ℝ) * ((f2 w) * ((-(cut34 w)))) + (126727 / 500000 : ℝ) * ((f2 w) * (cut42 w)))) + ((22749 / 1000000 : ℝ) * ((f3 w) * (f10 w)) + ((2759 / 100000 : ℝ) * ((f3 w) * (cut43 w)) + (26947 / 500000 : ℝ) * ((f4 w) * (f9 w)))))) + ((((263 / 5000 : ℝ) * ((f4 w) * (f17 w)) + (3513 / 500000 : ℝ) * ((f4 w) * (f19 w))) + ((26929 / 200000 : ℝ) * ((f4 w) * (cut43 w)) + ((112511 / 1000000 : ℝ) * ((f5 w) * (f10 w)) + (1337 / 62500 : ℝ) * ((f5 w) * (f16 w))))) + (((38723 / 500000 : ℝ) * ((f5 w) * (f19 w)) + ((20647 / 1000000 : ℝ) * ((f5 w) * (f20 w)) + (24733 / 100000 : ℝ) * ((f5 w) * ((-(cut34 w)))))) + ((332 / 15625 : ℝ) * ((f6 w) * (f6 w)) + ((579 / 62500 : ℝ) * ((f6 w) * (f10 w)) + (9459 / 200000 : ℝ) * ((f6 w) * (f17 w)))))))) + ((((((15523 / 200000 : ℝ) * ((f6 w) * (f18 w)) + (1643 / 50000 : ℝ) * ((f6 w) * ((-(cut30 w))))) + ((32717 / 200000 : ℝ) * ((f7 w) * (f7 w)) + ((96403 / 1000000 : ℝ) * ((f7 w) * (f20 w)) + (42451 / 500000 : ℝ) * ((f7 w) * ((-(cut34 w))))))) + (((9813 / 1000000 : ℝ) * ((f7 w) * (cut43 w)) + ((11113 / 200000 : ℝ) * ((f8 w) * ((-(cut34 w)))) + (58009 / 1000000 : ℝ) * ((f8 w) * (cut43 w)))) + ((138297 / 1000000 : ℝ) * ((f9 w) * (f20 w)) + ((153203 / 1000000 : ℝ) * ((f9 w) * ((-(cut30 w)))) + (31207 / 250000 : ℝ) * ((f9 w) * ((-(cut34 w)))))))) + ((((67327 / 1000000 : ℝ) * ((f9 w) * (cut42 w)) + (36009 / 500000 : ℝ) * ((f10 w) * (f12 w))) + ((5063 / 200000 : ℝ) * ((f10 w) * (f15 w)) + ((9021 / 125000 : ℝ) * ((f10 w) * (f19 w)) + (63607 / 1000000 : ℝ) * ((f10 w) * (f20 w))))) + (((33001 / 1000000 : ℝ) * ((f10 w) * (cut0 w)) + ((1333 / 500000 : ℝ) * ((f10 w) * ((-(cut30 w)))) + (17369 / 200000 : ℝ) * ((f10 w) * (cut42 w)))) + ((11963 / 1000000 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((10727 / 250000 : ℝ) * ((f14 w) * (cut0 w)) + (13401 / 200000 : ℝ) * ((f14 w) * ((-(cut1 w))))))))) + (((((71311 / 500000 : ℝ) * ((f14 w) * ((-(cut13 w)))) + (66741 / 500000 : ℝ) * ((f16 w) * (f19 w))) + ((31591 / 250000 : ℝ) * ((f17 w) * ((-(cut13 w)))) + ((7829 / 1000000 : ℝ) * ((f17 w) * (cut42 w)) + (7279 / 125000 : ℝ) * ((f18 w) * (f18 w))))) + (((1029 / 5000 : ℝ) * ((f18 w) * (f19 w)) + ((89707 / 1000000 : ℝ) * ((f18 w) * ((-(cut13 w)))) + (129597 / 1000000 : ℝ) * ((f18 w) * ((-(cut30 w)))))) + ((2039 / 1000000 : ℝ) * ((f19 w) * ((-(cut34 w)))) + ((243377 / 1000000 : ℝ) * ((f19 w) * (cut42 w)) + (2499 / 50000 : ℝ) * ((cut0 w) * ((-(cut34 w)))))))) + ((((95501 / 1000000 : ℝ) * (((-(cut1 w))) * ((-(cut34 w)))) + (107033 / 1000000 : ℝ) * (((-(cut1 w))) * (cut43 w))) + ((16983 / 1000000 : ℝ) * (((-(cut13 w))) * ((-(cut13 w)))) + ((15851 / 200000 : ℝ) * ((cut42 w) * (cut42 w)) + (15843 / 1000000 : ℝ) * ((cut42 w) * (cut43 w))))) + (((21 / 100000 : ℝ) * (((((5 * (w 0) + ((-8) * (w 1) + 7 * (w 2))) + ((-6) * (w 3) + (w 4 + (-6) * (w 5)))) + ((2 * (w 6) + ((-2) * (w 7) + w 9)) + (8 * (w 10) + (4 * (w 11) + (-2) * (w 12)))))) ^ 2) + ((419 / 100000 : ℝ) * ((((w 0 + ((-(w 1)) + w 2)) + ((-(w 3)) + ((-(w 5)) + w 10)))) ^ 2) + (3719 / 500000 : ℝ) * (((((2 * (w 0) + (w 1 + w 2)) + ((-(w 3)) + ((-(w 4)) + w 5))) + ((3 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + ((-(w 10)) + ((-3) * (w 11) + w 12))))) ^ 2))) + ((933 / 32000000 : ℝ) * (w 0 * w 0) + ((411 / 16000000 : ℝ) * (w 0 * w 1) + (1067 / 16000000 : ℝ) * (w 0 * w 2)))))))) + (((((((603 / 16000000 : ℝ) * (w 0 * w 3) + (907 / 16000000 : ℝ) * (w 0 * w 4)) + ((107 / 3200000 : ℝ) * (w 0 * w 5) + ((793 / 16000000 : ℝ) * (w 0 * w 6) + (667 / 16000000 : ℝ) * (w 0 * w 7)))) + (((847 / 16000000 : ℝ) * (w 0 * w 8) + ((821 / 16000000 : ℝ) * (w 0 * w 9) + (1181 / 16000000 : ℝ) * (w 0 * w 10))) + ((1013 / 16000000 : ℝ) * (w 0 * w 11) + ((681 / 16000000 : ℝ) * (w 0 * w 12) + (1297 / 32000000 : ℝ) * (w 1 * w 1))))) + ((((321 / 16000000 : ℝ) * (w 1 * w 2) + (1217 / 16000000 : ℝ) * (w 1 * w 3)) + ((157 / 3200000 : ℝ) * (w 1 * w 4) + ((1197 / 16000000 : ℝ) * (w 1 * w 5) + (623 / 16000000 : ℝ) * (w 1 * w 6)))) + (((913 / 16000000 : ℝ) * (w 1 * w 7) + ((161 / 3200000 : ℝ) * (w 1 * w 8) + (731 / 16000000 : ℝ) * (w 1 * w 9))) + ((307 / 16000000 : ℝ) * (w 1 * w 10) + ((539 / 16000000 : ℝ) * (w 1 * w 11) + (911 / 16000000 : ℝ) * (w 1 * w 12)))))) + (((((1169 / 32000000 : ℝ) * (w 2 * w 2) + (433 / 16000000 : ℝ) * (w 2 * w 3)) + ((173 / 3200000 : ℝ) * (w 2 * w 4) + ((89 / 3200000 : ℝ) * (w 2 * w 5) + (179 / 3200000 : ℝ) * (w 2 * w 6)))) + (((641 / 16000000 : ℝ) * (w 2 * w 7) + ((821 / 16000000 : ℝ) * (w 2 * w 8) + (843 / 16000000 : ℝ) * (w 2 * w 9))) + ((1283 / 16000000 : ℝ) * (w 2 * w 10) + ((1051 / 16000000 : ℝ) * (w 2 * w 11) + (687 / 16000000 : ℝ) * (w 2 * w 12))))) + ((((1073 / 32000000 : ℝ) * (w 3 * w 3) + (737 / 16000000 : ℝ) * (w 3 * w 4)) + ((1117 / 16000000 : ℝ) * (w 3 * w 5) + ((147 / 3200000 : ℝ) * (w 3 * w 6) + (897 / 16000000 : ℝ) * (w 3 * w 7)))) + (((741 / 16000000 : ℝ) * (w 3 * w 8) + ((731 / 16000000 : ℝ) * (w 3 * w 9) + (403 / 16000000 : ℝ) * (w 3 * w 10))) + ((539 / 16000000 : ℝ) * (w 3 * w 11) + ((927 / 16000000 : ℝ) * (w 3 * w 12) + (157 / 6400000 : ℝ) * (w 4 * w 4))))))) + ((((((749 / 16000000 : ℝ) * (w 4 * w 5) + (831 / 16000000 : ℝ) * (w 4 * w 6)) + ((157 / 3200000 : ℝ) * (w 4 * w 7) + ((741 / 16000000 : ℝ) * (w 4 * w 8) + (811 / 16000000 : ℝ) * (w 4 * w 9)))) + (((851 / 16000000 : ℝ) * (w 4 * w 10) + ((763 / 16000000 : ℝ) * (w 4 * w 11) + (799 / 16000000 : ℝ) * (w 4 * w 12))) + ((213 / 6400000 : ℝ) * (w 5 * w 5) + ((651 / 16000000 : ℝ) * (w 5 * w 6) + (877 / 16000000 : ℝ) * (w 5 * w 7))))) + ((((849 / 16000000 : ℝ) * (w 5 * w 8) + (759 / 16000000 : ℝ) * (w 5 * w 9)) + ((383 / 16000000 : ℝ) * (w 5 * w 10) + ((647 / 16000000 : ℝ) * (w 5 * w 11) + (7 / 128000 : ℝ) * (w 5 * w 12)))) + (((717 / 32000000 : ℝ) * (w 6 * w 6) + ((703 / 16000000 : ℝ) * (w 6 * w 7) + (931 / 16000000 : ℝ) * (w 6 * w 8))) + ((33 / 640000 : ℝ) * (w 6 * w 9) + ((929 / 16000000 : ℝ) * (w 6 * w 10) + (1001 / 16000000 : ℝ) * (w 6 * w 11)))))) + (((((701 / 16000000 : ℝ) * (w 6 * w 12) + (157 / 6400000 : ℝ) * (w 7 * w 7)) + ((869 / 16000000 : ℝ) * (w 7 * w 8) + ((779 / 16000000 : ℝ) * (w 7 * w 9) + (691 / 16000000 : ℝ) * (w 7 * w 10)))) + (((827 / 16000000 : ℝ) * (w 7 * w 11) + ((799 / 16000000 : ℝ) * (w 7 * w 12) + (697 / 32000000 : ℝ) * (w 8 * w 8))) + ((783 / 16000000 : ℝ) * (w 8 * w 9) + ((759 / 16000000 : ℝ) * (w 8 * w 10) + (719 / 16000000 : ℝ) * (w 8 * w 11))))) + ((((819 / 16000000 : ℝ) * (w 8 * w 12) + (161 / 6400000 : ℝ) * (w 9 * w 9)) + ((877 / 16000000 : ℝ) * (w 9 * w 10) + ((821 / 16000000 : ℝ) * (w 9 * w 11) + (793 / 16000000 : ℝ) * (w 9 * w 12)))) + (((1301 / 32000000 : ℝ) * (w 10 * w 10) + ((201 / 3200000 : ℝ) * (w 10 * w 11) + (673 / 16000000 : ℝ) * (w 10 * w 12))) + ((869 / 32000000 : ℝ) * (w 11 * w 11) + ((149 / 3200000 : ℝ) * (w 11 * w 12) + (813 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h29)) (mul_nonneg (by norm_num) (mul_nonneg h3 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h20)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h12 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h33)) (mul_nonneg (by norm_num) (mul_nonneg h12 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h42)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h42)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (mul_nonneg (by norm_num) (mul_nonneg h21 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h41)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h35 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h42))))) (add_nonneg (add_nonneg square0 (add_nonneg square1 square2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, take041_0, take041_1, take041_2, take041_3, take041_4, take041_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take041_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take041_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take041_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take041_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take041_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take041_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell041
end E128Session82f0.QFull
