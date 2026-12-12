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

def take047_0 (w : W) : W := fun i => match i.val with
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

def take047_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take047_2 (w : W) : W := fun i => match i.val with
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

def take047_3 (w : W) : W := fun i => match i.val with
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

def take047_4 (w : W) : W := fun i => match i.val with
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

def take047_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell047 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (_h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ cut51 w)
    (h42 : 0 ≤ cut52 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f12 w)) + (cut50 w + (cut52 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f9 w + (f10 w + f12 w)) + ((f16 w + (-(cut0 w))) + (cut45 w + 2 * (cut52 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap0 : ∀ i, 0 ≤ take047_0 w i ∧ take047_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take047_0 w) = mass w / 2 := by
    norm_num [mass, take047_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((((2 / 7 : ℝ) * (f2 w) + (3 / 7 : ℝ) * (f3 w)) + ((1 / 7 : ℝ) * (f6 w) + (1 / 7 : ℝ) * (f7 w))) + (((3 / 7 : ℝ) * (f12 w) + (3 / 7 : ℝ) * (f16 w)) + ((2 / 7 : ℝ) * (f20 w) + ((3 / 7 : ℝ) * (cut52 w) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap1 : ∀ i, 0 ≤ take047_1 w i ∧ take047_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take047_1 w) = mass w / 2 := by
    norm_num [mass, take047_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f10 w + f12 w)) + (f13 w + ((-(cut0 w)) + cut52 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap2 : ∀ i, 0 ≤ take047_2 w i ∧ take047_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take047_2 w) = mass w / 2 := by
    norm_num [mass, take047_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap3 : ∀ i, 0 ≤ take047_3 w i ∧ take047_3 w i ≤ w i := by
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
  have mass3 : mass (take047_3 w) = mass w / 2 := by
    norm_num [mass, take047_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap4 : ∀ i, 0 ≤ take047_4 w i ∧ take047_4 w i ≤ w i := by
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
  have mass4 : mass (take047_4 w) = mass w / 2 := by
    norm_num [mass, take047_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((2 / 7 : ℝ) * (f2 w) + (3 / 7 : ℝ) * (f3 w)) + ((1 / 7 : ℝ) * (f6 w) + (1 / 7 : ℝ) * (f7 w))) + (((3 / 7 : ℝ) * (f12 w) + (3 / 7 : ℝ) * (f16 w)) + ((2 / 7 : ℝ) * (f20 w) + ((3 / 7 : ℝ) * (cut52 w) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have hi5 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52] ; ring
  have cap5 : ∀ i, 0 ≤ take047_5 w i ∧ take047_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take047_5 w) = mass w / 2 := by
    norm_num [mass, take047_5] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((37 / 125 : ℝ) * (energy (take047_0 w)) + ((63 / 500 : ℝ) * (energy (take047_1 w)) + (39 / 1000 : ℝ) * (energy (take047_2 w)))) + ((71 / 250 : ℝ) * (energy (take047_3 w)) + ((83 / 500 : ℝ) * (energy (take047_4 w)) + (89 / 1000 : ℝ) * (energy (take047_5 w))))) := by
    calc
      0 ≤ ((((((((91 / 1000 : ℝ) * ((w 0) * ((-(cut0 w)))) + (9 / 25 : ℝ) * ((w 0) * (cut52 w))) + ((417 / 1000 : ℝ) * ((w 1) * (f10 w)) + ((141 / 200 : ℝ) * ((w 1) * (f12 w)) + (41 / 200 : ℝ) * ((w 1) * (cut52 w))))) + (((39 / 1000 : ℝ) * ((w 3) * (f8 w)) + (31 / 500 : ℝ) * ((w 4) * (f6 w))) + ((1 / 50 : ℝ) * ((w 4) * (f13 w)) + ((131 / 1000 : ℝ) * ((w 4) * (cut45 w)) + (1 / 50 : ℝ) * ((w 4) * (cut50 w)))))) + ((((9 / 100 : ℝ) * ((w 6) * (cut50 w)) + (49 / 125 : ℝ) * ((w 7) * (cut52 w))) + ((81 / 500 : ℝ) * ((f0 w) * (f9 w)) + ((17 / 500 : ℝ) * ((f0 w) * (f19 w)) + (161 / 1000 : ℝ) * ((f2 w) * (f6 w))))) + (((9 / 250 : ℝ) * ((f2 w) * (f7 w)) + ((383 / 500 : ℝ) * ((f2 w) * (f8 w)) + (14 / 125 : ℝ) * ((f2 w) * (f9 w)))) + ((253 / 1000 : ℝ) * ((f2 w) * (f16 w)) + ((107 / 200 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (423 / 1000 : ℝ) * ((f2 w) * ((-(cut48 w))))))))) + (((((151 / 1000 : ℝ) * ((f2 w) * (cut50 w)) + (57 / 200 : ℝ) * ((f2 w) * (cut51 w))) + ((42 / 125 : ℝ) * ((f2 w) * (cut52 w)) + ((14 / 125 : ℝ) * ((f3 w) * (f20 w)) + (17 / 1000 : ℝ) * ((f3 w) * (cut51 w))))) + (((1 / 50 : ℝ) * ((f6 w) * (f8 w)) + ((47 / 250 : ℝ) * ((f6 w) * (f9 w)) + (1 / 8 : ℝ) * ((f6 w) * (f16 w)))) + ((91 / 1000 : ℝ) * ((f6 w) * (f20 w)) + ((127 / 1000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (13 / 500 : ℝ) * ((f6 w) * (cut50 w)))))) + ((((139 / 1000 : ℝ) * ((f6 w) * (cut52 w)) + (1 / 8 : ℝ) * ((f7 w) * (f13 w))) + ((7 / 250 : ℝ) * ((f7 w) * (f20 w)) + ((39 / 200 : ℝ) * ((f8 w) * (f10 w)) + (107 / 1000 : ℝ) * ((f8 w) * (f18 w))))) + (((707 / 1000 : ℝ) * ((f8 w) * (f19 w)) + ((33 / 500 : ℝ) * ((f8 w) * (cut45 w)) + (12 / 25 : ℝ) * ((f8 w) * (cut50 w)))) + ((581 / 1000 : ℝ) * ((f9 w) * (f10 w)) + ((9 / 50 : ℝ) * ((f9 w) * (f12 w)) + (6 / 125 : ℝ) * ((f9 w) * (f13 w)))))))) + ((((((51 / 1000 : ℝ) * ((f9 w) * ((-(cut0 w)))) + (6 / 25 : ℝ) * ((f9 w) * (cut49 w))) + ((19 / 1000 : ℝ) * ((f9 w) * (cut50 w)) + ((129 / 200 : ℝ) * ((f9 w) * (cut52 w)) + (37 / 125 : ℝ) * ((f10 w) * (f10 w))))) + (((17 / 125 : ℝ) * ((f10 w) * (f16 w)) + (1 / 8 : ℝ) * ((f10 w) * (f18 w))) + ((28 / 125 : ℝ) * ((f10 w) * (f19 w)) + ((267 / 1000 : ℝ) * ((f10 w) * (cut51 w)) + (43 / 1000 : ℝ) * ((f12 w) * (f12 w)))))) + ((((29 / 250 : ℝ) * ((f12 w) * (f16 w)) + (47 / 250 : ℝ) * ((f12 w) * (f18 w))) + ((91 / 1000 : ℝ) * ((f12 w) * (cut51 w)) + ((31 / 500 : ℝ) * ((f12 w) * (cut52 w)) + (107 / 1000 : ℝ) * ((f13 w) * (f16 w))))) + (((3 / 200 : ℝ) * ((f13 w) * ((-(cut0 w)))) + ((79 / 1000 : ℝ) * ((f13 w) * (cut51 w)) + (127 / 1000 : ℝ) * ((f16 w) * (cut50 w)))) + ((67 / 1000 : ℝ) * ((f16 w) * (cut51 w)) + ((13 / 250 : ℝ) * ((f17 w) * (cut52 w)) + (49 / 1000 : ℝ) * ((f18 w) * (cut52 w))))))) + (((((517 / 500 : ℝ) * ((f19 w) * ((-(cut0 w)))) + (63 / 500 : ℝ) * ((f19 w) * (cut45 w))) + ((96 / 125 : ℝ) * ((f19 w) * ((-(cut48 w)))) + ((47 / 200 : ℝ) * ((f19 w) * (cut50 w)) + (447 / 1000 : ℝ) * ((f19 w) * (cut52 w))))) + (((169 / 1000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((12 / 125 : ℝ) * ((f20 w) * (cut45 w)) + (7 / 250 : ℝ) * ((f20 w) * ((-(cut48 w)))))) + ((11 / 200 : ℝ) * ((f20 w) * (cut50 w)) + ((41 / 200 : ℝ) * ((f20 w) * (cut52 w)) + (337 / 1000 : ℝ) * (((-(cut0 w))) * ((-(cut0 w)))))))) + ((((527 / 1000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (141 / 500 : ℝ) * (((-(cut0 w))) * (cut50 w))) + ((31 / 250 : ℝ) * ((cut45 w) * (cut45 w)) + ((11 / 125 : ℝ) * (((-(cut48 w))) * (cut51 w)) + (109 / 500 : ℝ) * ((cut50 w) * (cut51 w))))) + (((59 / 1000 : ℝ) * ((cut52 w) * (cut52 w)) + ((261 / 64000 : ℝ) * (w 0 * w 0) + (53 / 6400 : ℝ) * (w 0 * w 1))) + ((253 / 32000 : ℝ) * (w 0 * w 2) + ((289 / 32000 : ℝ) * (w 0 * w 3) + (293 / 32000 : ℝ) * (w 0 * w 4)))))))) + (((((((309 / 32000 : ℝ) * (w 0 * w 5) + (297 / 32000 : ℝ) * (w 0 * w 6)) + ((53 / 6400 : ℝ) * (w 0 * w 7) + ((317 / 32000 : ℝ) * (w 0 * w 8) + (269 / 32000 : ℝ) * (w 0 * w 9)))) + (((61 / 6400 : ℝ) * (w 0 * w 10) + (53 / 6400 : ℝ) * (w 0 * w 11)) + ((269 / 32000 : ℝ) * (w 0 * w 12) + ((269 / 64000 : ℝ) * (w 1 * w 1) + (257 / 32000 : ℝ) * (w 1 * w 2))))) + ((((293 / 32000 : ℝ) * (w 1 * w 3) + (297 / 32000 : ℝ) * (w 1 * w 4)) + ((313 / 32000 : ℝ) * (w 1 * w 5) + ((269 / 32000 : ℝ) * (w 1 * w 6) + (269 / 32000 : ℝ) * (w 1 * w 7)))) + (((289 / 32000 : ℝ) * (w 1 * w 8) + ((61 / 6400 : ℝ) * (w 1 * w 9) + (309 / 32000 : ℝ) * (w 1 * w 10))) + ((269 / 32000 : ℝ) * (w 1 * w 11) + ((241 / 32000 : ℝ) * (w 1 * w 12) + (309 / 64000 : ℝ) * (w 2 * w 2)))))) + (((((69 / 6400 : ℝ) * (w 2 * w 3) + (317 / 32000 : ℝ) * (w 2 * w 4)) + ((269 / 32000 : ℝ) * (w 2 * w 5) + ((9 / 1280 : ℝ) * (w 2 * w 6) + (289 / 32000 : ℝ) * (w 2 * w 7)))) + (((49 / 6400 : ℝ) * (w 2 * w 8) + ((13 / 1280 : ℝ) * (w 2 * w 9) + (297 / 32000 : ℝ) * (w 2 * w 10))) + ((9 / 1280 : ℝ) * (w 2 * w 11) + ((261 / 32000 : ℝ) * (w 2 * w 12) + (317 / 64000 : ℝ) * (w 3 * w 3))))) + ((((289 / 32000 : ℝ) * (w 3 * w 4) + (241 / 32000 : ℝ) * (w 3 * w 5)) + ((197 / 32000 : ℝ) * (w 3 * w 6) + ((261 / 32000 : ℝ) * (w 3 * w 7) + (217 / 32000 : ℝ) * (w 3 * w 8)))) + (((329 / 32000 : ℝ) * (w 3 * w 9) + ((269 / 32000 : ℝ) * (w 3 * w 10) + (229 / 32000 : ℝ) * (w 3 * w 11))) + ((53 / 6400 : ℝ) * (w 3 * w 12) + ((261 / 64000 : ℝ) * (w 4 * w 4) + (49 / 6400 : ℝ) * (w 4 * w 5))))))) + ((((((233 / 32000 : ℝ) * (w 4 * w 6) + (53 / 6400 : ℝ) * (w 4 * w 7)) + ((221 / 32000 : ℝ) * (w 4 * w 8) + ((301 / 32000 : ℝ) * (w 4 * w 9) + (241 / 32000 : ℝ) * (w 4 * w 10)))) + (((53 / 6400 : ℝ) * (w 4 * w 11) + (269 / 32000 : ℝ) * (w 4 * w 12)) + ((229 / 64000 : ℝ) * (w 5 * w 5) + ((281 / 32000 : ℝ) * (w 5 * w 6) + (249 / 32000 : ℝ) * (w 5 * w 7))))) + ((((269 / 32000 : ℝ) * (w 5 * w 8) + (253 / 32000 : ℝ) * (w 5 * w 9)) + ((9 / 1280 : ℝ) * (w 5 * w 10) + ((313 / 32000 : ℝ) * (w 5 * w 11) + (57 / 6400 : ℝ) * (w 5 * w 12)))) + (((333 / 64000 : ℝ) * (w 6 * w 6) + ((269 / 32000 : ℝ) * (w 6 * w 7) + (321 / 32000 : ℝ) * (w 6 * w 8))) + ((241 / 32000 : ℝ) * (w 6 * w 9) + ((49 / 6400 : ℝ) * (w 6 * w 10) + (333 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((273 / 32000 : ℝ) * (w 6 * w 12) + (269 / 64000 : ℝ) * (w 7 * w 7)) + ((257 / 32000 : ℝ) * (w 7 * w 8) + ((273 / 32000 : ℝ) * (w 7 * w 9) + (277 / 32000 : ℝ) * (w 7 * w 10)))) + (((301 / 32000 : ℝ) * (w 7 * w 11) + ((273 / 32000 : ℝ) * (w 7 * w 12) + (309 / 64000 : ℝ) * (w 8 * w 8))) + ((261 / 32000 : ℝ) * (w 8 * w 9) + ((233 / 32000 : ℝ) * (w 8 * w 10) + (321 / 32000 : ℝ) * (w 8 * w 11))))) + ((((261 / 32000 : ℝ) * (w 8 * w 12) + (277 / 64000 : ℝ) * (w 9 * w 9)) + ((313 / 32000 : ℝ) * (w 9 * w 10) + ((209 / 32000 : ℝ) * (w 9 * w 11) + (309 / 32000 : ℝ) * (w 9 * w 12)))) + (((221 / 64000 : ℝ) * (w 10 * w 10) + ((277 / 32000 : ℝ) * (w 10 * w 11) + (281 / 32000 : ℝ) * (w 10 * w 12))) + ((333 / 64000 : ℝ) * (w 11 * w 11) + ((273 / 32000 : ℝ) * (w 11 * w 12) + (277 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (mul_nonneg (by norm_num) (mul_nonneg h0 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h25)) (mul_nonneg (by norm_num) (mul_nonneg h1 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h4 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h40)) (mul_nonneg (by norm_num) (mul_nonneg h7 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (mul_nonneg (by norm_num) (mul_nonneg h16 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h25)) (mul_nonneg (by norm_num) (mul_nonneg h22 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h29)) (mul_nonneg (by norm_num) (mul_nonneg h23 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (mul_nonneg (by norm_num) (mul_nonneg h25 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h29)) (mul_nonneg (by norm_num) (mul_nonneg h25 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h42)) (mul_nonneg (by norm_num) (mul_nonneg h26 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h42)) (mul_nonneg (by norm_num) (mul_nonneg h31 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h42)) (mul_nonneg (by norm_num) (mul_nonneg h34 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, take047_0, take047_1, take047_2, take047_3, take047_4, take047_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take047_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take047_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take047_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take047_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take047_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take047_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell047
end E128Session82f0.QFull
