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

def take108_0 (w : W) : W := fun i => match i.val with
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

def take108_1 (w : W) : W := fun i => match i.val with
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

def take108_2 (w : W) : W := fun i => match i.val with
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

def take108_3 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | _ => w 12

def take108_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))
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
  | _ => w 12

def take108_5 (w : W) : W := fun i => match i.val with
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

def take108_6 (w : W) : W := fun i => match i.val with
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

theorem cell108 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ (-(cut108 w)))
    (_h42 : 0 ≤ cut110 w)
    (h43 : 0 ≤ cut111 w) : Good w := by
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
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi0 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap0 : ∀ i, 0 ≤ take108_0 w i ∧ take108_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take108_0 w) = mass w / 2 := by
    norm_num [mass, take108_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap1 : ∀ i, 0 ≤ take108_1 w i ∧ take108_1 w i ≤ w i := by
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
  have mass1 : mass (take108_1 w) = mass w / 2 := by
    norm_num [mass, take108_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap2 : ∀ i, 0 ≤ take108_2 w i ∧ take108_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take108_2 w) = mass w / 2 := by
    norm_num [mass, take108_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap3 : ∀ i, 0 ≤ take108_3 w i ∧ take108_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take108_3 w) = mass w / 2 := by
    norm_num [mass, take108_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap4 : ∀ i, 0 ≤ take108_4 w i ∧ take108_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take108_4 w) = mass w / 2 := by
    norm_num [mass, take108_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut111 w + w 12) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap5 : ∀ i, 0 ≤ take108_5 w i ∧ take108_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take108_5 w) = mass w / 2 := by
    norm_num [mass, take108_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f8 w))) + ((1 / 2 : ℝ) * (f13 w) + ((1 / 2 : ℝ) * ((-(cut45 w))) + cut111 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111] ; ring
  have cap6 : ∀ i, 0 ≤ take108_6 w i ∧ take108_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take108_6 w) = mass w / 2 := by
    norm_num [mass, take108_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((153 / 1000 : ℝ) * (energy (take108_0 w)) + ((59 / 500 : ℝ) * (energy (take108_1 w)) + (161 / 1000 : ℝ) * (energy (take108_2 w)))) + (((39 / 500 : ℝ) * (energy (take108_3 w)) + (13 / 250 : ℝ) * (energy (take108_4 w))) + ((61 / 200 : ℝ) * (energy (take108_5 w)) + (133 / 1000 : ℝ) * (energy (take108_6 w))))) := by
    calc
      0 ≤ ((((((((99 / 1000 : ℝ) * ((w 0) * ((-(cut88 w)))) + (9 / 500 : ℝ) * ((w 0) * (cut111 w))) + ((18 / 125 : ℝ) * ((w 3) * (f8 w)) + ((1 / 1000 : ℝ) * ((w 3) * (f18 w)) + (23 / 1000 : ℝ) * ((w 3) * ((-(cut88 w))))))) + (((27 / 500 : ℝ) * ((w 5) * (f0 w)) + (9 / 200 : ℝ) * ((w 5) * (f7 w))) + ((9 / 1000 : ℝ) * ((w 5) * (f9 w)) + ((9 / 1000 : ℝ) * ((w 5) * (f12 w)) + (1 / 500 : ℝ) * ((w 6) * ((-(cut88 w)))))))) + ((((131 / 1000 : ℝ) * ((w 10) * (f3 w)) + (11 / 200 : ℝ) * ((w 10) * (f16 w))) + ((239 / 1000 : ℝ) * ((f0 w) * (f5 w)) + ((1 / 100 : ℝ) * ((f0 w) * (f20 w)) + (109 / 1000 : ℝ) * ((f0 w) * (cut84 w))))) + (((3 / 250 : ℝ) * ((f0 w) * ((-(cut88 w)))) + ((3 / 50 : ℝ) * ((f0 w) * (cut111 w)) + (3 / 500 : ℝ) * ((f1 w) * (f1 w)))) + ((27 / 500 : ℝ) * ((f1 w) * (f4 w)) + ((1 / 20 : ℝ) * ((f1 w) * (f5 w)) + (53 / 100 : ℝ) * ((f1 w) * (cut111 w))))))) + (((((37 / 500 : ℝ) * ((f2 w) * (f2 w)) + (189 / 1000 : ℝ) * ((f2 w) * (f3 w))) + ((39 / 250 : ℝ) * ((f2 w) * (f5 w)) + ((71 / 1000 : ℝ) * ((f2 w) * (f7 w)) + (267 / 1000 : ℝ) * ((f2 w) * (f8 w))))) + (((211 / 1000 : ℝ) * ((f2 w) * (f9 w)) + ((89 / 200 : ℝ) * ((f2 w) * (f10 w)) + (183 / 500 : ℝ) * ((f2 w) * (f18 w)))) + ((213 / 1000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((11 / 200 : ℝ) * ((f2 w) * ((-(cut88 w)))) + (19 / 200 : ℝ) * ((f2 w) * (cut107 w)))))) + ((((11 / 250 : ℝ) * ((f3 w) * (f13 w)) + (29 / 250 : ℝ) * ((f3 w) * (f19 w))) + ((1 / 1000 : ℝ) * ((f3 w) * ((-(cut76 w)))) + ((49 / 1000 : ℝ) * ((f3 w) * (cut107 w)) + (9 / 1000 : ℝ) * ((f4 w) * (f6 w))))) + (((83 / 1000 : ℝ) * ((f5 w) * (f5 w)) + ((31 / 1000 : ℝ) * ((f5 w) * (f6 w)) + (9 / 1000 : ℝ) * ((f5 w) * (f8 w)))) + ((37 / 500 : ℝ) * ((f5 w) * (f9 w)) + ((153 / 250 : ℝ) * ((f5 w) * (f10 w)) + (79 / 250 : ℝ) * ((f5 w) * (f19 w)))))))) + ((((((19 / 200 : ℝ) * ((f5 w) * ((-(cut88 w)))) + (241 / 1000 : ℝ) * ((f5 w) * ((-(cut108 w))))) + ((301 / 1000 : ℝ) * ((f5 w) * (cut111 w)) + ((39 / 200 : ℝ) * ((f6 w) * (f6 w)) + (223 / 1000 : ℝ) * ((f6 w) * (f7 w))))) + (((123 / 1000 : ℝ) * ((f6 w) * (f10 w)) + (89 / 500 : ℝ) * ((f6 w) * ((-(cut88 w))))) + ((271 / 1000 : ℝ) * ((f6 w) * (cut107 w)) + ((19 / 250 : ℝ) * ((f7 w) * (f18 w)) + (11 / 1000 : ℝ) * ((f7 w) * (f20 w)))))) + ((((83 / 500 : ℝ) * ((f7 w) * ((-(cut88 w)))) + (4 / 125 : ℝ) * ((f7 w) * (cut107 w))) + ((73 / 250 : ℝ) * ((f7 w) * (cut111 w)) + ((27 / 500 : ℝ) * ((f8 w) * (f18 w)) + (9 / 200 : ℝ) * ((f8 w) * (f19 w))))) + (((33 / 1000 : ℝ) * ((f8 w) * (cut111 w)) + ((109 / 1000 : ℝ) * ((f9 w) * (f18 w)) + (7 / 40 : ℝ) * ((f9 w) * ((-(cut108 w)))))) + ((527 / 1000 : ℝ) * ((f9 w) * (cut111 w)) + ((201 / 1000 : ℝ) * ((f10 w) * (f14 w)) + (29 / 250 : ℝ) * ((f10 w) * (f19 w))))))) + (((((447 / 1000 : ℝ) * ((f10 w) * (cut111 w)) + (7 / 200 : ℝ) * ((f12 w) * (f12 w))) + ((107 / 1000 : ℝ) * ((f12 w) * (f18 w)) + ((61 / 1000 : ℝ) * ((f13 w) * (f13 w)) + (7 / 125 : ℝ) * ((f16 w) * ((-(cut76 w))))))) + (((173 / 1000 : ℝ) * ((f18 w) * ((-(cut88 w)))) + ((53 / 250 : ℝ) * ((f19 w) * ((-(cut88 w)))) + (57 / 1000 : ℝ) * ((f19 w) * (cut111 w)))) + ((7 / 200 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((13 / 250 : ℝ) * (((-(cut0 w))) * ((-(cut88 w)))) + (37 / 125 : ℝ) * (((-(cut0 w))) * ((-(cut108 w)))))))) + ((((3 / 125 : ℝ) * (((-(cut0 w))) * (cut111 w)) + (11 / 200 : ℝ) * ((cut84 w) * (cut84 w))) + ((3 / 10 : ℝ) * (((-(cut85 w))) * (cut111 w)) + ((251 / 1000 : ℝ) * (((-(cut88 w))) * (cut107 w)) + (111 / 1000 : ℝ) * ((cut107 w) * (cut107 w))))) + (((129 / 1000 : ℝ) * (((-(cut108 w))) * ((-(cut108 w)))) + ((89 / 512 : ℝ) * (w 0 * w 0) + (21 / 6400 : ℝ) * (w 0 * w 1))) + ((137 / 32000 : ℝ) * (w 0 * w 2) + ((33 / 6400 : ℝ) * (w 0 * w 3) + (41 / 6400 : ℝ) * (w 0 * w 4)))))))) + (((((((201 / 32000 : ℝ) * (w 0 * w 5) + (217 / 32000 : ℝ) * (w 0 * w 6)) + ((193 / 32000 : ℝ) * (w 0 * w 7) + ((177 / 32000 : ℝ) * (w 0 * w 8) + (121 / 32000 : ℝ) * (w 0 * w 9)))) + (((173 / 32000 : ℝ) * (w 0 * w 10) + (209 / 32000 : ℝ) * (w 0 * w 11)) + ((157 / 32000 : ℝ) * (w 0 * w 12) + ((93 / 64000 : ℝ) * (w 1 * w 1) + (157 / 32000 : ℝ) * (w 1 * w 2))))) + ((((153 / 32000 : ℝ) * (w 1 * w 3) + (193 / 32000 : ℝ) * (w 1 * w 4)) + ((221 / 32000 : ℝ) * (w 1 * w 5) + ((237 / 32000 : ℝ) * (w 1 * w 6) + (213 / 32000 : ℝ) * (w 1 * w 7)))) + (((33 / 6400 : ℝ) * (w 1 * w 8) + ((141 / 32000 : ℝ) * (w 1 * w 9) + (193 / 32000 : ℝ) * (w 1 * w 10))) + ((197 / 32000 : ℝ) * (w 1 * w 11) + ((29 / 6400 : ℝ) * (w 1 * w 12) + (221 / 64000 : ℝ) * (w 2 * w 2)))))) + (((((37 / 6400 : ℝ) * (w 2 * w 3) + (161 / 32000 : ℝ) * (w 2 * w 4)) + ((157 / 32000 : ℝ) * (w 2 * w 5) + ((173 / 32000 : ℝ) * (w 2 * w 6) + (181 / 32000 : ℝ) * (w 2 * w 7)))) + (((133 / 32000 : ℝ) * (w 2 * w 8) + ((173 / 32000 : ℝ) * (w 2 * w 9) + (161 / 32000 : ℝ) * (w 2 * w 10))) + ((33 / 6400 : ℝ) * (w 2 * w 11) + ((177 / 32000 : ℝ) * (w 2 * w 12) + (149 / 64000 : ℝ) * (w 3 * w 3))))) + ((((157 / 32000 : ℝ) * (w 3 * w 4) + (11353 / 32000 : ℝ) * (w 3 * w 5)) + ((201 / 32000 : ℝ) * (w 3 * w 6) + ((177 / 32000 : ℝ) * (w 3 * w 7) + (161 / 32000 : ℝ) * (w 3 * w 8)))) + (((137 / 32000 : ℝ) * (w 3 * w 9) + ((157 / 32000 : ℝ) * (w 3 * w 10) + (193 / 32000 : ℝ) * (w 3 * w 11))) + ((173 / 32000 : ℝ) * (w 3 * w 12) + ((33 / 12800 : ℝ) * (w 4 * w 4) + (161 / 32000 : ℝ) * (w 4 * w 5))))))) + ((((((177 / 32000 : ℝ) * (w 4 * w 6) + (153 / 32000 : ℝ) * (w 4 * w 7)) + ((169 / 32000 : ℝ) * (w 4 * w 8) + ((177 / 32000 : ℝ) * (w 4 * w 9) + (33 / 6400 : ℝ) * (w 4 * w 10)))) + (((169 / 32000 : ℝ) * (w 4 * w 11) + (181 / 32000 : ℝ) * (w 4 * w 12)) + ((157 / 64000 : ℝ) * (w 5 * w 5) + ((141 / 32000 : ℝ) * (w 5 * w 6) + (149 / 32000 : ℝ) * (w 5 * w 7))))) + ((((197 / 32000 : ℝ) * (w 5 * w 8) + (173 / 32000 : ℝ) * (w 5 * w 9)) + ((193 / 32000 : ℝ) * (w 5 * w 10) + ((133 / 32000 : ℝ) * (w 5 * w 11) + (209 / 32000 : ℝ) * (w 5 * w 12)))) + (((1 / 512 : ℝ) * (w 6 * w 6) + ((133 / 32000 : ℝ) * (w 6 * w 7) + (181 / 32000 : ℝ) * (w 6 * w 8))) + ((189 / 32000 : ℝ) * (w 6 * w 9) + ((177 / 32000 : ℝ) * (w 6 * w 10) + (117 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((9 / 1280 : ℝ) * (w 6 * w 12) + (141 / 64000 : ℝ) * (w 7 * w 7)) + ((189 / 32000 : ℝ) * (w 7 * w 8) + ((197 / 32000 : ℝ) * (w 7 * w 9) + (37 / 6400 : ℝ) * (w 7 * w 10)))) + (((157 / 32000 : ℝ) * (w 7 * w 11) + ((137 / 32000 : ℝ) * (w 7 * w 12) + (173 / 64000 : ℝ) * (w 8 * w 8))) + ((149 / 32000 : ℝ) * (w 8 * w 9) + ((169 / 32000 : ℝ) * (w 8 * w 10) + (173 / 32000 : ℝ) * (w 8 * w 11))))) + ((((153 / 32000 : ℝ) * (w 8 * w 12) + (189 / 64000 : ℝ) * (w 9 * w 9)) + ((29 / 6400 : ℝ) * (w 9 * w 10) + ((213 / 32000 : ℝ) * (w 9 * w 11) + (129 / 32000 : ℝ) * (w 9 * w 12)))) + (((229 / 64000 : ℝ) * (w 10 * w 10) + ((137 / 32000 : ℝ) * (w 10 * w 11) + (181 / 32000 : ℝ) * (w 10 * w 12))) + ((173 / 64000 : ℝ) * (w 11 * w 11) + ((37 / 6400 : ℝ) * (w 11 * w 12) + (197 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h31)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h13)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h6 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h16)) (mul_nonneg (by norm_num) (mul_nonneg h10 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h43)) (mul_nonneg (by norm_num) (mul_nonneg h14 h14)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h18)) (mul_nonneg (by norm_num) (mul_nonneg h14 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h39)) (mul_nonneg (by norm_num) (mul_nonneg h18 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h31)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h31)) (mul_nonneg (by norm_num) (mul_nonneg h22 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (mul_nonneg (by norm_num) (mul_nonneg h25 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (mul_nonneg (by norm_num) (mul_nonneg h29 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, take108_0, take108_1, take108_2, take108_3, take108_4, take108_5, take108_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take108_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take108_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take108_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take108_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take108_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take108_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take108_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell108
end E128Session82f0.QFull
