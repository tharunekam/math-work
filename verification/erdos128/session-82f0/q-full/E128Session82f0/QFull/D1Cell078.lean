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

def take078_0 (w : W) : W := fun i => match i.val with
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

def take078_1 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take078_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take078_3 (w : W) : W := fun i => match i.val with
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

def take078_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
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
  | _ => w 12

def take078_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
  | 1 => 0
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
  | _ => w 12

theorem cell078 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ cut76 w)
    (_h37 : 0 ≤ cut77 w)
    (h38 : 0 ≤ (-(cut78 w)))
    (h39 : 0 ≤ (-(cut79 w)))
    (h40 : 0 ≤ cut80 w) : Good w := by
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
      0 ≤ ((f6 w + (f7 w + f8 w)) + (f19 w + ((-(cut0 w)) + cut80 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi0 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (cut80 w + (w 7 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap0 : ∀ i, 0 ≤ take078_0 w i ∧ take078_0 w i ≤ w i := by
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
  have mass0 : mass (take078_0 w) = mass w / 2 := by
    norm_num [mass, take078_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ cut80 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi1 : 0 ≤ w 0 - (mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ (f9 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap1 : ∀ i, 0 ≤ take078_1 w i ∧ take078_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take078_1 w) = mass w / 2 := by
    norm_num [mass, take078_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ cut80 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi2 : 0 ≤ w 5 - (mass w / 2 - (((w 1 + w 2) + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ (f8 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap2 : ∀ i, 0 ≤ take078_2 w i ∧ take078_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take078_2 w) = mass w / 2 := by
    norm_num [mass, take078_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f7 w) + ((1 / 2 : ℝ) * (f8 w) + (1 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * ((-(cut45 w)))) + ((1 / 2 : ℝ) * ((-(cut78 w))) + (1 / 2 : ℝ) * (cut80 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap3 : ∀ i, 0 ≤ take078_3 w i ∧ take078_3 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take078_3 w) = mass w / 2 := by
    norm_num [mass, take078_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f8 w + (f9 w + f10 w)) + (f15 w + ((-(cut45 w)) + cut80 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi4 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap4 : ∀ i, 0 ≤ take078_4 w i ∧ take078_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take078_4 w) = mass w / 2 := by
    norm_num [mass, take078_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((2 * (f9 w) + f10 w) + (f15 w + ((-(cut45 w)) + cut80 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut77 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80] ; ring
  have cap5 : ∀ i, 0 ≤ take078_5 w i ∧ take078_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take078_5 w) = mass w / 2 := by
    norm_num [mass, take078_5] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((71 / 1000 : ℝ) * (energy (take078_0 w)) + ((29 / 500 : ℝ) * (energy (take078_1 w)) + (17 / 200 : ℝ) * (energy (take078_2 w)))) + ((203 / 1000 : ℝ) * (energy (take078_3 w)) + ((331 / 1000 : ℝ) * (energy (take078_4 w)) + (63 / 250 : ℝ) * (energy (take078_5 w))))) := by
    calc
      0 ≤ ((((((((21 / 200 : ℝ) * ((w 1) * (f1 w)) + (53 / 1000 : ℝ) * ((w 3) * (f6 w))) + ((9 / 100 : ℝ) * ((w 4) * (f4 w)) + ((17 / 250 : ℝ) * ((w 4) * (f6 w)) + (3 / 200 : ℝ) * ((w 4) * (f17 w))))) + (((73 / 200 : ℝ) * ((w 7) * (cut80 w)) + (421 / 1000 : ℝ) * ((w 8) * (f8 w))) + ((93 / 250 : ℝ) * ((w 9) * (cut80 w)) + ((233 / 1000 : ℝ) * ((w 10) * (f1 w)) + (53 / 1000 : ℝ) * ((w 10) * (f17 w)))))) + ((((31 / 125 : ℝ) * ((w 10) * (f18 w)) + (143 / 1000 : ℝ) * ((w 10) * ((-(cut79 w))))) + ((143 / 1000 : ℝ) * ((w 10) * (cut80 w)) + ((14 / 25 : ℝ) * ((w 11) * (cut80 w)) + (31 / 125 : ℝ) * ((w 12) * (cut80 w))))) + (((9 / 50 : ℝ) * ((f0 w) * (f7 w)) + ((39 / 200 : ℝ) * ((f0 w) * (f8 w)) + (9 / 100 : ℝ) * ((f0 w) * (f20 w)))) + ((139 / 250 : ℝ) * ((f0 w) * ((-(cut45 w)))) + ((323 / 1000 : ℝ) * ((f0 w) * ((-(cut78 w)))) + (79 / 250 : ℝ) * ((f1 w) * (f8 w))))))) + (((((91 / 100 : ℝ) * ((f1 w) * (f10 w)) + (3 / 200 : ℝ) * ((f1 w) * (f14 w))) + ((53 / 1000 : ℝ) * ((f1 w) * (f15 w)) + ((267 / 500 : ℝ) * ((f1 w) * ((-(cut45 w)))) + (9 / 100 : ℝ) * ((f1 w) * ((-(cut78 w))))))) + (((21 / 200 : ℝ) * ((f2 w) * (f6 w)) + (233 / 1000 : ℝ) * ((f4 w) * (f7 w))) + ((47 / 250 : ℝ) * ((f4 w) * (f8 w)) + ((53 / 1000 : ℝ) * ((f4 w) * (f19 w)) + (19 / 500 : ℝ) * ((f4 w) * (f20 w)))))) + ((((609 / 1000 : ℝ) * ((f4 w) * ((-(cut45 w)))) + (21 / 200 : ℝ) * ((f4 w) * (cut76 w))) + ((47 / 125 : ℝ) * ((f4 w) * ((-(cut78 w)))) + ((707 / 1000 : ℝ) * ((f5 w) * (f8 w)) + (9 / 200 : ℝ) * ((f5 w) * (f9 w))))) + (((481 / 500 : ℝ) * ((f5 w) * (f10 w)) + ((31 / 125 : ℝ) * ((f5 w) * (f19 w)) + (293 / 500 : ℝ) * ((f5 w) * ((-(cut45 w)))))) + ((263 / 1000 : ℝ) * ((f5 w) * ((-(cut78 w)))) + ((39 / 125 : ℝ) * ((f5 w) * (cut80 w)) + (9 / 100 : ℝ) * ((f6 w) * (f6 w)))))))) + ((((((49 / 500 : ℝ) * ((f6 w) * (f8 w)) + (21 / 200 : ℝ) * ((f6 w) * (f14 w))) + ((19 / 500 : ℝ) * ((f6 w) * (f19 w)) + ((23 / 1000 : ℝ) * ((f6 w) * ((-(cut78 w)))) + (33 / 250 : ℝ) * ((f6 w) * (cut80 w))))) + (((3 / 200 : ℝ) * ((f7 w) * (f7 w)) + (211 / 1000 : ℝ) * ((f7 w) * (f9 w))) + ((323 / 1000 : ℝ) * ((f7 w) * (f10 w)) + ((233 / 1000 : ℝ) * ((f7 w) * ((-(cut45 w)))) + (203 / 500 : ℝ) * ((f8 w) * (f8 w)))))) + ((((3 / 50 : ℝ) * ((f8 w) * (f17 w)) + (3 / 100 : ℝ) * ((f8 w) * ((-(cut0 w))))) + ((9 / 100 : ℝ) * ((f8 w) * ((-(cut45 w)))) + ((519 / 1000 : ℝ) * ((f9 w) * (f9 w)) + (83 / 1000 : ℝ) * ((f9 w) * (f10 w))))) + (((32 / 125 : ℝ) * ((f9 w) * (f12 w)) + ((203 / 1000 : ℝ) * ((f9 w) * (f17 w)) + (1 / 125 : ℝ) * ((f9 w) * ((-(cut45 w)))))) + ((11 / 1000 : ℝ) * ((f9 w) * (cut80 w)) + ((53 / 1000 : ℝ) * ((f10 w) * (f10 w)) + (53 / 1000 : ℝ) * ((f10 w) * (f13 w))))))) + (((((143 / 500 : ℝ) * ((f10 w) * (f14 w)) + (233 / 1000 : ℝ) * ((f10 w) * (f18 w))) + ((53 / 1000 : ℝ) * ((f10 w) * ((-(cut45 w)))) + ((53 / 1000 : ℝ) * ((f12 w) * (f19 w)) + (233 / 1000 : ℝ) * ((f13 w) * (f19 w))))) + (((53 / 1000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (47 / 500 : ℝ) * ((f13 w) * (cut80 w))) + ((271 / 1000 : ℝ) * ((f15 w) * (f18 w)) + ((233 / 1000 : ℝ) * ((f18 w) * ((-(cut45 w)))) + (143 / 1000 : ℝ) * ((f19 w) * (f19 w)))))) + ((((3 / 200 : ℝ) * (((-(cut0 w))) * ((-(cut0 w)))) + (47 / 125 : ℝ) * (((-(cut0 w))) * (cut76 w))) + ((11 / 1000 : ℝ) * (((-(cut78 w))) * (cut80 w)) + ((143 / 1000 : ℝ) * (((-(cut79 w))) * ((-(cut79 w)))) + (149 / 32000 : ℝ) * (w 0 * w 0)))) + (((1 / 128 : ℝ) * (w 0 * w 1) + ((1 / 128 : ℝ) * (w 0 * w 2) + (133 / 16000 : ℝ) * (w 0 * w 3))) + ((27 / 3200 : ℝ) * (w 0 * w 4) + ((137 / 16000 : ℝ) * (w 0 * w 5) + (133 / 16000 : ℝ) * (w 0 * w 6)))))))) + (((((((151 / 16000 : ℝ) * (w 0 * w 7) + (139 / 16000 : ℝ) * (w 0 * w 8)) + ((119 / 16000 : ℝ) * (w 0 * w 9) + ((149 / 16000 : ℝ) * (w 0 * w 10) + (149 / 16000 : ℝ) * (w 0 * w 11)))) + (((143 / 16000 : ℝ) * (w 0 * w 12) + (133 / 32000 : ℝ) * (w 1 * w 1)) + ((133 / 16000 : ℝ) * (w 1 * w 2) + ((1 / 128 : ℝ) * (w 1 * w 3) + (127 / 16000 : ℝ) * (w 1 * w 4))))) + ((((29 / 3200 : ℝ) * (w 1 * w 5) + (141 / 16000 : ℝ) * (w 1 * w 6)) + ((143 / 16000 : ℝ) * (w 1 * w 7) + ((147 / 16000 : ℝ) * (w 1 * w 8) + (127 / 16000 : ℝ) * (w 1 * w 9)))) + (((141 / 16000 : ℝ) * (w 1 * w 10) + ((141 / 16000 : ℝ) * (w 1 * w 11) + (151 / 16000 : ℝ) * (w 1 * w 12))) + ((133 / 32000 : ℝ) * (w 2 * w 2) + ((1 / 128 : ℝ) * (w 2 * w 3) + (127 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((29 / 3200 : ℝ) * (w 2 * w 5) + (141 / 16000 : ℝ) * (w 2 * w 6)) + ((143 / 16000 : ℝ) * (w 2 * w 7) + ((147 / 16000 : ℝ) * (w 2 * w 8) + (127 / 16000 : ℝ) * (w 2 * w 9)))) + (((141 / 16000 : ℝ) * (w 2 * w 10) + (141 / 16000 : ℝ) * (w 2 * w 11)) + ((151 / 16000 : ℝ) * (w 2 * w 12) + ((117 / 32000 : ℝ) * (w 3 * w 3) + (119 / 16000 : ℝ) * (w 3 * w 4))))) + ((((169 / 16000 : ℝ) * (w 3 * w 5) + (33 / 3200 : ℝ) * (w 3 * w 6)) + ((27 / 3200 : ℝ) * (w 3 * w 7) + ((31 / 3200 : ℝ) * (w 3 * w 8) + (119 / 16000 : ℝ) * (w 3 * w 9)))) + (((133 / 16000 : ℝ) * (w 3 * w 10) + ((149 / 16000 : ℝ) * (w 3 * w 11) + (127 / 16000 : ℝ) * (w 3 * w 12))) + ((121 / 32000 : ℝ) * (w 4 * w 4) + ((171 / 16000 : ℝ) * (w 4 * w 5) + (151 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((137 / 16000 : ℝ) * (w 4 * w 7) + (141 / 16000 : ℝ) * (w 4 * w 8)) + ((121 / 16000 : ℝ) * (w 4 * w 9) + ((27 / 3200 : ℝ) * (w 4 * w 10) + (151 / 16000 : ℝ) * (w 4 * w 11)))) + (((129 / 16000 : ℝ) * (w 4 * w 12) + (1 / 256 : ℝ) * (w 5 * w 5)) + ((121 / 16000 : ℝ) * (w 5 * w 6) + ((139 / 16000 : ℝ) * (w 5 * w 7) + (111 / 16000 : ℝ) * (w 5 * w 8))))) + ((((31 / 3200 : ℝ) * (w 5 * w 9) + (137 / 16000 : ℝ) * (w 5 * w 10)) + ((121 / 16000 : ℝ) * (w 5 * w 11) + ((131 / 16000 : ℝ) * (w 5 * w 12) + (117 / 32000 : ℝ) * (w 6 * w 6)))) + (((27 / 3200 : ℝ) * (w 6 * w 7) + ((123 / 16000 : ℝ) * (w 6 * w 8) + (151 / 16000 : ℝ) * (w 6 * w 9))) + ((133 / 16000 : ℝ) * (w 6 * w 10) + ((133 / 16000 : ℝ) * (w 6 * w 11) + (143 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((121 / 32000 : ℝ) * (w 7 * w 7) + (141 / 16000 : ℝ) * (w 7 * w 8)) + ((137 / 16000 : ℝ) * (w 7 * w 9) + ((103 / 16000 : ℝ) * (w 7 * w 10) + (27 / 3200 : ℝ) * (w 7 * w 11)))) + (((129 / 16000 : ℝ) * (w 7 * w 12) + (129 / 32000 : ℝ) * (w 8 * w 8)) + ((157 / 16000 : ℝ) * (w 8 * w 9) + ((139 / 16000 : ℝ) * (w 8 * w 10) + (123 / 16000 : ℝ) * (w 8 * w 11))))) + ((((149 / 16000 : ℝ) * (w 8 * w 12) + (121 / 32000 : ℝ) * (w 9 * w 9)) + ((27 / 3200 : ℝ) * (w 9 * w 10) + ((151 / 16000 : ℝ) * (w 9 * w 11) + (29 / 3200 : ℝ) * (w 9 * w 12)))) + (((117 / 32000 : ℝ) * (w 10 * w 10) + ((149 / 16000 : ℝ) * (w 10 * w 11) + (143 / 16000 : ℝ) * (w 10 * w 12))) + ((117 / 32000 : ℝ) * (w 11 * w 11) + ((127 / 16000 : ℝ) * (w 11 * w 12) + (137 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h14)) (mul_nonneg (by norm_num) (mul_nonneg h3 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (mul_nonneg (by norm_num) (mul_nonneg h4 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h40)) (mul_nonneg (by norm_num) (mul_nonneg h8 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h14)) (mul_nonneg (by norm_num) (mul_nonneg h10 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h31)) (mul_nonneg (by norm_num) (mul_nonneg h10 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h40)) (mul_nonneg (by norm_num) (mul_nonneg h12 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h21)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h21))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h14 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (mul_nonneg (by norm_num) (mul_nonneg h18 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (mul_nonneg (by norm_num) (mul_nonneg h20 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h30)) (mul_nonneg (by norm_num) (mul_nonneg h21 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h22)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h30)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h26))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h34)) (mul_nonneg (by norm_num) (mul_nonneg h34 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut78, cut79, cut80, take078_0, take078_1, take078_2, take078_3, take078_4, take078_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take078_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take078_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take078_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take078_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take078_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take078_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell078
end E128Session82f0.QFull
