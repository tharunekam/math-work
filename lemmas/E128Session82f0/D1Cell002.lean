import E128Session82f0.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0

def take002_0 (w : W) : W := fun i => match i.val with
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

def take002_1 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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
  | _ => 0

def take002_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take002_3 (w : W) : W := fun i => match i.val with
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

def take002_4 (w : W) : W := fun i => match i.val with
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

def take002_5 (w : W) : W := fun i => match i.val with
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

theorem cell002 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (_h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (_h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (_h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (_h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut2 w)))
    (_h37 : 0 ≤ cut3 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take002_0 w i ∧ take002_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take002_0 w) = mass w / 2 := by
    norm_num [mass, take002_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take002_1 w i ∧ take002_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take002_1 w) = mass w / 2 := by
    norm_num [mass, take002_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take002_2 w i ∧ take002_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take002_2 w) = mass w / 2 := by
    norm_num [mass, take002_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take002_3 w i ∧ take002_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take002_3 w) = mass w / 2 := by
    norm_num [mass, take002_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take002_4 w i ∧ take002_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
  have mass4 : mass (take002_4 w) = mass w / 2 := by
    norm_num [mass, take002_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap5 : ∀ i, 0 ≤ take002_5 w i ∧ take002_5 w i ≤ w i := by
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
  have mass5 : mass (take002_5 w) = mass w / 2 := by
    norm_num [mass, take002_5] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((179 / 1000 : ℝ) * (energy (take002_0 w)) + ((13 / 250 : ℝ) * (energy (take002_1 w)) + (7 / 100 : ℝ) * (energy (take002_2 w)))) + ((27 / 200 : ℝ) * (energy (take002_3 w)) + ((331 / 1000 : ℝ) * (energy (take002_4 w)) + (233 / 1000 : ℝ) * (energy (take002_5 w))))) := by
    calc
      0 ≤ ((((((((33 / 500 : ℝ) * ((w 1) * (f15 w)) + (227 / 250 : ℝ) * ((w 2) * (f2 w))) + ((1 / 4 : ℝ) * ((w 2) * (f6 w)) + ((437 / 1000 : ℝ) * ((w 2) * (f7 w)) + (61 / 500 : ℝ) * ((w 2) * (f8 w))))) + (((33 / 200 : ℝ) * ((w 2) * (f10 w)) + (58 / 125 : ℝ) * ((w 2) * (f13 w))) + ((67 / 500 : ℝ) * ((w 2) * (f14 w)) + ((9 / 50 : ℝ) * ((w 2) * (f17 w)) + (789 / 1000 : ℝ) * ((w 2) * (f19 w)))))) + ((((173 / 1000 : ℝ) * ((w 4) * (f13 w)) + (21 / 1000 : ℝ) * ((w 4) * (f14 w))) + ((39 / 125 : ℝ) * ((w 5) * (f2 w)) + ((3 / 125 : ℝ) * ((w 5) * (f14 w)) + (87 / 1000 : ℝ) * ((w 7) * (f10 w))))) + (((249 / 1000 : ℝ) * ((w 8) * (f2 w)) + ((8 / 25 : ℝ) * ((w 11) * (f10 w)) + (157 / 500 : ℝ) * ((w 11) * (f19 w)))) + ((613 / 1000 : ℝ) * ((w 12) * (f2 w)) + ((207 / 500 : ℝ) * ((f0 w) * (f15 w)) + (3 / 25 : ℝ) * ((f0 w) * (f20 w))))))) + (((((17 / 250 : ℝ) * ((f1 w) * (f2 w)) + (397 / 1000 : ℝ) * ((f1 w) * (f10 w))) + ((1 / 40 : ℝ) * ((f1 w) * (f14 w)) + ((89 / 200 : ℝ) * ((f1 w) * (f19 w)) + (19 / 200 : ℝ) * ((f1 w) * (f20 w))))) + (((811 / 1000 : ℝ) * ((f2 w) * (f4 w)) + ((3 / 40 : ℝ) * ((f2 w) * (f5 w)) + (11 / 200 : ℝ) * ((f2 w) * (f7 w)))) + ((139 / 1000 : ℝ) * ((f2 w) * (f8 w)) + ((49 / 200 : ℝ) * ((f2 w) * (f9 w)) + (31 / 50 : ℝ) * ((f2 w) * (f10 w)))))) + ((((21 / 500 : ℝ) * ((f2 w) * (f19 w)) + (29 / 1000 : ℝ) * ((f2 w) * (f20 w))) + ((7 / 250 : ℝ) * ((f3 w) * (f4 w)) + ((17 / 500 : ℝ) * ((f3 w) * (f5 w)) + (17 / 500 : ℝ) * ((f3 w) * (f14 w))))) + (((13 / 200 : ℝ) * ((f3 w) * (f19 w)) + ((1 / 40 : ℝ) * ((f4 w) * (f4 w)) + (43 / 200 : ℝ) * ((f4 w) * (f5 w)))) + ((116 / 125 : ℝ) * ((f4 w) * (f10 w)) + ((157 / 500 : ℝ) * ((f4 w) * (f12 w)) + (1 / 1000 : ℝ) * ((f4 w) * (f13 w)))))))) + ((((((27 / 200 : ℝ) * ((f4 w) * (f15 w)) + (459 / 500 : ℝ) * ((f4 w) * (f19 w))) + ((97 / 1000 : ℝ) * ((f4 w) * ((-(cut2 w)))) + ((607 / 1000 : ℝ) * ((f5 w) * (f10 w)) + (19 / 250 : ℝ) * ((f5 w) * (f14 w))))) + (((127 / 1000 : ℝ) * ((f5 w) * (f15 w)) + ((391 / 1000 : ℝ) * ((f5 w) * (cut3 w)) + (13 / 500 : ℝ) * ((f6 w) * (f6 w)))) + ((71 / 250 : ℝ) * ((f6 w) * (f8 w)) + ((3 / 250 : ℝ) * ((f6 w) * (f13 w)) + (1 / 125 : ℝ) * ((f6 w) * (f15 w)))))) + ((((53 / 500 : ℝ) * ((f6 w) * (f17 w)) + (13 / 500 : ℝ) * ((f6 w) * (f20 w))) + ((51 / 1000 : ℝ) * ((f7 w) * (f14 w)) + ((43 / 200 : ℝ) * ((f8 w) * (f10 w)) + (57 / 500 : ℝ) * ((f8 w) * (f13 w))))) + (((41 / 125 : ℝ) * ((f8 w) * (f14 w)) + ((6 / 125 : ℝ) * ((f8 w) * (f15 w)) + (18 / 125 : ℝ) * ((f8 w) * (f17 w)))) + ((51 / 125 : ℝ) * ((f8 w) * (f19 w)) + ((47 / 125 : ℝ) * ((f8 w) * (f20 w)) + (23 / 1000 : ℝ) * ((f9 w) * (f10 w))))))) + (((((1303 / 1000 : ℝ) * ((f10 w) * (f10 w)) + (7 / 20 : ℝ) * ((f10 w) * (f14 w))) + ((947 / 1000 : ℝ) * ((f10 w) * (f19 w)) + ((101 / 125 : ℝ) * ((f10 w) * (cut3 w)) + (1 / 40 : ℝ) * ((f12 w) * (f20 w))))) + (((23 / 100 : ℝ) * ((f13 w) * (f17 w)) + ((13 / 125 : ℝ) * ((f14 w) * (cut3 w)) + (119 / 250 : ℝ) * ((f15 w) * (f18 w)))) + ((223 / 1000 : ℝ) * ((f15 w) * (cut0 w)) + ((27 / 250 : ℝ) * ((f17 w) * (f17 w)) + (1 / 200 : ℝ) * ((f17 w) * (f20 w)))))) + ((((49 / 1000 : ℝ) * ((f18 w) * (f20 w)) + (7 / 500 : ℝ) * ((f19 w) * (f19 w))) + ((57 / 1000 : ℝ) * ((f19 w) * (f20 w)) + ((3 / 100 : ℝ) * ((f19 w) * (cut0 w)) + (13 / 200 : ℝ) * ((f19 w) * ((-(cut1 w))))))) + (((67 / 100 : ℝ) * ((f19 w) * (cut3 w)) + ((39 / 250 : ℝ) * ((f20 w) * ((-(cut2 w)))) + (201 / 1000 : ℝ) * ((cut3 w) * (cut3 w)))) + ((6363 / 2500000 : ℝ) * (w 0 * w 0) + ((5963 / 1250000 : ℝ) * (w 0 * w 1) + (2369 / 625000 : ℝ) * (w 0 * w 2)))))))) + (((((((2913 / 1250000 : ℝ) * (w 0 * w 3) + (547 / 312500 : ℝ) * (w 0 * w 4)) + ((4063 / 1250000 : ℝ) * (w 0 * w 5) + ((2819 / 625000 : ℝ) * (w 0 * w 6) + (997 / 312500 : ℝ) * (w 0 * w 7)))) + (((2019 / 625000 : ℝ) * (w 0 * w 8) + ((4363 / 1250000 : ℝ) * (w 0 * w 9) + (2363 / 1250000 : ℝ) * (w 0 * w 10))) + ((5563 / 1250000 : ℝ) * (w 0 * w 11) + ((3513 / 1250000 : ℝ) * (w 0 * w 12) + (5563 / 2500000 : ℝ) * (w 1 * w 1))))) + ((((2169 / 625000 : ℝ) * (w 1 * w 2) + (3763 / 1250000 : ℝ) * (w 1 * w 3)) + ((1519 / 625000 : ℝ) * (w 1 * w 4) + ((3663 / 1250000 : ℝ) * (w 1 * w 5) + (2619 / 625000 : ℝ) * (w 1 * w 6)))) + (((1169 / 625000 : ℝ) * (w 1 * w 7) + ((611 / 156250 : ℝ) * (w 1 * w 8) + (5213 / 1250000 : ℝ) * (w 1 * w 9))) + ((3213 / 1250000 : ℝ) * (w 1 * w 10) + ((5163 / 1250000 : ℝ) * (w 1 * w 11) + (4363 / 1250000 : ℝ) * (w 1 * w 12)))))) + (((((5613 / 2500000 : ℝ) * (w 2 * w 2) + (2519 / 625000 : ℝ) * (w 2 * w 3)) + ((230563 / 1250000 : ℝ) * (w 2 * w 4) + ((461 / 156250 : ℝ) * (w 2 * w 5) + (5263 / 1250000 : ℝ) * (w 2 * w 6)))) + (((3613 / 1250000 : ℝ) * (w 2 * w 7) + ((6163 / 1250000 : ℝ) * (w 2 * w 8) + (997 / 312500 : ℝ) * (w 2 * w 9))) + ((497 / 312500 : ℝ) * (w 2 * w 10) + ((1969 / 625000 : ℝ) * (w 2 * w 11) + (1569 / 625000 : ℝ) * (w 2 * w 12))))) + ((((6963 / 2500000 : ℝ) * (w 3 * w 3) + (1247 / 312500 : ℝ) * (w 3 * w 4)) + ((3113 / 1250000 : ℝ) * (w 3 * w 5) + ((1719 / 625000 : ℝ) * (w 3 * w 6) + (1519 / 625000 : ℝ) * (w 3 * w 7)))) + (((2169 / 625000 : ℝ) * (w 3 * w 8) + ((4663 / 1250000 : ℝ) * (w 3 * w 9) + (3913 / 1250000 : ℝ) * (w 3 * w 10))) + ((2113 / 1250000 : ℝ) * (w 3 * w 11) + ((5063 / 1250000 : ℝ) * (w 3 * w 12) + (5513 / 2500000 : ℝ) * (w 4 * w 4))))))) + ((((((611 / 156250 : ℝ) * (w 4 * w 5) + (1463 / 1250000 : ℝ) * (w 4 * w 6)) + ((4813 / 1250000 : ℝ) * (w 4 * w 7) + ((3613 / 1250000 : ℝ) * (w 4 * w 8) + (1969 / 625000 : ℝ) * (w 4 * w 9)))) + (((711 / 156250 : ℝ) * (w 4 * w 10) + ((243 / 78125 : ℝ) * (w 4 * w 11) + (2169 / 625000 : ℝ) * (w 4 * w 12))) + ((4263 / 2500000 : ℝ) * (w 5 * w 5) + ((261 / 156250 : ℝ) * (w 5 * w 6) + (1047 / 312500 : ℝ) * (w 5 * w 7))))) + ((((2119 / 625000 : ℝ) * (w 5 * w 8) + (3313 / 1250000 : ℝ) * (w 5 * w 9)) + ((5063 / 1250000 : ℝ) * (w 5 * w 10) + ((3263 / 1250000 : ℝ) * (w 5 * w 11) + (4963 / 1250000 : ℝ) * (w 5 * w 12)))) + (((2413 / 2500000 : ℝ) * (w 6 * w 6) + ((4513 / 1250000 : ℝ) * (w 6 * w 7) + (3313 / 1250000 : ℝ) * (w 6 * w 8))) + ((611 / 156250 : ℝ) * (w 6 * w 9) + ((819 / 625000 : ℝ) * (w 6 * w 10) + (2419 / 625000 : ℝ) * (w 6 * w 11)))))) + (((((2019 / 625000 : ℝ) * (w 6 * w 12) + (4113 / 2500000 : ℝ) * (w 7 * w 7)) + ((6663 / 1250000 : ℝ) * (w 7 * w 8) + ((1619 / 625000 : ℝ) * (w 7 * w 9) + (1247 / 312500 : ℝ) * (w 7 * w 10)))) + (((797 / 312500 : ℝ) * (w 7 * w 11) + ((611 / 156250 : ℝ) * (w 7 * w 12) + (1713 / 2500000 : ℝ) * (w 8 * w 8))) + ((2269 / 625000 : ℝ) * (w 8 * w 9) + ((1269 / 625000 : ℝ) * (w 8 * w 10) + (561 / 156250 : ℝ) * (w 8 * w 11))))) + ((((461 / 156250 : ℝ) * (w 8 * w 12) + (4863 / 2500000 : ℝ) * (w 9 * w 9)) + ((4113 / 1250000 : ℝ) * (w 9 * w 10) + ((4813 / 1250000 : ℝ) * (w 9 * w 11) + (2763 / 1250000 : ℝ) * (w 9 * w 12)))) + (((5863 / 2500000 : ℝ) * (w 10 * w 10) + ((5313 / 1250000 : ℝ) * (w 10 * w 11) + (4513 / 1250000 : ℝ) * (w 10 * w 12))) + ((4763 / 2500000 : ℝ) * (w 11 * w 11) + ((3963 / 1250000 : ℝ) * (w 11 * w 12) + (5663 / 2500000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take002_0, take002_1, take002_2, take002_3, take002_4, take002_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take002_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take002_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take002_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take002_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take002_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take002_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell002
end E128Session82f0
