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

def take000_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take000_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take000_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take000_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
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

def take000_4 (w : W) : W := fun i => match i.val with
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

theorem cell000 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h35 : 0 ≤ cut1 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f0 w) + (1 / 3 : ℝ) * (f2 w)) + ((1 / 3 : ℝ) * (f3 w) + (f4 w + (1 / 3 : ℝ) * (f6 w)))) + (((1 / 3 : ℝ) * (f9 w) + ((1 / 3 : ℝ) * (f12 w) + (1 / 3 : ℝ) * (f16 w))) + ((1 / 3 : ℝ) * (f19 w) + ((1 / 3 : ℝ) * (cut0 w) + (1 / 75 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut1 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take000_0 w i ∧ take000_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take000_0 w) = mass w / 2 := by
    norm_num [mass, take000_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (3 / 4 : ℝ) * (f4 w)) + ((1 / 4 : ℝ) * (f6 w) + ((1 / 4 : ℝ) * (f12 w) + (1 / 4 : ℝ) * (f14 w)))) + (((1 / 2 : ℝ) * (f17 w) + (1 / 4 : ℝ) * (f19 w)) + ((1 / 4 : ℝ) * (f20 w) + ((1 / 4 : ℝ) * (cut1 w) + (1 / 100 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take000_1 w i ∧ take000_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take000_1 w) = mass w / 2 := by
    norm_num [mass, take000_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 4 : ℝ) * (f4 w)) + ((1 / 2 : ℝ) * (f5 w) + ((1 / 4 : ℝ) * (f6 w) + (1 / 4 : ℝ) * (f12 w)))) + (((1 / 4 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f18 w) + (1 / 4 : ℝ) * (f19 w))) + ((1 / 4 : ℝ) * (f20 w) + ((1 / 4 : ℝ) * (cut1 w) + (1 / 100 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take000_2 w i ∧ take000_2 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take000_2 w) = mass w / 2 := by
    norm_num [mass, take000_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut1 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take000_3 w i ∧ take000_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take000_3 w) = mass w / 2 := by
    norm_num [mass, take000_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut1 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take000_4 w i ∧ take000_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take000_4 w) = mass w / 2 := by
    norm_num [mass, take000_4] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((9 / 50 : ℝ) * (energy (take000_0 w)) + (381 / 1000 : ℝ) * (energy (take000_1 w))) + ((189 / 1000 : ℝ) * (energy (take000_2 w)) + ((41 / 500 : ℝ) * (energy (take000_3 w)) + (21 / 125 : ℝ) * (energy (take000_4 w))))) := by
    calc
      0 ≤ ((((((((103 / 1000 : ℝ) * ((w 1) * (f6 w)) + (107 / 1000 : ℝ) * ((w 1) * (f10 w))) + ((181 / 250 : ℝ) * ((w 1) * (f19 w)) + ((8 / 25 : ℝ) * ((w 3) * (f19 w)) + (23 / 1000 : ℝ) * ((w 4) * (f0 w))))) + (((381 / 500 : ℝ) * ((w 4) * (f4 w)) + (303 / 1000 : ℝ) * ((w 4) * (f17 w))) + ((73 / 1000 : ℝ) * ((w 4) * (cut1 w)) + ((51 / 500 : ℝ) * ((w 6) * (f10 w)) + (173 / 500 : ℝ) * ((w 7) * (f2 w)))))) + ((((187 / 1000 : ℝ) * ((w 8) * (f6 w)) + (59 / 500 : ℝ) * ((w 10) * (f10 w))) + ((103 / 500 : ℝ) * ((w 10) * (f13 w)) + ((63 / 1000 : ℝ) * ((w 10) * (f19 w)) + (41 / 200 : ℝ) * ((w 10) * (cut1 w))))) + (((47 / 250 : ℝ) * ((w 11) * (f6 w)) + ((19 / 200 : ℝ) * ((w 12) * (f2 w)) + (699 / 1000 : ℝ) * ((f0 w) * (f2 w)))) + ((26 / 125 : ℝ) * ((f0 w) * (f12 w)) + ((99 / 1000 : ℝ) * ((f0 w) * (f19 w)) + (63 / 500 : ℝ) * ((f0 w) * (f20 w))))))) + (((((32 / 125 : ℝ) * ((f0 w) * (cut1 w)) + (29 / 200 : ℝ) * ((f1 w) * (f2 w))) + ((287 / 1000 : ℝ) * ((f1 w) * (f6 w)) + ((63 / 200 : ℝ) * ((f1 w) * (f12 w)) + (31 / 200 : ℝ) * ((f1 w) * (f14 w))))) + (((371 / 1000 : ℝ) * ((f1 w) * (f19 w)) + ((223 / 500 : ℝ) * ((f1 w) * (f20 w)) + (29 / 1000 : ℝ) * ((f2 w) * (f2 w)))) + ((29 / 125 : ℝ) * ((f2 w) * (f3 w)) + ((1 / 1000 : ℝ) * ((f2 w) * (f8 w)) + (93 / 250 : ℝ) * ((f2 w) * (f9 w)))))) + ((((527 / 1000 : ℝ) * ((f2 w) * (f15 w)) + (267 / 500 : ℝ) * ((f2 w) * (f17 w))) + ((63 / 200 : ℝ) * ((f2 w) * (f20 w)) + ((287 / 1000 : ℝ) * ((f2 w) * (cut0 w)) + (229 / 1000 : ℝ) * ((f3 w) * (f12 w))))) + (((1 / 8 : ℝ) * ((f3 w) * (f20 w)) + ((117 / 250 : ℝ) * ((f3 w) * (cut0 w)) + (11 / 125 : ℝ) * ((f3 w) * (cut1 w)))) + ((231 / 1000 : ℝ) * ((f4 w) * (f17 w)) + ((14 / 125 : ℝ) * ((f4 w) * (cut0 w)) + (193 / 1000 : ℝ) * ((f5 w) * (f6 w)))))))) + ((((((57 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (3 / 20 : ℝ) * ((f6 w) * (f8 w))) + ((63 / 1000 : ℝ) * ((f6 w) * (f15 w)) + ((13 / 200 : ℝ) * ((f6 w) * (f16 w)) + (18 / 125 : ℝ) * ((f6 w) * (f20 w))))) + (((137 / 250 : ℝ) * ((f6 w) * (cut0 w)) + (13 / 250 : ℝ) * ((f6 w) * (cut1 w))) + ((403 / 1000 : ℝ) * ((f8 w) * (f12 w)) + ((269 / 1000 : ℝ) * ((f8 w) * (f20 w)) + (193 / 1000 : ℝ) * ((f8 w) * (cut1 w)))))) + ((((317 / 1000 : ℝ) * ((f10 w) * (f12 w)) + (17 / 250 : ℝ) * ((f10 w) * (f13 w))) + ((113 / 500 : ℝ) * ((f10 w) * (f15 w)) + ((81 / 250 : ℝ) * ((f10 w) * (f17 w)) + (29 / 125 : ℝ) * ((f10 w) * (f18 w))))) + (((197 / 500 : ℝ) * ((f10 w) * (f19 w)) + ((14 / 125 : ℝ) * ((f10 w) * (f20 w)) + (24 / 25 : ℝ) * ((f10 w) * (cut0 w)))) + ((161 / 1000 : ℝ) * ((f10 w) * (cut1 w)) + ((43 / 500 : ℝ) * ((f12 w) * (f16 w)) + (123 / 1000 : ℝ) * ((f12 w) * (f18 w))))))) + (((((109 / 250 : ℝ) * ((f12 w) * (f19 w)) + (2 / 25 : ℝ) * ((f13 w) * (f14 w))) + ((147 / 1000 : ℝ) * ((f13 w) * (f17 w)) + ((59 / 250 : ℝ) * ((f13 w) * (cut0 w)) + (1 / 40 : ℝ) * ((f14 w) * (f14 w))))) + (((259 / 1000 : ℝ) * ((f14 w) * (cut0 w)) + ((161 / 1000 : ℝ) * ((f15 w) * (cut1 w)) + (83 / 1000 : ℝ) * ((f16 w) * (f16 w)))) + ((39 / 125 : ℝ) * ((f16 w) * (f19 w)) + ((173 / 1000 : ℝ) * ((f17 w) * (f17 w)) + (7 / 1000 : ℝ) * ((f17 w) * (f19 w)))))) + ((((233 / 1000 : ℝ) * ((f17 w) * (cut1 w)) + (33 / 1000 : ℝ) * ((f18 w) * (f20 w))) + ((403 / 1000 : ℝ) * ((f19 w) * (f19 w)) + ((521 / 1000 : ℝ) * ((f19 w) * (cut0 w)) + (91 / 200 : ℝ) * ((f19 w) * (cut1 w))))) + (((113 / 1000 : ℝ) * ((f20 w) * (cut1 w)) + ((131 / 500 : ℝ) * ((cut0 w) * (cut0 w)) + (11019 / 2500000 : ℝ) * (w 0 * w 0))) + ((5847 / 625000 : ℝ) * (w 0 * w 1) + ((5797 / 625000 : ℝ) * (w 0 * w 2) + (10919 / 1250000 : ℝ) * (w 0 * w 3)))))))) + (((((((5347 / 625000 : ℝ) * (w 0 * w 4) + (2861 / 312500 : ℝ) * (w 0 * w 5)) + ((9469 / 1250000 : ℝ) * (w 0 * w 6) + ((2811 / 312500 : ℝ) * (w 0 * w 7) + (4797 / 625000 : ℝ) * (w 0 * w 8)))) + (((12169 / 1250000 : ℝ) * (w 0 * w 9) + (10819 / 1250000 : ℝ) * (w 0 * w 10)) + ((5947 / 625000 : ℝ) * (w 0 * w 11) + ((10619 / 1250000 : ℝ) * (w 0 * w 12) + (12369 / 2500000 : ℝ) * (w 1 * w 1))))) + ((((11019 / 1250000 : ℝ) * (w 1 * w 2) + (5797 / 625000 : ℝ) * (w 1 * w 3)) + ((11369 / 1250000 : ℝ) * (w 1 * w 4) + ((10869 / 1250000 : ℝ) * (w 1 * w 5) + (634 / 78125 : ℝ) * (w 1 * w 6)))) + (((10669 / 1250000 : ℝ) * (w 1 * w 7) + ((10269 / 1250000 : ℝ) * (w 1 * w 8) + (5797 / 625000 : ℝ) * (w 1 * w 9))) + ((2561 / 312500 : ℝ) * (w 1 * w 10) + ((11319 / 1250000 : ℝ) * (w 1 * w 11) + (5647 / 625000 : ℝ) * (w 1 * w 12)))))) + (((((12169 / 2500000 : ℝ) * (w 2 * w 2) + (1593 / 156250 : ℝ) * (w 2 * w 3)) + ((13769 / 1250000 : ℝ) * (w 2 * w 4) + ((10769 / 1250000 : ℝ) * (w 2 * w 5) + (2511 / 312500 : ℝ) * (w 2 * w 6)))) + (((11819 / 1250000 : ℝ) * (w 2 * w 7) + ((10169 / 1250000 : ℝ) * (w 2 * w 8) + (5747 / 625000 : ℝ) * (w 2 * w 9))) + ((634 / 78125 : ℝ) * (w 2 * w 10) + ((11219 / 1250000 : ℝ) * (w 2 * w 11) + (1243 / 156250 : ℝ) * (w 2 * w 12))))) + ((((13319 / 2500000 : ℝ) * (w 3 * w 3) + (6547 / 625000 : ℝ) * (w 3 * w 4)) + ((5047 / 625000 : ℝ) * (w 3 * w 5) + ((9369 / 1250000 : ℝ) * (w 3 * w 6) + (1393 / 156250 : ℝ) * (w 3 * w 7)))) + (((4747 / 625000 : ℝ) * (w 3 * w 8) + ((10819 / 1250000 : ℝ) * (w 3 * w 9) + (10719 / 1250000 : ℝ) * (w 3 * w 10))) + ((4647 / 625000 : ℝ) * (w 3 * w 11) + ((11769 / 1250000 : ℝ) * (w 3 * w 12) + (12869 / 2500000 : ℝ) * (w 4 * w 4))))))) + ((((((9869 / 1250000 : ℝ) * (w 4 * w 5) + (5197 / 625000 : ℝ) * (w 4 * w 6)) + ((10919 / 1250000 : ℝ) * (w 4 * w 7) + ((9269 / 1250000 : ℝ) * (w 4 * w 8) + (2961 / 312500 : ℝ) * (w 4 * w 9)))) + (((40247 / 625000 : ℝ) * (w 4 * w 10) + ((9069 / 1250000 : ℝ) * (w 4 * w 11) + (1443 / 156250 : ℝ) * (w 4 * w 12))) + ((11869 / 2500000 : ℝ) * (w 5 * w 5) + ((3411 / 312500 : ℝ) * (w 5 * w 6) + (10419 / 1250000 : ℝ) * (w 5 * w 7))))) + ((((13769 / 1250000 : ℝ) * (w 5 * w 8) + (709 / 78125 : ℝ) * (w 5 * w 9)) + ((2811 / 312500 : ℝ) * (w 5 * w 10) + ((11069 / 1250000 : ℝ) * (w 5 * w 11) + (6147 / 625000 : ℝ) * (w 5 * w 12)))) + (((12919 / 2500000 : ℝ) * (w 6 * w 6) + ((6097 / 625000 : ℝ) * (w 6 * w 7) + (5897 / 625000 : ℝ) * (w 6 * w 8))) + ((11869 / 1250000 : ℝ) * (w 6 * w 9) + ((13019 / 1250000 : ℝ) * (w 6 * w 10) + (1293 / 156250 : ℝ) * (w 6 * w 11)))))) + (((((11569 / 1250000 : ℝ) * (w 6 * w 12) + (11469 / 2500000 : ℝ) * (w 7 * w 7)) + ((12319 / 1250000 : ℝ) * (w 7 * w 8) + ((1393 / 156250 : ℝ) * (w 7 * w 9) + (2761 / 312500 : ℝ) * (w 7 * w 10)))) + (((10869 / 1250000 : ℝ) * (w 7 * w 11) + ((4797 / 625000 : ℝ) * (w 7 * w 12) + (10669 / 2500000 : ℝ) * (w 8 * w 8))) + ((5997 / 625000 : ℝ) * (w 8 * w 9) + ((5947 / 625000 : ℝ) * (w 8 * w 10) + (11719 / 1250000 : ℝ) * (w 8 * w 11))))) + ((((2611 / 312500 : ℝ) * (w 8 * w 12) + (10819 / 2500000 : ℝ) * (w 9 * w 9)) + ((10719 / 1250000 : ℝ) * (w 9 * w 10) + ((5897 / 625000 : ℝ) * (w 9 * w 11) + (9269 / 1250000 : ℝ) * (w 9 * w 12)))) + (((13119 / 2500000 : ℝ) * (w 10 * w 10) + ((2611 / 312500 : ℝ) * (w 10 * w 11) + (12919 / 1250000 : ℝ) * (w 10 * w 12))) + ((12769 / 2500000 : ℝ) * (w 11 * w 11) + ((5747 / 625000 : ℝ) * (w 11 * w 12) + (12719 / 2500000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take000_0, take000_1, take000_2, take000_3, take000_4] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take000_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take000_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take000_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take000_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take000_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4]
#print axioms cell000
end E128Session82f0
