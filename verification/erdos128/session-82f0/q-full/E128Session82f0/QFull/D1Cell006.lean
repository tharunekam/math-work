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

def take006_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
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
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take006_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take006_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take006_3 (w : W) : W := fun i => match i.val with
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

def take006_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take006_5 (w : W) : W := fun i => match i.val with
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

theorem cell006 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ cut7 w)
    (h39 : 0 ≤ cut8 w)
    (h40 : 0 ≤ (-(cut9 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f5 w)) + (f19 w + (cut0 w + cut8 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take006_0 w i ∧ take006_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take006_0 w) = mass w / 2 := by
    norm_num [mass, take006_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take006_1 w i ∧ take006_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take006_1 w) = mass w / 2 := by
    norm_num [mass, take006_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take006_2 w i ∧ take006_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take006_2 w) = mass w / 2 := by
    norm_num [mass, take006_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f5 w)) + (f19 w + (cut0 w + cut8 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take006_3 w i ∧ take006_3 w i ≤ w i := by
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
  have mass3 : mass (take006_3 w) = mass w / 2 := by
    norm_num [mass, take006_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut9 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut8 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take006_4 w i ∧ take006_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take006_4 w) = mass w / 2 := by
    norm_num [mass, take006_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi5 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap5 : ∀ i, 0 ≤ take006_5 w i ∧ take006_5 w i ≤ w i := by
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
  have mass5 : mass (take006_5 w) = mass w / 2 := by
    norm_num [mass, take006_5] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((24 / 125 : ℝ) * (energy (take006_0 w)) + ((759 / 2500 : ℝ) * (energy (take006_1 w)) + (1047 / 10000 : ℝ) * (energy (take006_2 w)))) + ((3 / 100 : ℝ) * (energy (take006_3 w)) + ((759 / 2500 : ℝ) * (energy (take006_4 w)) + (661 / 10000 : ℝ) * (energy (take006_5 w))))) := by
    calc
      0 ≤ ((((((((11 / 400 : ℝ) * ((w 1) * (f19 w)) + (281 / 5000 : ℝ) * ((w 2) * (f19 w))) + ((281 / 10000 : ℝ) * ((w 4) * (f6 w)) + ((133 / 2500 : ℝ) * ((w 4) * (f12 w)) + (241 / 10000 : ℝ) * ((w 4) * (f13 w))))) + (((189 / 2000 : ℝ) * ((w 4) * (f17 w)) + (263 / 10000 : ℝ) * ((w 4) * (cut7 w))) + ((223 / 5000 : ℝ) * ((w 5) * (f18 w)) + ((293 / 2000 : ℝ) * ((w 8) * (cut0 w)) + (2833 / 10000 : ℝ) * ((w 10) * (f10 w)))))) + ((((191 / 10000 : ℝ) * ((w 11) * (f19 w)) + (241 / 10000 : ℝ) * ((f1 w) * (f6 w))) + ((2311 / 10000 : ℝ) * ((f1 w) * (f12 w)) + ((3061 / 10000 : ℝ) * ((f1 w) * (f16 w)) + (1081 / 10000 : ℝ) * ((f1 w) * (f17 w))))) + (((7 / 625 : ℝ) * ((f1 w) * (f18 w)) + ((51 / 10000 : ℝ) * ((f1 w) * (f20 w)) + (1391 / 5000 : ℝ) * ((f1 w) * (cut1 w)))) + ((871 / 2500 : ℝ) * ((f1 w) * (cut7 w)) + ((2421 / 10000 : ℝ) * ((f1 w) * (cut8 w)) + (1463 / 5000 : ℝ) * ((f2 w) * (f16 w))))))) + (((((1237 / 2500 : ℝ) * ((f2 w) * (f18 w)) + (807 / 10000 : ℝ) * ((f2 w) * (f20 w))) + ((411 / 2500 : ℝ) * ((f2 w) * (cut1 w)) + ((7119 / 10000 : ℝ) * ((f2 w) * ((-(cut3 w)))) + (2609 / 10000 : ℝ) * ((f2 w) * (cut8 w))))) + (((3 / 50 : ℝ) * ((f3 w) * (f6 w)) + ((1609 / 10000 : ℝ) * ((f3 w) * (f18 w)) + (19 / 1250 : ℝ) * ((f3 w) * (f20 w)))) + ((5063 / 10000 : ℝ) * ((f3 w) * (cut8 w)) + ((1577 / 5000 : ℝ) * ((f4 w) * (f6 w)) + (149 / 2000 : ℝ) * ((f4 w) * (f17 w)))))) + ((((291 / 2500 : ℝ) * ((f4 w) * (cut7 w)) + (47 / 400 : ℝ) * ((f4 w) * (cut8 w))) + ((181 / 10000 : ℝ) * ((f5 w) * (f16 w)) + ((3811 / 10000 : ℝ) * ((f5 w) * (f18 w)) + (863 / 10000 : ℝ) * ((f5 w) * (f20 w))))) + (((61 / 1000 : ℝ) * ((f5 w) * (cut0 w)) + ((367 / 5000 : ℝ) * ((f5 w) * (cut8 w)) + (537 / 2000 : ℝ) * ((f6 w) * (f16 w)))) + ((163 / 10000 : ℝ) * ((f6 w) * (f20 w)) + ((1149 / 10000 : ℝ) * ((f6 w) * (cut0 w)) + (3033 / 10000 : ℝ) * ((f6 w) * ((-(cut3 w)))))))))) + ((((((2071 / 10000 : ℝ) * ((f8 w) * (f12 w)) + (2339 / 10000 : ℝ) * ((f8 w) * (f16 w))) + ((471 / 10000 : ℝ) * ((f8 w) * (f18 w)) + ((291 / 10000 : ℝ) * ((f8 w) * (f20 w)) + (2541 / 10000 : ℝ) * ((f8 w) * (cut1 w))))) + (((2521 / 10000 : ℝ) * ((f8 w) * (cut7 w)) + ((109 / 500 : ℝ) * ((f8 w) * (cut8 w)) + (159 / 1250 : ℝ) * ((f9 w) * (cut1 w)))) + ((1073 / 10000 : ℝ) * ((f9 w) * (cut7 w)) + ((246 / 625 : ℝ) * ((f10 w) * (f12 w)) + (1329 / 10000 : ℝ) * ((f10 w) * (f17 w)))))) + ((((2473 / 10000 : ℝ) * ((f10 w) * (cut0 w)) + (2063 / 10000 : ℝ) * ((f10 w) * (cut1 w))) + ((357 / 1000 : ℝ) * ((f10 w) * (cut8 w)) + ((119 / 1250 : ℝ) * ((f12 w) * (cut0 w)) + (11 / 400 : ℝ) * ((f13 w) * (f19 w))))) + (((241 / 10000 : ℝ) * ((f15 w) * (cut0 w)) + ((9 / 50 : ℝ) * ((f16 w) * (f19 w)) + (201 / 2500 : ℝ) * ((f16 w) * ((-(cut3 w)))))) + ((1753 / 5000 : ℝ) * ((f17 w) * (f17 w)) + ((1463 / 10000 : ℝ) * ((f17 w) * (f19 w)) + (2183 / 5000 : ℝ) * ((f17 w) * (cut0 w))))))) + (((((313 / 1250 : ℝ) * ((f17 w) * ((-(cut3 w)))) + (1251 / 5000 : ℝ) * ((f18 w) * (f19 w))) + ((1403 / 10000 : ℝ) * ((f18 w) * (cut0 w)) + ((2607 / 10000 : ℝ) * ((f18 w) * (cut1 w)) + (227 / 10000 : ℝ) * ((f19 w) * (f19 w))))) + (((29 / 500 : ℝ) * ((f19 w) * (f20 w)) + ((2117 / 10000 : ℝ) * ((f19 w) * (cut0 w)) + (4213 / 10000 : ℝ) * ((f19 w) * ((-(cut2 w)))))) + ((757 / 10000 : ℝ) * ((f19 w) * ((-(cut3 w)))) + ((2523 / 5000 : ℝ) * ((f19 w) * (cut8 w)) + (1967 / 10000 : ℝ) * ((cut0 w) * (cut0 w)))))) + ((((139 / 1000 : ℝ) * ((cut0 w) * ((-(cut3 w)))) + (7 / 2500 : ℝ) * ((cut0 w) * (cut7 w))) + ((253 / 1250 : ℝ) * ((cut1 w) * (cut1 w)) + ((463 / 5000 : ℝ) * ((cut1 w) * ((-(cut3 w)))) + (51 / 10000 : ℝ) * ((cut1 w) * (cut8 w))))) + (((1 / 20 : ℝ) * (((-(cut3 w))) * ((-(cut3 w)))) + ((131 / 2500 : ℝ) * (((-(cut3 w))) * (cut7 w)) + (769 / 2500 : ℝ) * ((cut8 w) * ((-(cut9 w)))))) + ((73 / 160000 : ℝ) * (w 0 * w 0) + ((1 / 1000 : ℝ) * (w 0 * w 1) + (39 / 40000 : ℝ) * (w 0 * w 2)))))))) + (((((((3 / 3200 : ℝ) * (w 0 * w 3) + (1 / 1000 : ℝ) * (w 0 * w 4)) + ((79 / 80000 : ℝ) * (w 0 * w 5) + ((41 / 40000 : ℝ) * (w 0 * w 6) + (43 / 40000 : ℝ) * (w 0 * w 7)))) + (((3 / 3200 : ℝ) * (w 0 * w 8) + ((11 / 10000 : ℝ) * (w 0 * w 9) + (83 / 80000 : ℝ) * (w 0 * w 10))) + ((1 / 1000 : ℝ) * (w 0 * w 11) + ((19 / 20000 : ℝ) * (w 0 * w 12) + (87 / 160000 : ℝ) * (w 1 * w 1))))) + ((((17 / 16000 : ℝ) * (w 1 * w 2) + (41 / 40000 : ℝ) * (w 1 * w 3)) + ((87 / 80000 : ℝ) * (w 1 * w 4) + ((39 / 40000 : ℝ) * (w 1 * w 5) + (81 / 80000 : ℝ) * (w 1 * w 6)))) + (((77 / 80000 : ℝ) * (w 1 * w 7) + ((37 / 40000 : ℝ) * (w 1 * w 8) + (79 / 80000 : ℝ) * (w 1 * w 9))) + ((41 / 40000 : ℝ) * (w 1 * w 10) + ((71 / 80000 : ℝ) * (w 1 * w 11) + (83 / 80000 : ℝ) * (w 1 * w 12)))))) + (((((83 / 160000 : ℝ) * (w 2 * w 2) + (11 / 10000 : ℝ) * (w 2 * w 3)) + ((77 / 80000 : ℝ) * (w 2 * w 4) + ((23 / 20000 : ℝ) * (w 2 * w 5) + (87 / 80000 : ℝ) * (w 2 * w 6)))) + (((67 / 80000 : ℝ) * (w 2 * w 7) + ((1 / 1000 : ℝ) * (w 2 * w 8) + (69 / 80000 : ℝ) * (w 2 * w 9))) + ((1 / 1000 : ℝ) * (w 2 * w 10) + ((61 / 80000 : ℝ) * (w 2 * w 11) + (89 / 80000 : ℝ) * (w 2 * w 12))))) + ((((93 / 160000 : ℝ) * (w 3 * w 3) + (41 / 40000 : ℝ) * (w 3 * w 4)) + ((89 / 80000 : ℝ) * (w 3 * w 5) + ((17 / 20000 : ℝ) * (w 3 * w 6) + (1 / 1000 : ℝ) * (w 3 * w 7)))) + (((69 / 80000 : ℝ) * (w 3 * w 8) + ((41 / 40000 : ℝ) * (w 3 * w 9) + (77 / 80000 : ℝ) * (w 3 * w 10))) + ((33 / 40000 : ℝ) * (w 3 * w 11) + ((39 / 40000 : ℝ) * (w 3 * w 12) + (71 / 160000 : ℝ) * (w 4 * w 4))))))) + ((((((39 / 40000 : ℝ) * (w 4 * w 5) + (73 / 80000 : ℝ) * (w 4 * w 6)) + ((77 / 80000 : ℝ) * (w 4 * w 7) + ((41 / 40000 : ℝ) * (w 4 * w 8) + (79 / 80000 : ℝ) * (w 4 * w 9)))) + (((37 / 40000 : ℝ) * (w 4 * w 10) + ((79 / 80000 : ℝ) * (w 4 * w 11) + (83 / 80000 : ℝ) * (w 4 * w 12))) + ((69 / 160000 : ℝ) * (w 5 * w 5) + ((1 / 1250 : ℝ) * (w 5 * w 6) + (21 / 20000 : ℝ) * (w 5 * w 7))))) + ((((73 / 80000 : ℝ) * (w 5 * w 8) + (43 / 40000 : ℝ) * (w 5 * w 9)) + ((73 / 80000 : ℝ) * (w 5 * w 10) + ((43 / 40000 : ℝ) * (w 5 * w 11) + (37 / 40000 : ℝ) * (w 5 * w 12)))) + (((3 / 6400 : ℝ) * (w 6 * w 6) + ((87 / 80000 : ℝ) * (w 6 * w 7) + (21 / 20000 : ℝ) * (w 6 * w 8))) + ((89 / 80000 : ℝ) * (w 6 * w 9) + ((17 / 20000 : ℝ) * (w 6 * w 10) + (97 / 80000 : ℝ) * (w 6 * w 11)))))) + (((((69 / 80000 : ℝ) * (w 6 * w 12) + (83 / 160000 : ℝ) * (w 7 * w 7)) + ((11 / 10000 : ℝ) * (w 7 * w 8) + ((69 / 80000 : ℝ) * (w 7 * w 9) + (1 / 1000 : ℝ) * (w 7 * w 10)))) + (((77 / 80000 : ℝ) * (w 7 * w 11) + ((81 / 80000 : ℝ) * (w 7 * w 12) + (77 / 160000 : ℝ) * (w 8 * w 8))) + ((41 / 40000 : ℝ) * (w 8 * w 9) + ((17 / 16000 : ℝ) * (w 8 * w 10) + (9 / 8000 : ℝ) * (w 8 * w 11))))) + ((((7 / 8000 : ℝ) * (w 8 * w 12) + (71 / 160000 : ℝ) * (w 9 * w 9)) + ((41 / 40000 : ℝ) * (w 9 * w 10) + ((71 / 80000 : ℝ) * (w 9 * w 11) + (91 / 80000 : ℝ) * (w 9 * w 12)))) + (((77 / 160000 : ℝ) * (w 10 * w 10) + ((9 / 8000 : ℝ) * (w 10 * w 11) + (39 / 40000 : ℝ) * (w 10 * w 12))) + ((87 / 160000 : ℝ) * (w 11 * w 11) + ((83 / 80000 : ℝ) * (w 11 * w 12) + (79 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h25)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h30)) (mul_nonneg (by norm_num) (mul_nonneg h4 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h34)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h29)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h31)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (mul_nonneg (by norm_num) (mul_nonneg h17 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h39)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h29 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9, take006_0, take006_1, take006_2, take006_3, take006_4, take006_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take006_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take006_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take006_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take006_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take006_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take006_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell006
end E128Session82f0.QFull
