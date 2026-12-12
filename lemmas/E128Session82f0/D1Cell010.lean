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

def take010_0 (w : W) : W := fun i => match i.val with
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

def take010_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take010_2 (w : W) : W := fun i => match i.val with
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

def take010_3 (w : W) : W := fun i => match i.val with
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

theorem cell010 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut8 w)))
    (_h36 : 0 ≤ (-(cut9 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut9 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take010_0 w i ∧ take010_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take010_0 w) = mass w / 2 := by
    norm_num [mass, take010_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take010_1 w i ∧ take010_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take010_1 w) = mass w / 2 := by
    norm_num [mass, take010_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut8 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take010_2 w i ∧ take010_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take010_2 w) = mass w / 2 := by
    norm_num [mass, take010_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + (f19 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take010_3 w i ∧ take010_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take010_3 w) = mass w / 2 := by
    norm_num [mass, take010_3] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((3113 / 10000 : ℝ) * (energy (take010_0 w)) + (2617 / 10000 : ℝ) * (energy (take010_1 w))) + ((873 / 10000 : ℝ) * (energy (take010_2 w)) + (3397 / 10000 : ℝ) * (energy (take010_3 w)))) := by
    calc
      0 ≤ ((((((((17 / 400 : ℝ) * ((w 0) * (f7 w)) + (307 / 2500 : ℝ) * ((w 0) * (f19 w))) + ((189 / 10000 : ℝ) * ((w 1) * ((-(cut0 w)))) + ((51 / 10000 : ℝ) * ((w 2) * (f2 w)) + (1601 / 5000 : ℝ) * ((w 2) * (f19 w))))) + (((191 / 5000 : ℝ) * ((w 3) * (f2 w)) + (71 / 2000 : ℝ) * ((w 3) * (f8 w))) + ((1059 / 10000 : ℝ) * ((w 4) * (f2 w)) + ((283 / 10000 : ℝ) * ((w 4) * (f3 w)) + (47 / 5000 : ℝ) * ((w 4) * (f19 w)))))) + ((((2939 / 5000 : ℝ) * ((w 5) * (f2 w)) + (47 / 5000 : ℝ) * ((w 5) * (f10 w))) + ((4423 / 10000 : ℝ) * ((w 5) * (f12 w)) + ((4163 / 5000 : ℝ) * ((w 5) * (f19 w)) + (5619 / 10000 : ℝ) * ((w 6) * (f2 w))))) + (((4529 / 10000 : ℝ) * ((w 6) * (f13 w)) + ((1147 / 1250 : ℝ) * ((w 6) * (f19 w)) + (83 / 10000 : ℝ) * ((w 6) * ((-(cut0 w)))))) + ((793 / 5000 : ℝ) * ((w 7) * (f2 w)) + ((3581 / 10000 : ℝ) * ((w 7) * (f6 w)) + (4613 / 5000 : ℝ) * ((w 9) * (f2 w))))))) + (((((53 / 1250 : ℝ) * ((f0 w) * ((-(cut0 w)))) + (69 / 500 : ℝ) * ((f1 w) * (f6 w))) + ((71 / 5000 : ℝ) * ((f1 w) * (f20 w)) + ((843 / 10000 : ℝ) * ((f2 w) * (f5 w)) + (1991 / 10000 : ℝ) * ((f2 w) * (f7 w))))) + (((1919 / 2000 : ℝ) * ((f2 w) * (f10 w)) + ((33 / 100 : ℝ) * ((f2 w) * (f11 w)) + (13 / 500 : ℝ) * ((f2 w) * (f13 w)))) + ((11 / 80 : ℝ) * ((f2 w) * (f20 w)) + ((2549 / 10000 : ℝ) * ((f3 w) * (f3 w)) + (1051 / 5000 : ℝ) * ((f3 w) * (f7 w)))))) + ((((13 / 10000 : ℝ) * ((f3 w) * (f10 w)) + (3551 / 10000 : ℝ) * ((f3 w) * (f14 w))) + ((3691 / 10000 : ℝ) * ((f3 w) * (f20 w)) + ((907 / 5000 : ℝ) * ((f4 w) * (f6 w)) + (283 / 10000 : ℝ) * ((f4 w) * (f13 w))))) + (((1699 / 10000 : ℝ) * ((f5 w) * (f5 w)) + ((1343 / 10000 : ℝ) * ((f5 w) * (f6 w)) + (519 / 10000 : ℝ) * ((f5 w) * (f7 w)))) + ((59 / 5000 : ℝ) * ((f5 w) * (f8 w)) + ((519 / 10000 : ℝ) * ((f5 w) * (f10 w)) + (1167 / 10000 : ℝ) * ((f5 w) * (f12 w)))))))) + ((((((71 / 5000 : ℝ) * ((f5 w) * (f20 w)) + (2061 / 10000 : ℝ) * ((f6 w) * (f6 w))) + ((156 / 625 : ℝ) * ((f6 w) * (f7 w)) + ((649 / 10000 : ℝ) * ((f6 w) * (f10 w)) + (977 / 10000 : ℝ) * ((f6 w) * (f12 w))))) + (((36 / 625 : ℝ) * ((f6 w) * (f13 w)) + ((377 / 2000 : ℝ) * ((f6 w) * (f15 w)) + (17 / 40 : ℝ) * ((f6 w) * (f19 w)))) + ((389 / 10000 : ℝ) * ((f6 w) * (f20 w)) + ((10023 / 10000 : ℝ) * ((f7 w) * (f7 w)) + (47 / 2500 : ℝ) * ((f7 w) * (f8 w)))))) + ((((507 / 1250 : ℝ) * ((f7 w) * (f9 w)) + (6489 / 5000 : ℝ) * ((f7 w) * (f10 w))) + ((341 / 10000 : ℝ) * ((f7 w) * (f16 w)) + ((2371 / 10000 : ℝ) * ((f7 w) * (f19 w)) + (1921 / 10000 : ℝ) * ((f8 w) * (f12 w))))) + (((613 / 5000 : ℝ) * ((f8 w) * (f18 w)) + ((1063 / 10000 : ℝ) * ((f8 w) * (f19 w)) + (47 / 10000 : ℝ) * ((f8 w) * (f20 w)))) + ((507 / 10000 : ℝ) * ((f9 w) * ((-(cut0 w)))) + ((2033 / 5000 : ℝ) * ((f10 w) * (f12 w)) + (2391 / 5000 : ℝ) * ((f10 w) * (f16 w))))))) + (((((1087 / 5000 : ℝ) * ((f10 w) * (f19 w)) + (7551 / 10000 : ℝ) * ((f10 w) * (f20 w))) + ((1449 / 5000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + ((413 / 10000 : ℝ) * ((f12 w) * (f12 w)) + (2039 / 10000 : ℝ) * ((f12 w) * (f13 w))))) + (((153 / 5000 : ℝ) * ((f12 w) * (f18 w)) + ((883 / 2500 : ℝ) * ((f12 w) * (f19 w)) + (707 / 5000 : ℝ) * ((f13 w) * (f17 w)))) + ((47 / 10000 : ℝ) * ((f13 w) * ((-(cut8 w)))) + ((221 / 2500 : ℝ) * ((f14 w) * (f16 w)) + (3 / 1250 : ℝ) * ((f15 w) * (f16 w)))))) + ((((117 / 400 : ℝ) * ((f16 w) * (f19 w)) + (33 / 1000 : ℝ) * ((f16 w) * ((-(cut8 w))))) + ((2239 / 10000 : ℝ) * ((f16 w) * ((-(cut9 w)))) + ((1131 / 10000 : ℝ) * ((f17 w) * (f18 w)) + (3 / 2500 : ℝ) * ((f17 w) * ((-(cut0 w))))))) + (((117 / 500 : ℝ) * ((f19 w) * (f20 w)) + ((5673 / 10000 : ℝ) * ((f20 w) * ((-(cut9 w)))) + (513 / 5000 : ℝ) * (((-(cut0 w))) * ((-(cut9 w)))))) + ((5247 / 25000000 : ℝ) * (w 0 * w 0) + ((1093 / 3125000 : ℝ) * (w 0 * w 1) + (1243 / 3125000 : ℝ) * (w 0 * w 2)))))))) + (((((((171 / 390625 : ℝ) * (w 0 * w 3) + (6247 / 12500000 : ℝ) * (w 0 * w 4)) + ((6097 / 12500000 : ℝ) * (w 0 * w 5) + ((7097 / 12500000 : ℝ) * (w 0 * w 6) + (959 / 1562500 : ℝ) * (w 0 * w 7)))) + (((6897 / 12500000 : ℝ) * (w 0 * w 8) + ((4897 / 12500000 : ℝ) * (w 0 * w 9) + (6297 / 12500000 : ℝ) * (w 0 * w 10))) + ((3111 / 6250000 : ℝ) * (w 0 * w 11) + ((5347 / 12500000 : ℝ) * (w 0 * w 12) + (3497 / 25000000 : ℝ) * (w 1 * w 1))))) + ((((5347 / 12500000 : ℝ) * (w 1 * w 2) + (7097 / 12500000 : ℝ) * (w 1 * w 3)) + ((246 / 390625 : ℝ) * (w 1 * w 4) + ((3861 / 6250000 : ℝ) * (w 1 * w 5) + (4361 / 6250000 : ℝ) * (w 1 * w 6)))) + (((6797 / 12500000 : ℝ) * (w 1 * w 7) + ((3011 / 6250000 : ℝ) * (w 1 * w 8) + (2011 / 6250000 : ℝ) * (w 1 * w 9))) + ((3961 / 6250000 : ℝ) * (w 1 * w 10) + ((4097 / 12500000 : ℝ) * (w 1 * w 11) + (1743 / 3125000 : ℝ) * (w 1 * w 12)))))) + (((((4697 / 25000000 : ℝ) * (w 2 * w 2) + (6447 / 12500000 : ℝ) * (w 2 * w 3)) + ((1493 / 3125000 : ℝ) * (w 2 * w 4) + ((221 / 390625 : ℝ) * (w 2 * w 5) + (3411 / 6250000 : ℝ) * (w 2 * w 6)))) + (((6147 / 12500000 : ℝ) * (w 2 * w 7) + ((1343 / 3125000 : ℝ) * (w 2 * w 8) + (2311 / 6250000 : ℝ) * (w 2 * w 9))) + ((909 / 1562500 : ℝ) * (w 2 * w 10) + ((5947 / 12500000 : ℝ) * (w 2 * w 11) + (3161 / 6250000 : ℝ) * (w 2 * w 12))))) + ((((5697 / 25000000 : ℝ) * (w 3 * w 3) + (2611 / 6250000 : ℝ) * (w 3 * w 4)) + ((3161 / 6250000 : ℝ) * (w 3 * w 5) + ((759 / 1562500 : ℝ) * (w 3 * w 6) + (5397 / 12500000 : ℝ) * (w 3 * w 7)))) + (((2311 / 6250000 : ℝ) * (w 3 * w 8) + ((1593 / 3125000 : ℝ) * (w 3 * w 9) + (659 / 1562500 : ℝ) * (w 3 * w 10))) + ((6447 / 12500000 : ℝ) * (w 3 * w 11) + ((1393 / 3125000 : ℝ) * (w 3 * w 12) + (4747 / 25000000 : ℝ) * (w 4 * w 4))))))) + ((((((5847 / 12500000 : ℝ) * (w 4 * w 5) + (5597 / 12500000 : ℝ) * (w 4 * w 6)) + ((2461 / 6250000 : ℝ) * (w 4 * w 7) + ((5397 / 12500000 : ℝ) * (w 4 * w 8) + (7147 / 12500000 : ℝ) * (w 4 * w 9)))) + (((4797 / 12500000 : ℝ) * (w 4 * w 10) + ((3611 / 6250000 : ℝ) * (w 4 * w 11) + (5097 / 12500000 : ℝ) * (w 4 * w 12))) + ((6947 / 25000000 : ℝ) * (w 5 * w 5) + ((5447 / 12500000 : ℝ) * (w 5 * w 6) + (1193 / 3125000 : ℝ) * (w 5 * w 7))))) + ((((5247 / 12500000 : ℝ) * (w 5 * w 8) + (6997 / 12500000 : ℝ) * (w 5 * w 9)) + ((5897 / 12500000 : ℝ) * (w 5 * w 10) + ((1143 / 3125000 : ℝ) * (w 5 * w 11) + (7447 / 12500000 : ℝ) * (w 5 * w 12)))) + (((3947 / 25000000 : ℝ) * (w 6 * w 6) + ((1443 / 3125000 : ℝ) * (w 6 * w 7) + (4997 / 12500000 : ℝ) * (w 6 * w 8))) + ((7997 / 12500000 : ℝ) * (w 6 * w 9) + ((4397 / 12500000 : ℝ) * (w 6 * w 10) + (1393 / 3125000 : ℝ) * (w 6 * w 11)))))) + (((((5947 / 12500000 : ℝ) * (w 6 * w 12) + (5097 / 25000000 : ℝ) * (w 7 * w 7)) + ((3411 / 6250000 : ℝ) * (w 7 * w 8) + ((3661 / 6250000 : ℝ) * (w 7 * w 9) + (1243 / 3125000 : ℝ) * (w 7 * w 10)))) + (((7397 / 12500000 : ℝ) * (w 7 * w 11) + ((2011 / 6250000 : ℝ) * (w 7 * w 12) + (6047 / 25000000 : ℝ) * (w 8 * w 8))) + ((6547 / 12500000 : ℝ) * (w 8 * w 9) + ((5447 / 12500000 : ℝ) * (w 8 * w 10) + (3311 / 6250000 : ℝ) * (w 8 * w 11))))) + ((((5747 / 12500000 : ℝ) * (w 8 * w 12) + (4547 / 25000000 : ℝ) * (w 9 * w 9)) + ((7197 / 12500000 : ℝ) * (w 9 * w 10) + ((367 / 781250 : ℝ) * (w 9 * w 11) + (4997 / 12500000 : ℝ) * (w 9 * w 12)))) + (((4847 / 25000000 : ℝ) * (w 10 * w 10) + ((909 / 1562500 : ℝ) * (w 10 * w 11) + (6397 / 12500000 : ℝ) * (w 10 * w 12))) + ((4697 / 25000000 : ℝ) * (w 11 * w 11) + ((3161 / 6250000 : ℝ) * (w 11 * w 12) + (7947 / 25000000 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take010_0, take010_1, take010_2, take010_3] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take010_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take010_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take010_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take010_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3]
#print axioms cell010
end E128Session82f0
