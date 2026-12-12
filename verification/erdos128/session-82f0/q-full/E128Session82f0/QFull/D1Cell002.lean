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

def take002_0 (w : W) : W := fun i => match i.val with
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

def take002_1 (w : W) : W := fun i => match i.val with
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

def take002_2 (w : W) : W := fun i => match i.val with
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

theorem cell002 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ cut3 w)
    (_h38 : 0 ≤ (-(cut4 w)))
    (h39 : 0 ≤ cut5 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have hi0 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have cap0 : ∀ i, 0 ≤ take002_0 w i ∧ take002_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass0 : mass (take002_0 w) = mass w / 2 := by
    norm_num [mass, take002_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f3 w + (f12 w + f16 w)) + (f17 w + (cut1 w + cut5 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut5 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have cap1 : ∀ i, 0 ≤ take002_1 w i ∧ take002_1 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take002_1 w) = mass w / 2 := by
    norm_num [mass, take002_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f4 w)) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f12 w))) + (((1 / 2 : ℝ) * (f16 w) + f17 w) + ((1 / 2 : ℝ) * (f19 w) + (cut5 w + (1 / 2 : ℝ) * (w 6))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + f9 w) + (f16 w + (f17 w + 2 * (cut5 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5] ; ring
  have cap2 : ∀ i, 0 ≤ take002_2 w i ∧ take002_2 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take002_2 w) = mass w / 2 := by
    norm_num [mass, take002_2] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((2 / 5 : ℝ) * (energy (take002_0 w)) + ((3 / 50 : ℝ) * (energy (take002_1 w)) + (27 / 50 : ℝ) * (energy (take002_2 w)))) := by
    calc
      0 ≤ ((((((((1 / 25 : ℝ) * ((w 0) * (f9 w)) + (2 / 5 : ℝ) * ((w 1) * (f0 w))) + ((1 / 5 : ℝ) * ((w 1) * (f10 w)) + (1 / 5 : ℝ) * ((w 1) * (f17 w)))) + (((1 / 25 : ℝ) * ((w 4) * (f0 w)) + (3 / 25 : ℝ) * ((w 7) * (cut5 w))) + ((4 / 25 : ℝ) * ((w 10) * (f0 w)) + (4 / 25 : ℝ) * ((w 11) * (cut1 w))))) + ((((2 / 25 : ℝ) * ((f0 w) * (f2 w)) + (4 / 25 : ℝ) * ((f0 w) * (f4 w))) + ((6 / 25 : ℝ) * ((f0 w) * (f12 w)) + (1 / 5 : ℝ) * ((f0 w) * (f15 w)))) + (((6 / 25 : ℝ) * ((f0 w) * (f16 w)) + (1 / 5 : ℝ) * ((f0 w) * (f20 w))) + ((1 / 25 : ℝ) * ((f0 w) * (cut3 w)) + ((2 / 5 : ℝ) * ((f0 w) * (cut5 w)) + (9 / 25 : ℝ) * ((f1 w) * (cut5 w))))))) + (((((4 / 25 : ℝ) * ((f2 w) * (f8 w)) + (6 / 25 : ℝ) * ((f2 w) * (f9 w))) + ((1 / 25 : ℝ) * ((f2 w) * (cut5 w)) + (4 / 25 : ℝ) * ((f3 w) * (f9 w)))) + (((2 / 5 : ℝ) * ((f3 w) * (f16 w)) + (8 / 25 : ℝ) * ((f3 w) * (cut1 w))) + ((1 / 5 : ℝ) * ((f4 w) * (f4 w)) + ((2 / 5 : ℝ) * ((f4 w) * (f12 w)) + (18 / 25 : ℝ) * ((f4 w) * (cut1 w)))))) + ((((1 / 25 : ℝ) * ((f6 w) * (cut5 w)) + (1 / 25 : ℝ) * ((f7 w) * (cut5 w))) + ((19 / 25 : ℝ) * ((f8 w) * (f12 w)) + (3 / 5 : ℝ) * ((f8 w) * (f16 w)))) + (((9 / 25 : ℝ) * ((f8 w) * (f17 w)) + (1 / 5 : ℝ) * ((f8 w) * (f19 w))) + ((3 / 5 : ℝ) * ((f8 w) * (cut1 w)) + ((23 / 25 : ℝ) * ((f8 w) * (cut5 w)) + (6 / 25 : ℝ) * ((f9 w) * (f12 w)))))))) + ((((((16 / 25 : ℝ) * ((f9 w) * (f16 w)) + (13 / 25 : ℝ) * ((f9 w) * (f17 w))) + ((1 / 5 : ℝ) * ((f9 w) * (f20 w)) + (9 / 25 : ℝ) * ((f9 w) * (cut0 w)))) + (((16 / 25 : ℝ) * ((f9 w) * (cut1 w)) + (4 / 25 : ℝ) * ((f9 w) * (cut5 w))) + ((4 / 25 : ℝ) * ((f10 w) * (cut5 w)) + ((1 / 5 : ℝ) * ((f12 w) * (f12 w)) + (2 / 5 : ℝ) * ((f12 w) * (f17 w)))))) + ((((2 / 25 : ℝ) * ((f12 w) * (cut1 w)) + (7 / 25 : ℝ) * ((f16 w) * (f16 w))) + ((13 / 25 : ℝ) * ((f16 w) * (cut5 w)) + (8 / 25 : ℝ) * ((f17 w) * (f17 w)))) + (((1 / 25 : ℝ) * ((f19 w) * (cut1 w)) + (3 / 25 : ℝ) * ((cut0 w) * (cut1 w))) + ((9 / 25 : ℝ) * ((cut3 w) * (cut5 w)) + ((9 / 1600 : ℝ) * (w 0 * w 0) + (9 / 800 : ℝ) * (w 0 * w 1)))))) + (((((9 / 800 : ℝ) * (w 0 * w 2) + (9 / 800 : ℝ) * (w 0 * w 3)) + ((9 / 800 : ℝ) * (w 0 * w 4) + (9 / 800 : ℝ) * (w 0 * w 5))) + (((9 / 800 : ℝ) * (w 0 * w 6) + (9 / 800 : ℝ) * (w 0 * w 7)) + ((9 / 800 : ℝ) * (w 0 * w 8) + ((9 / 800 : ℝ) * (w 0 * w 9) + (9 / 800 : ℝ) * (w 0 * w 10))))) + ((((9 / 800 : ℝ) * (w 0 * w 11) + (9 / 800 : ℝ) * (w 0 * w 12)) + ((9 / 1600 : ℝ) * (w 1 * w 1) + (9 / 800 : ℝ) * (w 1 * w 2))) + (((9 / 800 : ℝ) * (w 1 * w 3) + (9 / 800 : ℝ) * (w 1 * w 4)) + ((9 / 800 : ℝ) * (w 1 * w 5) + ((9 / 800 : ℝ) * (w 1 * w 6) + (9 / 800 : ℝ) * (w 1 * w 7)))))))) + (((((((9 / 800 : ℝ) * (w 1 * w 8) + (9 / 800 : ℝ) * (w 1 * w 9)) + ((41 / 800 : ℝ) * (w 1 * w 10) + (9 / 800 : ℝ) * (w 1 * w 11))) + (((9 / 800 : ℝ) * (w 1 * w 12) + (9 / 1600 : ℝ) * (w 2 * w 2)) + ((9 / 800 : ℝ) * (w 2 * w 3) + (9 / 800 : ℝ) * (w 2 * w 4)))) + ((((9 / 800 : ℝ) * (w 2 * w 5) + (9 / 800 : ℝ) * (w 2 * w 6)) + ((9 / 800 : ℝ) * (w 2 * w 7) + (9 / 800 : ℝ) * (w 2 * w 8))) + (((9 / 800 : ℝ) * (w 2 * w 9) + (9 / 800 : ℝ) * (w 2 * w 10)) + ((9 / 800 : ℝ) * (w 2 * w 11) + ((9 / 800 : ℝ) * (w 2 * w 12) + (9 / 1600 : ℝ) * (w 3 * w 3)))))) + (((((9 / 800 : ℝ) * (w 3 * w 4) + (9 / 800 : ℝ) * (w 3 * w 5)) + ((9 / 800 : ℝ) * (w 3 * w 6) + (9 / 800 : ℝ) * (w 3 * w 7))) + (((9 / 800 : ℝ) * (w 3 * w 8) + (9 / 800 : ℝ) * (w 3 * w 9)) + ((9 / 800 : ℝ) * (w 3 * w 10) + ((9 / 800 : ℝ) * (w 3 * w 11) + (9 / 800 : ℝ) * (w 3 * w 12))))) + ((((9 / 1600 : ℝ) * (w 4 * w 4) + (9 / 800 : ℝ) * (w 4 * w 5)) + ((9 / 800 : ℝ) * (w 4 * w 6) + (9 / 800 : ℝ) * (w 4 * w 7))) + (((9 / 800 : ℝ) * (w 4 * w 8) + (9 / 800 : ℝ) * (w 4 * w 9)) + ((9 / 800 : ℝ) * (w 4 * w 10) + ((9 / 800 : ℝ) * (w 4 * w 11) + (9 / 800 : ℝ) * (w 4 * w 12))))))) + ((((((9 / 1600 : ℝ) * (w 5 * w 5) + (9 / 800 : ℝ) * (w 5 * w 6)) + ((9 / 800 : ℝ) * (w 5 * w 7) + (9 / 800 : ℝ) * (w 5 * w 8))) + (((9 / 800 : ℝ) * (w 5 * w 9) + (9 / 800 : ℝ) * (w 5 * w 10)) + ((9 / 800 : ℝ) * (w 5 * w 11) + ((9 / 800 : ℝ) * (w 5 * w 12) + (9 / 1600 : ℝ) * (w 6 * w 6))))) + ((((9 / 800 : ℝ) * (w 6 * w 7) + (9 / 800 : ℝ) * (w 6 * w 8)) + ((9 / 800 : ℝ) * (w 6 * w 9) + (9 / 800 : ℝ) * (w 6 * w 10))) + (((9 / 800 : ℝ) * (w 6 * w 11) + (9 / 800 : ℝ) * (w 6 * w 12)) + ((9 / 1600 : ℝ) * (w 7 * w 7) + ((9 / 800 : ℝ) * (w 7 * w 8) + (9 / 800 : ℝ) * (w 7 * w 9)))))) + (((((9 / 800 : ℝ) * (w 7 * w 10) + (9 / 800 : ℝ) * (w 7 * w 11)) + ((9 / 800 : ℝ) * (w 7 * w 12) + (9 / 1600 : ℝ) * (w 8 * w 8))) + (((9 / 800 : ℝ) * (w 8 * w 9) + (9 / 800 : ℝ) * (w 8 * w 10)) + ((9 / 800 : ℝ) * (w 8 * w 11) + ((9 / 800 : ℝ) * (w 8 * w 12) + (9 / 1600 : ℝ) * (w 9 * w 9))))) + ((((9 / 800 : ℝ) * (w 9 * w 10) + (9 / 800 : ℝ) * (w 9 * w 11)) + ((9 / 800 : ℝ) * (w 9 * w 12) + (9 / 1600 : ℝ) * (w 10 * w 10))) + (((9 / 800 : ℝ) * (w 10 * w 11) + (9 / 800 : ℝ) * (w 10 * w 12)) + ((9 / 1600 : ℝ) * (w 11 * w 11) + ((9 / 800 : ℝ) * (w 11 * w 12) + (9 / 1600 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h22)) (mul_nonneg (by norm_num) (mul_nonneg h1 h13))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h23)) (mul_nonneg (by norm_num) (mul_nonneg h1 h30)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h13)) (mul_nonneg (by norm_num) (mul_nonneg h7 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h13)) (mul_nonneg (by norm_num) (mul_nonneg h11 h35))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h25)) (mul_nonneg (by norm_num) (mul_nonneg h13 h28)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h29)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (mul_nonneg (by norm_num) (mul_nonneg h14 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h16 h22)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h29)) (mul_nonneg (by norm_num) (mul_nonneg h16 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (mul_nonneg (by norm_num) (mul_nonneg h17 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (mul_nonneg (by norm_num) (mul_nonneg h20 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h30)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h29)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (mul_nonneg (by norm_num) (mul_nonneg h8 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (mul_nonneg (by norm_num) (mul_nonneg h9 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, take002_0, take002_1, take002_2] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take002_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take002_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take002_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  linarith only [average, bad0, bad1, bad2]
#print axioms cell002
end E128Session82f0.QFull
