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

def take007_0 (w : W) : W := fun i => match i.val with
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

def take007_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 7)) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take007_2 (w : W) : W := fun i => match i.val with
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

def take007_3 (w : W) : W := fun i => match i.val with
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

def take007_4 (w : W) : W := fun i => match i.val with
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

theorem cell007 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ cut7 w)
    (h39 : 0 ≤ (-(cut8 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have cap0 : ∀ i, 0 ≤ take007_0 w i ∧ take007_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take007_0 w) = mass w / 2 := by
    norm_num [mass, take007_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 7)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut7 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 7)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut8 w)) + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have cap1 : ∀ i, 0 ≤ take007_1 w i ∧ take007_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take007_1 w) = mass w / 2 := by
    norm_num [mass, take007_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have hi2 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have cap2 : ∀ i, 0 ≤ take007_2 w i ∧ take007_2 w i ≤ w i := by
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
  have mass2 : mass (take007_2 w) = mass w / 2 := by
    norm_num [mass, take007_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut8 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have cap3 : ∀ i, 0 ≤ take007_3 w i ∧ take007_3 w i ≤ w i := by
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
  have mass3 : mass (take007_3 w) = mass w / 2 := by
    norm_num [mass, take007_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have hi4 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8] ; ring
  have cap4 : ∀ i, 0 ≤ take007_4 w i ∧ take007_4 w i ≤ w i := by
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
  have mass4 : mass (take007_4 w) = mass w / 2 := by
    norm_num [mass, take007_4] ; ring
  have square0 : 0 ≤ (683 / 1000000 : ℝ) * (((((5 * (w 0) + (8 * (w 1) + (-(w 2)))) + ((-8) * (w 3) + (5 * (w 4) + 2 * (w 5)))) + ((7 * (w 6) + (w 7 + (-5) * (w 8))) + ((-5) * (w 9) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (227 / 200000 : ℝ) * (((((w 0 + (w 1 + 2 * (w 2))) + (4 * (w 3) + ((-4) * (w 4) + 6 * (w 5)))) + ((3 * (w 6) + ((-6) * (w 8) + (-4) * (w 9))) + ((-5) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (119 / 62500 : ℝ) * (((((2 * (w 0) + (w 1 + (-2) * (w 2))) + ((-8) * (w 3) + (3 * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + (4 * (w 7) + (-5) * (w 8))) + ((3 * (w 9) + 4 * (w 10)) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (59 / 250000 : ℝ) * (((((w 0 + ((-3) * (w 1) + w 2)) + (5 * (w 3) + ((-4) * (w 4) + (-(w 5))))) + (((-7) * (w 6) + ((-2) * (w 7) + 8 * (w 8))) + ((-5) * (w 10) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (61 / 500000 : ℝ) * (((((w 0 + (-3) * (w 2)) + (4 * (w 4) + (-(w 7)))) + ((2 * (w 8) + (-4) * (w 9)) + (3 * (w 11) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (1473 / 500000 : ℝ) * (((((w 0 + (w 1 + (-(w 2)))) + ((-(w 3)) + (2 * (w 4) + 4 * (w 5)))) + ((4 * (w 6) + (w 7 + (-4) * (w 8))) + ((-(w 9)) + ((-(w 10)) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (1511 / 1000000 : ℝ) * (((((w 0 + (w 1 + (-3) * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + (-(w 5))))) + ((w 6 + (w 7 + w 8)) + (((-6) * (w 9) + 6 * (w 10)) + (3 * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((6257 / 200000 : ℝ) * (energy (take007_0 w)) + (3817 / 500000 : ℝ) * (energy (take007_1 w))) + ((248437 / 1000000 : ℝ) * (energy (take007_2 w)) + ((578689 / 1000000 : ℝ) * (energy (take007_3 w)) + (26791 / 200000 : ℝ) * (energy (take007_4 w))))) := by
    calc
      0 ≤ ((((((((4411 / 500000 : ℝ) * ((w 1) * (f1 w)) + (901 / 500000 : ℝ) * ((w 1) * (f3 w))) + ((9073 / 500000 : ℝ) * ((w 1) * (f9 w)) + ((1563 / 500000 : ℝ) * ((w 1) * (f13 w)) + (8979 / 1000000 : ℝ) * ((w 1) * (cut0 w))))) + (((8639 / 200000 : ℝ) * ((w 3) * (f1 w)) + ((19317 / 250000 : ℝ) * ((w 3) * (f2 w)) + (579411 / 1000000 : ℝ) * ((w 3) * (f8 w)))) + ((6353 / 1000000 : ℝ) * ((w 3) * (f19 w)) + ((31577 / 1000000 : ℝ) * ((w 3) * ((-(cut8 w)))) + (727 / 250000 : ℝ) * ((w 4) * (cut7 w)))))) + ((((28313 / 100000 : ℝ) * ((w 6) * (f1 w)) + (14073 / 500000 : ℝ) * ((w 6) * (cut0 w))) + ((136071 / 1000000 : ℝ) * ((w 7) * (f16 w)) + ((1653 / 40000 : ℝ) * ((w 12) * (f6 w)) + (163569 / 250000 : ℝ) * ((w 12) * (cut1 w))))) + (((1613 / 62500 : ℝ) * ((f0 w) * (f2 w)) + ((56711 / 500000 : ℝ) * ((f0 w) * (f3 w)) + (189111 / 1000000 : ℝ) * ((f0 w) * (f6 w)))) + ((732177 / 1000000 : ℝ) * ((f0 w) * (f16 w)) + ((1059 / 100000 : ℝ) * ((f0 w) * (f20 w)) + (62377 / 250000 : ℝ) * ((f0 w) * (cut0 w))))))) + (((((44487 / 250000 : ℝ) * ((f0 w) * (cut1 w)) + (246703 / 500000 : ℝ) * ((f0 w) * (cut7 w))) + ((22043 / 1000000 : ℝ) * ((f0 w) * ((-(cut8 w)))) + ((78583 / 250000 : ℝ) * ((f1 w) * (f12 w)) + (94031 / 500000 : ℝ) * ((f1 w) * (f16 w))))) + (((4257 / 500000 : ℝ) * ((f1 w) * (f20 w)) + ((321413 / 1000000 : ℝ) * ((f1 w) * (cut1 w)) + (1699 / 31250 : ℝ) * ((f1 w) * (cut7 w)))) + ((44839 / 500000 : ℝ) * ((f2 w) * (f3 w)) + ((241 / 125000 : ℝ) * ((f2 w) * (f6 w)) + (6377 / 62500 : ℝ) * ((f2 w) * (f16 w)))))) + ((((3553 / 200000 : ℝ) * ((f2 w) * (f19 w)) + (18549 / 500000 : ℝ) * ((f2 w) * (f20 w))) + ((64171 / 1000000 : ℝ) * ((f2 w) * (cut1 w)) + ((95497 / 1000000 : ℝ) * ((f3 w) * (f3 w)) + (31029 / 250000 : ℝ) * ((f3 w) * (f5 w))))) + (((6499 / 1000000 : ℝ) * ((f3 w) * (f8 w)) + ((15289 / 250000 : ℝ) * ((f3 w) * (f10 w)) + (84561 / 1000000 : ℝ) * ((f3 w) * (f20 w)))) + ((28193 / 125000 : ℝ) * ((f3 w) * (cut7 w)) + ((16799 / 500000 : ℝ) * ((f4 w) * (f6 w)) + (8509 / 250000 : ℝ) * ((f4 w) * (f12 w)))))))) + ((((((34119 / 1000000 : ℝ) * ((f5 w) * (f19 w)) + (34227 / 250000 : ℝ) * ((f5 w) * (cut1 w))) + ((12171 / 500000 : ℝ) * ((f6 w) * (f8 w)) + ((31621 / 500000 : ℝ) * ((f6 w) * (f9 w)) + (299 / 6250 : ℝ) * ((f6 w) * (f17 w))))) + (((22749 / 200000 : ℝ) * ((f6 w) * (f18 w)) + ((70079 / 1000000 : ℝ) * ((f6 w) * (f19 w)) + (20107 / 62500 : ℝ) * ((f7 w) * (f16 w)))) + ((436063 / 1000000 : ℝ) * ((f7 w) * (cut7 w)) + ((72277 / 250000 : ℝ) * ((f8 w) * (f12 w)) + (2101 / 12500 : ℝ) * ((f8 w) * (f16 w)))))) + ((((263183 / 1000000 : ℝ) * ((f8 w) * (cut1 w)) + (27017 / 500000 : ℝ) * ((f8 w) * (cut7 w))) + ((6807 / 200000 : ℝ) * ((f9 w) * (f12 w)) + ((594487 / 1000000 : ℝ) * ((f9 w) * (f16 w)) + (27269 / 200000 : ℝ) * ((f9 w) * (f18 w))))) + (((5361 / 200000 : ℝ) * ((f9 w) * (f20 w)) + ((91007 / 1000000 : ℝ) * ((f9 w) * (cut0 w)) + (16129 / 200000 : ℝ) * ((f9 w) * (cut1 w)))) + ((797877 / 1000000 : ℝ) * ((f9 w) * (cut7 w)) + ((62219 / 100000 : ℝ) * ((f9 w) * ((-(cut8 w)))) + (57207 / 500000 : ℝ) * ((f10 w) * (f16 w))))))) + (((((52343 / 1000000 : ℝ) * ((f10 w) * (cut0 w)) + (53191 / 500000 : ℝ) * ((f10 w) * (cut1 w))) + ((166573 / 1000000 : ℝ) * ((f10 w) * (cut7 w)) + ((23763 / 1000000 : ℝ) * ((f12 w) * (f17 w)) + (12717 / 125000 : ℝ) * ((f12 w) * (f19 w))))) + (((36897 / 1000000 : ℝ) * ((f12 w) * ((-(cut3 w)))) + ((12919 / 1000000 : ℝ) * ((f13 w) * (f19 w)) + (121 / 31250 : ℝ) * ((f16 w) * (f16 w)))) + ((111999 / 1000000 : ℝ) * ((f16 w) * ((-(cut3 w)))) + ((10649 / 500000 : ℝ) * ((f17 w) * (cut0 w)) + (97349 / 1000000 : ℝ) * ((f18 w) * (f19 w)))))) + ((((41 / 1250 : ℝ) * ((f18 w) * (cut1 w)) + (2401 / 500000 : ℝ) * ((f19 w) * (cut0 w))) + ((683 / 1000000 : ℝ) * (((((5 * (w 0) + (8 * (w 1) + (-(w 2)))) + ((-8) * (w 3) + (5 * (w 4) + 2 * (w 5)))) + ((7 * (w 6) + (w 7 + (-5) * (w 8))) + ((-5) * (w 9) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) + ((227 / 200000 : ℝ) * (((((w 0 + (w 1 + 2 * (w 2))) + (4 * (w 3) + ((-4) * (w 4) + 6 * (w 5)))) + ((3 * (w 6) + ((-6) * (w 8) + (-4) * (w 9))) + ((-5) * (w 10) + ((-(w 11)) + 2 * (w 12)))))) ^ 2) + (119 / 62500 : ℝ) * (((((2 * (w 0) + (w 1 + (-2) * (w 2))) + ((-8) * (w 3) + (3 * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + (4 * (w 7) + (-5) * (w 8))) + ((3 * (w 9) + 4 * (w 10)) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2)))) + (((59 / 250000 : ℝ) * (((((w 0 + ((-3) * (w 1) + w 2)) + (5 * (w 3) + ((-4) * (w 4) + (-(w 5))))) + (((-7) * (w 6) + ((-2) * (w 7) + 8 * (w 8))) + ((-5) * (w 10) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) + ((61 / 500000 : ℝ) * (((((w 0 + (-3) * (w 2)) + (4 * (w 4) + (-(w 7)))) + ((2 * (w 8) + (-4) * (w 9)) + (3 * (w 11) + (-(w 12)))))) ^ 2) + (1473 / 500000 : ℝ) * (((((w 0 + (w 1 + (-(w 2)))) + ((-(w 3)) + (2 * (w 4) + 4 * (w 5)))) + ((4 * (w 6) + (w 7 + (-4) * (w 8))) + ((-(w 9)) + ((-(w 10)) + (-2) * (w 11)))))) ^ 2))) + ((1511 / 1000000 : ℝ) * (((((w 0 + (w 1 + (-3) * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + (-(w 5))))) + ((w 6 + (w 7 + w 8)) + (((-6) * (w 9) + 6 * (w 10)) + (3 * (w 11) + (-5) * (w 12)))))) ^ 2) + ((401 / 16000000 : ℝ) * (w 0 * w 0) + (393 / 8000000 : ℝ) * (w 0 * w 1)))))))) + (((((((209 / 4000000 : ℝ) * (w 0 * w 2) + (91 / 1600000 : ℝ) * (w 0 * w 3)) + ((79 / 1600000 : ℝ) * (w 0 * w 4) + ((57 / 1000000 : ℝ) * (w 0 * w 5) + (13 / 250000 : ℝ) * (w 0 * w 6)))) + (((53 / 1000000 : ℝ) * (w 0 * w 7) + ((381 / 8000000 : ℝ) * (w 0 * w 8) + (403 / 8000000 : ℝ) * (w 0 * w 9))) + ((379 / 8000000 : ℝ) * (w 0 * w 10) + ((421 / 8000000 : ℝ) * (w 0 * w 11) + (83 / 1600000 : ℝ) * (w 0 * w 12))))) + ((((369 / 16000000 : ℝ) * (w 1 * w 1) + (213 / 4000000 : ℝ) * (w 1 * w 2)) + ((99 / 1600000 : ℝ) * (w 1 * w 3) + ((371 / 8000000 : ℝ) * (w 1 * w 4) + (7 / 125000 : ℝ) * (w 1 * w 5)))) + (((3 / 62500 : ℝ) * (w 1 * w 6) + ((13 / 250000 : ℝ) * (w 1 * w 7) + (413 / 8000000 : ℝ) * (w 1 * w 8))) + ((419 / 8000000 : ℝ) * (w 1 * w 9) + ((363 / 8000000 : ℝ) * (w 1 * w 10) + (413 / 8000000 : ℝ) * (w 1 * w 11)))))) + (((((447 / 8000000 : ℝ) * (w 1 * w 12) + (87 / 3200000 : ℝ) * (w 2 * w 2)) + ((27 / 500000 : ℝ) * (w 2 * w 3) + ((19 / 400000 : ℝ) * (w 2 * w 4) + (433 / 8000000 : ℝ) * (w 2 * w 5)))) + (((17 / 320000 : ℝ) * (w 2 * w 6) + ((417 / 8000000 : ℝ) * (w 2 * w 7) + (183 / 4000000 : ℝ) * (w 2 * w 8))) + ((99 / 2000000 : ℝ) * (w 2 * w 9) + ((101 / 2000000 : ℝ) * (w 2 * w 10) + (199 / 4000000 : ℝ) * (w 2 * w 11))))) + ((((7 / 125000 : ℝ) * (w 2 * w 12) + (333 / 16000000 : ℝ) * (w 3 * w 3)) + ((417 / 8000000 : ℝ) * (w 3 * w 4) + ((259 / 4000000 : ℝ) * (w 3 * w 5) + (279 / 4000000 : ℝ) * (w 3 * w 6)))) + (((231 / 4000000 : ℝ) * (w 3 * w 7) + ((219 / 8000000 : ℝ) * (w 3 * w 8) + (361 / 8000000 : ℝ) * (w 3 * w 9))) + ((417 / 8000000 : ℝ) * (w 3 * w 10) + ((331 / 8000000 : ℝ) * (w 3 * w 11) + (89 / 1600000 : ℝ) * (w 3 * w 12))))))) + ((((((453 / 16000000 : ℝ) * (w 4 * w 4) + (181 / 4000000 : ℝ) * (w 4 * w 5)) + ((181 / 4000000 : ℝ) * (w 4 * w 6) + ((197 / 4000000 : ℝ) * (w 4 * w 7) + (519 / 8000000 : ℝ) * (w 4 * w 8)))) + (((89 / 1600000 : ℝ) * (w 4 * w 9) + ((437 / 8000000 : ℝ) * (w 4 * w 10) + (431 / 8000000 : ℝ) * (w 4 * w 11))) + ((409 / 8000000 : ℝ) * (w 4 * w 12) + ((131 / 3200000 : ℝ) * (w 5 * w 5) + (567 / 8000000 : ℝ) * (w 5 * w 6))))) + ((((423 / 8000000 : ℝ) * (w 5 * w 7) + (49 / 2000000 : ℝ) * (w 5 * w 8)) + ((29 / 800000 : ℝ) * (w 5 * w 9) + ((1 / 32000 : ℝ) * (w 5 * w 10) + (89 / 2000000 : ℝ) * (w 5 * w 11)))) + (((231 / 4000000 : ℝ) * (w 5 * w 12) + ((447 / 16000000 : ℝ) * (w 6 * w 6) + (399 / 8000000 : ℝ) * (w 6 * w 7))) + ((87 / 2000000 : ℝ) * (w 6 * w 8) + ((173 / 4000000 : ℝ) * (w 6 * w 9) + (133 / 4000000 : ℝ) * (w 6 * w 10)))))) + (((((97 / 2000000 : ℝ) * (w 6 * w 11) + (231 / 4000000 : ℝ) * (w 6 * w 12)) + ((383 / 16000000 : ℝ) * (w 7 * w 7) + ((109 / 2000000 : ℝ) * (w 7 * w 8) + (193 / 4000000 : ℝ) * (w 7 * w 9)))) + (((37 / 800000 : ℝ) * (w 7 * w 10) + ((107 / 2000000 : ℝ) * (w 7 * w 11) + (203 / 4000000 : ℝ) * (w 7 * w 12))) + ((553 / 16000000 : ℝ) * (w 8 * w 8) + ((543 / 8000000 : ℝ) * (w 8 * w 9) + (623 / 8000000 : ℝ) * (w 8 * w 10))))) + ((((457 / 8000000 : ℝ) * (w 8 * w 11) + ((63 / 1600000 : ℝ) * (w 8 * w 12) + (453 / 16000000 : ℝ) * (w 9 * w 9))) + ((477 / 8000000 : ℝ) * (w 9 * w 10) + ((91 / 1600000 : ℝ) * (w 9 * w 11) + (361 / 8000000 : ℝ) * (w 9 * w 12)))) + (((469 / 16000000 : ℝ) * (w 10 * w 10) + ((471 / 8000000 : ℝ) * (w 10 * w 11) + (77 / 1600000 : ℝ) * (w 10 * w 12))) + ((393 / 16000000 : ℝ) * (w 11 * w 11) + ((411 / 8000000 : ℝ) * (w 11 * w 12) + (413 / 16000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h14)) (mul_nonneg (by norm_num) (mul_nonneg h1 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (mul_nonneg (by norm_num) (mul_nonneg h1 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h15)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h39)) (mul_nonneg (by norm_num) (mul_nonneg h4 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h19)) (mul_nonneg (by norm_num) (mul_nonneg h12 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h16)) (mul_nonneg (by norm_num) (mul_nonneg h13 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h35)) (mul_nonneg (by norm_num) (mul_nonneg h13 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h25)) (mul_nonneg (by norm_num) (mul_nonneg h14 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h14 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h16)) (mul_nonneg (by norm_num) (mul_nonneg h16 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h29)) (mul_nonneg (by norm_num) (mul_nonneg h22 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h29))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h32)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h34))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg square4 square5)) (add_nonneg square6 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (mul_nonneg (by norm_num) (mul_nonneg h8 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, take007_0, take007_1, take007_2, take007_3, take007_4] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take007_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take007_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take007_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take007_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take007_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4]
#print axioms cell007
end E128Session82f0.QFull
