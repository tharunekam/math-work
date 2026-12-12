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

def take086_0 (w : W) : W := fun i => match i.val with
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

def take086_1 (w : W) : W := fun i => match i.val with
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

def take086_2 (w : W) : W := fun i => match i.val with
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

def take086_3 (w : W) : W := fun i => match i.val with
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

def take086_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | _ => w 12

def take086_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell086 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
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
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ cut85 w)
    (_h39 : 0 ≤ (-(cut86 w)))
    (h40 : 0 ≤ (-(cut87 w))) : Good w := by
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
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut87 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap0 : ∀ i, 0 ≤ take086_0 w i ∧ take086_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take086_0 w) = mass w / 2 := by
    norm_num [mass, take086_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap1 : ∀ i, 0 ≤ take086_1 w i ∧ take086_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take086_1 w) = mass w / 2 := by
    norm_num [mass, take086_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi2 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap2 : ∀ i, 0 ≤ take086_2 w i ∧ take086_2 w i ≤ w i := by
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
  have mass2 : mass (take086_2 w) = mass w / 2 := by
    norm_num [mass, take086_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut87 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap3 : ∀ i, 0 ≤ take086_3 w i ∧ take086_3 w i ≤ w i := by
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
  have mass3 : mass (take086_3 w) = mass w / 2 := by
    norm_num [mass, take086_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut87 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + f2 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap4 : ∀ i, 0 ≤ take086_4 w i ∧ take086_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take086_4 w) = mass w / 2 := by
    norm_num [mass, take086_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut85 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87] ; ring
  have cap5 : ∀ i, 0 ≤ take086_5 w i ∧ take086_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take086_5 w) = mass w / 2 := by
    norm_num [mass, take086_5] ; ring
  have square0 : 0 ≤ (2283 / 5000000 : ℝ) * (((((2 * (w 0) + ((-5) * (w 1) + 2 * (w 2))) + (2 * (w 3) + ((-3) * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-8) * (w 8) + 2 * (w 9))) + ((-2) * (w 10) + ((-(w 11)) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (103 / 1250000 : ℝ) * (((((4 * (w 1) + (-5) * (w 2)) + ((-(w 3)) + (2 * (w 5) + (-4) * (w 6)))) + (((-4) * (w 7) + (3 * (w 8) + 8 * (w 9))) + (w 10 + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (673 / 5000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-5) * (w 2) + ((-(w 3)) + (-(w 4))))) + (((-(w 5)) + (8 * (w 7) + 3 * (w 8))) + ((-3) * (w 9) + (2 * (w 10) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (2889 / 5000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-(w 2)))) + (w 3 + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (4 * (w 7) + w 8)) + ((-(w 9)) + ((-(w 10)) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (17647 / 10000000 : ℝ) * (((((w 0 + (w 1 + (-6) * (w 2))) + ((-5) * (w 3) + (8 * (w 4) + 2 * (w 5)))) + (((-2) * (w 7) + (w 8 + 3 * (w 9))) + (3 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (607 / 625000 : ℝ) * (((((3 * (w 0) + (-(w 4))) + ((-2) * (w 5) + ((-(w 6)) + 6 * (w 7)))) + ((4 * (w 8) + (-5) * (w 9)) + (2 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (1661 / 10000000 : ℝ) * (((((4 * (w 0) + (-(w 2))) + ((-(w 4)) + ((-3) * (w 5) + (-2) * (w 6)))) + ((8 * (w 7) + (5 * (w 8) + (-6) * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (52047 / 10000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-3) * (w 3) + 2 * (w 4))) + (((-(w 8)) + w 9) + (2 * (w 10) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (1361 / 5000000 : ℝ) * (((((w 0 + (4 * (w 1) + (-5) * (w 2))) + ((-5) * (w 3) + ((-2) * (w 4) + w 6))) + ((w 7 + ((-2) * (w 8) + 8 * (w 9))) + ((-(w 10)) + (2 * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (311511 / 10000000 : ℝ) * ((((w 1 + ((-(w 2)) + (-(w 3)))) + (((-(w 8)) + 2 * (w 9)) + (w 11 + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (1411 / 10000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + (-4) * (w 2))) + ((-7) * (w 3) + (8 * (w 4) + 3 * (w 5)))) + ((3 * (w 6) + (4 * (w 7) + (-5) * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (829 / 5000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 3 * (w 2))) + ((-6) * (w 3) + (w 4 + (-(w 5))))) + (((-2) * (w 6) + (6 * (w 7) + 6 * (w 8))) + (((-8) * (w 9) + 2 * (w 10)) + (2 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (277 / 5000000 : ℝ) * (((((w 0 + ((-(w 1)) + 3 * (w 2))) + ((-4) * (w 3) + (w 4 + (-(w 5))))) + (((-(w 6)) + (5 * (w 7) + 4 * (w 8))) + (((-6) * (w 9) + 2 * (w 10)) + (w 11 + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (409 / 500000 : ℝ) * (((((w 0 + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (6 * (w 4) + w 6))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + (3 * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (3641 / 10000000 : ℝ) * (((((2 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + (4 * (w 4) + 4 * (w 6)))) + ((3 * (w 7) + ((-4) * (w 8) + (-4) * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (11053 / 5000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + (2 * (w 4) + 2 * (w 6)))) + ((w 7 + (-2) * (w 8)) + ((-2) * (w 9) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (1627 / 10000000 : ℝ) * (((((w 0 + 2 * (w 2)) + ((-8) * (w 4) + ((-4) * (w 5) + 4 * (w 6)))) + ((5 * (w 7) + (w 8 + w 9)) + ((-(w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((416157 / 5000000 : ℝ) * (energy (take086_0 w)) + ((457817 / 1250000 : ℝ) * (energy (take086_1 w)) + (84003 / 1000000 : ℝ) * (energy (take086_2 w)))) + ((373683 / 2000000 : ℝ) * (energy (take086_3 w)) + ((31677 / 1000000 : ℝ) * (energy (take086_4 w)) + (495987 / 2000000 : ℝ) * (energy (take086_5 w))))) := by
    calc
      0 ≤ ((((((((736509 / 10000000 : ℝ) * ((w 0) * ((-(cut0 w)))) + (1133833 / 10000000 : ℝ) * ((w 3) * (f1 w))) + ((14999 / 400000 : ℝ) * ((w 3) * (f5 w)) + ((3478817 / 10000000 : ℝ) * ((w 3) * (f8 w)) + (7599 / 78125 : ℝ) * ((w 4) * (f2 w))))) + (((1392529 / 2500000 : ℝ) * ((w 9) * (f2 w)) + ((550209 / 10000000 : ℝ) * ((w 10) * (f1 w)) + (40151 / 5000000 : ℝ) * ((w 10) * (f3 w)))) + ((155101 / 5000000 : ℝ) * ((w 10) * ((-(cut0 w)))) + ((1336799 / 5000000 : ℝ) * ((w 12) * (f19 w)) + (8293 / 78125 : ℝ) * ((f0 w) * (f2 w)))))) + ((((29449 / 1250000 : ℝ) * ((f0 w) * (f7 w)) + (143697 / 2000000 : ℝ) * ((f0 w) * (f14 w))) + ((900083 / 10000000 : ℝ) * ((f0 w) * (f19 w)) + ((405219 / 10000000 : ℝ) * ((f0 w) * (f20 w)) + (485353 / 5000000 : ℝ) * ((f0 w) * (cut85 w))))) + (((22299 / 2000000 : ℝ) * ((f1 w) * (f6 w)) + ((942461 / 10000000 : ℝ) * ((f1 w) * (f14 w)) + (911677 / 10000000 : ℝ) * ((f1 w) * (f20 w)))) + ((1314661 / 10000000 : ℝ) * ((f2 w) * (f3 w)) + ((8987 / 80000 : ℝ) * ((f2 w) * (f5 w)) + (1035829 / 10000000 : ℝ) * ((f2 w) * (f6 w))))))) + (((((194033 / 1000000 : ℝ) * ((f2 w) * (f8 w)) + (19531 / 62500 : ℝ) * ((f2 w) * (f10 w))) + ((181329 / 2000000 : ℝ) * ((f2 w) * (f18 w)) + ((821227 / 2500000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (169493 / 1000000 : ℝ) * ((f2 w) * (cut84 w))))) + (((1494887 / 2500000 : ℝ) * ((f2 w) * (cut85 w)) + ((323251 / 10000000 : ℝ) * ((f3 w) * (f6 w)) + (71059 / 10000000 : ℝ) * ((f3 w) * (f9 w)))) + ((1682383 / 10000000 : ℝ) * ((f3 w) * (f19 w)) + ((751989 / 10000000 : ℝ) * ((f3 w) * ((-(cut45 w)))) + (1250719 / 10000000 : ℝ) * ((f5 w) * (f6 w)))))) + ((((61839 / 2500000 : ℝ) * ((f5 w) * (f9 w)) + (738407 / 10000000 : ℝ) * ((f5 w) * (f19 w))) + ((11971 / 10000000 : ℝ) * ((f5 w) * (cut85 w)) + ((535597 / 10000000 : ℝ) * ((f6 w) * (f19 w)) + (783769 / 5000000 : ℝ) * ((f7 w) * (f7 w))))) + (((572567 / 2500000 : ℝ) * ((f7 w) * (f19 w)) + ((1140421 / 2000000 : ℝ) * ((f7 w) * (cut85 w)) + (68921 / 5000000 : ℝ) * ((f8 w) * ((-(cut45 w)))))) + ((918541 / 5000000 : ℝ) * ((f8 w) * (cut85 w)) + ((69173 / 10000000 : ℝ) * ((f9 w) * (f12 w)) + (111907 / 2000000 : ℝ) * ((f9 w) * (f14 w)))))))) + ((((((1083539 / 10000000 : ℝ) * ((f9 w) * (f19 w)) + (77031 / 10000000 : ℝ) * ((f9 w) * (f20 w))) + ((7247 / 80000 : ℝ) * ((f9 w) * ((-(cut45 w)))) + ((530709 / 2500000 : ℝ) * ((f9 w) * ((-(cut87 w)))) + (1442583 / 10000000 : ℝ) * ((f10 w) * (f19 w))))) + (((131877 / 500000 : ℝ) * ((f10 w) * (cut85 w)) + ((82639 / 2000000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (5617 / 2500000 : ℝ) * ((f14 w) * ((-(cut76 w)))))) + ((582723 / 10000000 : ℝ) * ((f15 w) * ((-(cut0 w)))) + ((42193 / 2000000 : ℝ) * ((f15 w) * (cut85 w)) + (2093 / 80000 : ℝ) * ((f16 w) * (f19 w)))))) + ((((294217 / 5000000 : ℝ) * ((f16 w) * ((-(cut45 w)))) + (14001 / 2000000 : ℝ) * ((f18 w) * (f18 w))) + ((262309 / 5000000 : ℝ) * ((f18 w) * ((-(cut0 w)))) + ((1144741 / 10000000 : ℝ) * ((f18 w) * ((-(cut45 w)))) + (2029333 / 10000000 : ℝ) * ((f19 w) * ((-(cut45 w))))))) + (((830523 / 2500000 : ℝ) * ((f19 w) * (cut85 w)) + ((4469 / 2500000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + (81673 / 1000000 : ℝ) * (((-(cut0 w))) * (cut85 w)))) + ((279841 / 10000000 : ℝ) * (((-(cut0 w))) * ((-(cut87 w)))) + ((489 / 80000 : ℝ) * (((-(cut45 w))) * ((-(cut76 w)))) + (70131 / 2000000 : ℝ) * (((-(cut45 w))) * ((-(cut87 w))))))))) + (((((188569 / 5000000 : ℝ) * ((cut84 w) * (cut85 w)) + (199851 / 2500000 : ℝ) * ((cut85 w) * (cut85 w))) + ((2283 / 5000000 : ℝ) * (((((2 * (w 0) + ((-5) * (w 1) + 2 * (w 2))) + (2 * (w 3) + ((-3) * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-8) * (w 8) + 2 * (w 9))) + ((-2) * (w 10) + ((-(w 11)) + 8 * (w 12)))))) ^ 2) + ((103 / 1250000 : ℝ) * (((((4 * (w 1) + (-5) * (w 2)) + ((-(w 3)) + (2 * (w 5) + (-4) * (w 6)))) + (((-4) * (w 7) + (3 * (w 8) + 8 * (w 9))) + (w 10 + (w 11 + (-3) * (w 12)))))) ^ 2) + (673 / 5000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-5) * (w 2) + ((-(w 3)) + (-(w 4))))) + (((-(w 5)) + (8 * (w 7) + 3 * (w 8))) + ((-3) * (w 9) + (2 * (w 10) + (-4) * (w 12)))))) ^ 2)))) + (((2889 / 5000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + (-(w 2)))) + (w 3 + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (4 * (w 7) + w 8)) + ((-(w 9)) + ((-(w 10)) + (-2) * (w 12)))))) ^ 2) + ((17647 / 10000000 : ℝ) * (((((w 0 + (w 1 + (-6) * (w 2))) + ((-5) * (w 3) + (8 * (w 4) + 2 * (w 5)))) + (((-2) * (w 7) + (w 8 + 3 * (w 9))) + (3 * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) + (607 / 625000 : ℝ) * (((((3 * (w 0) + (-(w 4))) + ((-2) * (w 5) + ((-(w 6)) + 6 * (w 7)))) + ((4 * (w 8) + (-5) * (w 9)) + (2 * (w 10) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2))) + ((1661 / 10000000 : ℝ) * (((((4 * (w 0) + (-(w 2))) + ((-(w 4)) + ((-3) * (w 5) + (-2) * (w 6)))) + ((8 * (w 7) + (5 * (w 8) + (-6) * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-6) * (w 12)))))) ^ 2) + ((52047 / 10000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-3) * (w 3) + 2 * (w 4))) + (((-(w 8)) + w 9) + (2 * (w 10) + (-(w 12)))))) ^ 2) + (1361 / 5000000 : ℝ) * (((((w 0 + (4 * (w 1) + (-5) * (w 2))) + ((-5) * (w 3) + ((-2) * (w 4) + w 6))) + ((w 7 + ((-2) * (w 8) + 8 * (w 9))) + ((-(w 10)) + (2 * (w 11) + (-4) * (w 12)))))) ^ 2))))) + ((((311511 / 10000000 : ℝ) * ((((w 1 + ((-(w 2)) + (-(w 3)))) + (((-(w 8)) + 2 * (w 9)) + (w 11 + (-(w 12)))))) ^ 2) + (1411 / 10000000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + (-4) * (w 2))) + ((-7) * (w 3) + (8 * (w 4) + 3 * (w 5)))) + ((3 * (w 6) + (4 * (w 7) + (-5) * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + (-2) * (w 12)))))) ^ 2)) + ((829 / 5000000 : ℝ) * (((((2 * (w 0) + ((-(w 1)) + 3 * (w 2))) + ((-6) * (w 3) + (w 4 + (-(w 5))))) + (((-2) * (w 6) + (6 * (w 7) + 6 * (w 8))) + (((-8) * (w 9) + 2 * (w 10)) + (2 * (w 11) + (-8) * (w 12)))))) ^ 2) + ((277 / 5000000 : ℝ) * (((((w 0 + ((-(w 1)) + 3 * (w 2))) + ((-4) * (w 3) + (w 4 + (-(w 5))))) + (((-(w 6)) + (5 * (w 7) + 4 * (w 8))) + (((-6) * (w 9) + 2 * (w 10)) + (w 11 + (-6) * (w 12)))))) ^ 2) + (409 / 500000 : ℝ) * (((((w 0 + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (6 * (w 4) + w 6))) + (((-3) * (w 7) + ((-2) * (w 8) + (-(w 9)))) + (3 * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2)))) + (((3641 / 10000000 : ℝ) * (((((2 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + (4 * (w 4) + 4 * (w 6)))) + ((3 * (w 7) + ((-4) * (w 8) + (-4) * (w 9))) + ((-(w 10)) + ((-2) * (w 11) + w 12))))) ^ 2) + ((11053 / 5000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + (2 * (w 4) + 2 * (w 6)))) + ((w 7 + (-2) * (w 8)) + ((-2) * (w 9) + ((-(w 11)) + w 12))))) ^ 2) + (1627 / 10000000 : ℝ) * (((((w 0 + 2 * (w 2)) + ((-8) * (w 4) + ((-4) * (w 5) + 4 * (w 6)))) + ((5 * (w 7) + (w 8 + w 9)) + ((-(w 10)) + ((-(w 11)) + (-(w 12))))))) ^ 2))) + ((4799 / 320000000 : ℝ) * (w 0 * w 0) + ((4849 / 160000000 : ℝ) * (w 0 * w 1) + (5439 / 160000000 : ℝ) * (w 0 * w 2)))))))) + (((((((5339 / 160000000 : ℝ) * (w 0 * w 3) + (183 / 6400000 : ℝ) * (w 0 * w 4)) + ((4673 / 160000000 : ℝ) * (w 0 * w 5) + ((4761 / 160000000 : ℝ) * (w 0 * w 6) + (4809 / 160000000 : ℝ) * (w 0 * w 7)))) + (((5029 / 160000000 : ℝ) * (w 0 * w 8) + ((4911 / 160000000 : ℝ) * (w 0 * w 9) + (4853 / 160000000 : ℝ) * (w 0 * w 10))) + ((1033 / 32000000 : ℝ) * (w 0 * w 11) + ((4929 / 160000000 : ℝ) * (w 0 * w 12) + (187 / 12800000 : ℝ) * (w 1 * w 1))))) + ((((5329 / 160000000 : ℝ) * (w 1 * w 2) + (5293 / 160000000 : ℝ) * (w 1 * w 3)) + ((4753 / 160000000 : ℝ) * (w 1 * w 4) + ((4867 / 160000000 : ℝ) * (w 1 * w 5) + (5067 / 160000000 : ℝ) * (w 1 * w 6)))) + (((4811 / 160000000 : ℝ) * (w 1 * w 7) + ((4759 / 160000000 : ℝ) * (w 1 * w 8) + (4657 / 160000000 : ℝ) * (w 1 * w 9))) + ((191 / 6400000 : ℝ) * (w 1 * w 10) + ((4847 / 160000000 : ℝ) * (w 1 * w 11) + (5459 / 160000000 : ℝ) * (w 1 * w 12)))))) + (((((3999 / 320000000 : ℝ) * (w 2 * w 2) + (783 / 32000000 : ℝ) * (w 2 * w 3)) + ((5519 / 160000000 : ℝ) * (w 2 * w 4) + ((5089 / 160000000 : ℝ) * (w 2 * w 5) + (5017 / 160000000 : ℝ) * (w 2 * w 6)))) + (((5753 / 160000000 : ℝ) * (w 2 * w 7) + ((5301 / 160000000 : ℝ) * (w 2 * w 8) + (4959 / 160000000 : ℝ) * (w 2 * w 9))) + ((5333 / 160000000 : ℝ) * (w 2 * w 10) + ((4717 / 160000000 : ℝ) * (w 2 * w 11) + (3953 / 160000000 : ℝ) * (w 2 * w 12))))) + ((((4183 / 320000000 : ℝ) * (w 3 * w 3) + (5563 / 160000000 : ℝ) * (w 3 * w 4)) + ((213 / 6400000 : ℝ) * (w 3 * w 5) + ((1041 / 32000000 : ℝ) * (w 3 * w 6) + (5333 / 160000000 : ℝ) * (w 3 * w 7)))) + (((4849 / 160000000 : ℝ) * (w 3 * w 8) + ((1039 / 32000000 : ℝ) * (w 3 * w 9) + (201 / 6400000 : ℝ) * (w 3 * w 10))) + ((901 / 32000000 : ℝ) * (w 3 * w 11) + ((4557 / 160000000 : ℝ) * (w 3 * w 12) + (4863 / 320000000 : ℝ) * (w 4 * w 4))))))) + ((((((4769 / 160000000 : ℝ) * (w 4 * w 5) + (4649 / 160000000 : ℝ) * (w 4 * w 6)) + ((837 / 32000000 : ℝ) * (w 4 * w 7) + ((4453 / 160000000 : ℝ) * (w 4 * w 8) + (5279 / 160000000 : ℝ) * (w 4 * w 9)))) + (((977 / 32000000 : ℝ) * (w 4 * w 10) + ((1081 / 32000000 : ℝ) * (w 4 * w 11) + (5521 / 160000000 : ℝ) * (w 4 * w 12))) + ((4963 / 320000000 : ℝ) * (w 5 * w 5) + ((4891 / 160000000 : ℝ) * (w 5 * w 6) + (4603 / 160000000 : ℝ) * (w 5 * w 7))))) + ((((4727 / 160000000 : ℝ) * (w 5 * w 8) + (5089 / 160000000 : ℝ) * (w 5 * w 9)) + ((4839 / 160000000 : ℝ) * (w 5 * w 10) + ((5167 / 160000000 : ℝ) * (w 5 * w 11) + (5363 / 160000000 : ℝ) * (w 5 * w 12)))) + (((4819 / 320000000 : ℝ) * (w 6 * w 6) + ((4707 / 160000000 : ℝ) * (w 6 * w 7) + (5087 / 160000000 : ℝ) * (w 6 * w 8))) + ((5337 / 160000000 : ℝ) * (w 6 * w 9) + ((979 / 32000000 : ℝ) * (w 6 * w 10) + (1019 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((4891 / 160000000 : ℝ) * (w 6 * w 12) + (4787 / 320000000 : ℝ) * (w 7 * w 7)) + ((5231 / 160000000 : ℝ) * (w 7 * w 8) + ((5129 / 160000000 : ℝ) * (w 7 * w 9) + (4687 / 160000000 : ℝ) * (w 7 * w 10)))) + (((5239 / 160000000 : ℝ) * (w 7 * w 11) + ((4651 / 160000000 : ℝ) * (w 7 * w 12) + (4971 / 320000000 : ℝ) * (w 8 * w 8))) + ((189 / 6400000 : ℝ) * (w 8 * w 9) + ((39 / 1280000 : ℝ) * (w 8 * w 10) + (5059 / 160000000 : ℝ) * (w 8 * w 11))))) + ((((4871 / 160000000 : ℝ) * (w 8 * w 12) + (819 / 64000000 : ℝ) * (w 9 * w 9)) + ((4917 / 160000000 : ℝ) * (w 9 * w 10) + ((4429 / 160000000 : ℝ) * (w 9 * w 11) + (5681 / 160000000 : ℝ) * (w 9 * w 12)))) + (((4971 / 320000000 : ℝ) * (w 10 * w 10) + ((5043 / 160000000 : ℝ) * (w 10 * w 11) + (1019 / 32000000 : ℝ) * (w 10 * w 12))) + ((4667 / 320000000 : ℝ) * (w 11 * w 11) + ((963 / 32000000 : ℝ) * (w 11 * w 12) + (4803 / 320000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (mul_nonneg (by norm_num) (mul_nonneg h3 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h14)) (mul_nonneg (by norm_num) (mul_nonneg h10 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h20)) (mul_nonneg (by norm_num) (mul_nonneg h13 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h38)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h25)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h38 h38))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg square4 square5)) (add_nonneg square6 (add_nonneg square7 square8)))) (add_nonneg (add_nonneg (add_nonneg square9 square10) (add_nonneg square11 (add_nonneg square12 square13))) (add_nonneg (add_nonneg square14 (add_nonneg square15 square16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, cut87, take086_0, take086_1, take086_2, take086_3, take086_4, take086_5] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take086_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take086_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take086_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take086_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take086_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take086_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5]
#print axioms cell086
end E128Session82f0.QFull
