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

def take075_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | _ => 0

def take075_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 11 => w 11
  | _ => 0

def take075_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take075_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take075_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take075_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 11 => 0
  | _ => w 12

def take075_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell075 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ (-(cut46 w)))
    (h37 : 0 ≤ (-(cut63 w)))
    (h38 : 0 ≤ (-(cut65 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap0 : ∀ i, 0 ≤ take075_0 w i ∧ take075_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take075_0 w) = mass w / 2 := by
    norm_num [mass, take075_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi1 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut65 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap1 : ∀ i, 0 ≤ take075_1 w i ∧ take075_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take075_1 w) = mass w / 2 := by
    norm_num [mass, take075_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f3 w) + ((2 / 3 : ℝ) * (f5 w) + (2 / 3 : ℝ) * (f6 w))) + (((1 / 3 : ℝ) * (f7 w) + (2 / 3 : ℝ) * (f19 w)) + ((1 / 3 : ℝ) * (f20 w) + (2 / 3 : ℝ) * ((-(cut46 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut65 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap2 : ∀ i, 0 ≤ take075_2 w i ∧ take075_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take075_2 w) = mass w / 2 := by
    norm_num [mass, take075_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap3 : ∀ i, 0 ≤ take075_3 w i ∧ take075_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take075_3 w) = mass w / 2 := by
    norm_num [mass, take075_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut65 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap4 : ∀ i, 0 ≤ take075_4 w i ∧ take075_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take075_4 w) = mass w / 2 := by
    norm_num [mass, take075_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut65 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap5 : ∀ i, 0 ≤ take075_5 w i ∧ take075_5 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take075_5 w) = mass w / 2 := by
    norm_num [mass, take075_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65] ; ring
  have cap6 : ∀ i, 0 ≤ take075_6 w i ∧ take075_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take075_6 w) = mass w / 2 := by
    norm_num [mass, take075_6] ; ring
  have square0 : 0 ≤ (283 / 100000 : ℝ) * (((((3 * (w 1) + (-(w 2))) + (w 3 + ((-2) * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (w 7 + 2 * (w 9))) + (2 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (3 / 5000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 6 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + (2 * (w 7) + (-(w 8)))) + (((-(w 9)) + 4 * (w 10)) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (77 / 100000 : ℝ) * (((((6 * (w 0) + (5 * (w 1) + (-(w 2)))) + ((-(w 3)) + ((-2) * (w 4) + 2 * (w 5)))) + (((-7) * (w 6) + (2 * (w 7) + w 8)) + ((5 * (w 9) + 8 * (w 10)) + ((-4) * (w 11) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((703 / 100000 : ℝ) * (energy (take075_0 w)) + ((18567 / 100000 : ℝ) * (energy (take075_1 w)) + (5257 / 25000 : ℝ) * (energy (take075_2 w)))) + (((32093 / 100000 : ℝ) * (energy (take075_3 w)) + (4773 / 100000 : ℝ) * (energy (take075_4 w))) + ((923 / 100000 : ℝ) * (energy (take075_5 w)) + (21913 / 100000 : ℝ) * (energy (take075_6 w))))) := by
    calc
      0 ≤ ((((((((2799 / 25000 : ℝ) * ((w 0) * (f2 w)) + (539 / 100000 : ℝ) * ((w 0) * (f3 w))) + ((12037 / 100000 : ℝ) * ((w 0) * (f7 w)) + ((5309 / 100000 : ℝ) * ((w 0) * (f16 w)) + (7031 / 100000 : ℝ) * ((w 0) * (f19 w))))) + (((5027 / 100000 : ℝ) * ((w 0) * ((-(cut46 w)))) + (1029 / 100000 : ℝ) * ((w 3) * (f2 w))) + ((3163 / 100000 : ℝ) * ((w 3) * (f3 w)) + ((53 / 4000 : ℝ) * ((w 3) * (f4 w)) + (713 / 50000 : ℝ) * ((w 3) * (f8 w)))))) + ((((9199 / 100000 : ℝ) * ((w 3) * (cut45 w)) + (1311 / 50000 : ℝ) * ((w 4) * (f5 w))) + ((1383 / 12500 : ℝ) * ((w 4) * (f20 w)) + ((6471 / 50000 : ℝ) * ((w 5) * (f12 w)) + (6353 / 25000 : ℝ) * ((w 5) * (f19 w))))) + (((11267 / 100000 : ℝ) * ((w 6) * (f5 w)) + ((2183 / 100000 : ℝ) * ((w 6) * (f13 w)) + (3633 / 50000 : ℝ) * ((w 11) * (f20 w)))) + ((1911 / 100000 : ℝ) * ((f0 w) * (f7 w)) + ((5029 / 100000 : ℝ) * ((f0 w) * ((-(cut65 w)))) + (331 / 3125 : ℝ) * ((f1 w) * (f20 w))))))) + (((((4417 / 25000 : ℝ) * ((f2 w) * (f3 w)) + (3317 / 100000 : ℝ) * ((f2 w) * (f6 w))) + ((15507 / 50000 : ℝ) * ((f2 w) * (f10 w)) + ((17887 / 50000 : ℝ) * ((f2 w) * (f16 w)) + (8763 / 100000 : ℝ) * ((f2 w) * (f18 w))))) + (((13853 / 50000 : ℝ) * ((f2 w) * (cut45 w)) + (3581 / 25000 : ℝ) * ((f2 w) * ((-(cut46 w))))) + ((2061 / 100000 : ℝ) * ((f3 w) * (f3 w)) + ((12581 / 100000 : ℝ) * ((f3 w) * (f6 w)) + (7131 / 100000 : ℝ) * ((f3 w) * (f12 w)))))) + ((((7387 / 50000 : ℝ) * ((f3 w) * ((-(cut0 w)))) + (2333 / 50000 : ℝ) * ((f4 w) * (f12 w))) + ((1253 / 50000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + ((753 / 20000 : ℝ) * ((f5 w) * (f6 w)) + (20631 / 100000 : ℝ) * ((f5 w) * (f20 w))))) + (((14629 / 100000 : ℝ) * ((f5 w) * ((-(cut0 w)))) + ((14201 / 100000 : ℝ) * ((f6 w) * (f6 w)) + (1501 / 25000 : ℝ) * ((f6 w) * (f14 w)))) + ((13703 / 100000 : ℝ) * ((f6 w) * (f20 w)) + ((1637 / 25000 : ℝ) * ((f7 w) * (f7 w)) + (7697 / 100000 : ℝ) * ((f7 w) * (f10 w)))))))) + ((((((659 / 50000 : ℝ) * ((f7 w) * (f12 w)) + (8371 / 100000 : ℝ) * ((f7 w) * (f13 w))) + ((6831 / 100000 : ℝ) * ((f7 w) * (f14 w)) + ((6943 / 50000 : ℝ) * ((f7 w) * (f20 w)) + (3081 / 25000 : ℝ) * ((f7 w) * (cut45 w))))) + (((1721 / 20000 : ℝ) * ((f8 w) * (cut45 w)) + (2849 / 20000 : ℝ) * ((f9 w) * (cut45 w))) + ((2069 / 100000 : ℝ) * ((f12 w) * (f13 w)) + ((11133 / 100000 : ℝ) * ((f12 w) * (f14 w)) + (7571 / 100000 : ℝ) * ((f12 w) * (f20 w)))))) + ((((1879 / 100000 : ℝ) * ((f12 w) * (cut45 w)) + (1137 / 25000 : ℝ) * ((f12 w) * ((-(cut65 w))))) + ((981 / 50000 : ℝ) * ((f13 w) * (f14 w)) + ((2383 / 50000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (8443 / 100000 : ℝ) * ((f14 w) * (f16 w))))) + (((119 / 5000 : ℝ) * ((f14 w) * (f17 w)) + ((999 / 4000 : ℝ) * ((f14 w) * (f18 w)) + (663 / 100000 : ℝ) * ((f14 w) * (f19 w)))) + ((2937 / 100000 : ℝ) * ((f14 w) * (f20 w)) + ((4069 / 100000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (8981 / 50000 : ℝ) * ((f14 w) * ((-(cut46 w))))))))) + (((((31 / 625 : ℝ) * ((f15 w) * (f20 w)) + (11407 / 100000 : ℝ) * ((f16 w) * (f19 w))) + ((1959 / 25000 : ℝ) * ((f16 w) * (cut45 w)) + ((37 / 2000 : ℝ) * ((f18 w) * (f19 w)) + (5239 / 50000 : ℝ) * ((f19 w) * (f19 w))))) + (((189 / 6250 : ℝ) * ((f19 w) * (f20 w)) + ((18759 / 50000 : ℝ) * ((f19 w) * ((-(cut65 w)))) + (413 / 12500 : ℝ) * ((f20 w) * (cut45 w)))) + ((221 / 4000 : ℝ) * ((f20 w) * ((-(cut63 w)))) + ((35349 / 100000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (429 / 10000 : ℝ) * (((-(cut0 w))) * ((-(cut65 w)))))))) + ((((1069 / 100000 : ℝ) * ((cut45 w) * ((-(cut46 w)))) + (171 / 50000 : ℝ) * (((-(cut46 w))) * ((-(cut65 w))))) + ((6443 / 50000 : ℝ) * (((-(cut65 w))) * ((-(cut65 w)))) + ((283 / 100000 : ℝ) * (((((3 * (w 1) + (-(w 2))) + (w 3 + ((-2) * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (w 7 + 2 * (w 9))) + (2 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) + (3 / 5000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 6 * (w 2))) + ((-3) * (w 3) + ((-3) * (w 4) + (-7) * (w 5)))) + ((8 * (w 6) + (2 * (w 7) + (-(w 8)))) + (((-(w 9)) + 4 * (w 10)) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2)))) + (((77 / 100000 : ℝ) * (((((6 * (w 0) + (5 * (w 1) + (-(w 2)))) + ((-(w 3)) + ((-2) * (w 4) + 2 * (w 5)))) + (((-7) * (w 6) + (2 * (w 7) + w 8)) + ((5 * (w 9) + 8 * (w 10)) + ((-4) * (w 11) + (-7) * (w 12)))))) ^ 2) + ((947 / 6400000 : ℝ) * (w 0 * w 0) + (207851 / 3200000 : ℝ) * (w 0 * w 1))) + ((1751 / 3200000 : ℝ) * (w 0 * w 2) + ((1691 / 3200000 : ℝ) * (w 0 * w 3) + (1843 / 3200000 : ℝ) * (w 0 * w 4)))))))) + (((((((1443 / 3200000 : ℝ) * (w 0 * w 5) + (184979 / 640000 : ℝ) * (w 0 * w 6)) + ((1427 / 3200000 : ℝ) * (w 0 * w 7) + ((1523 / 3200000 : ℝ) * (w 0 * w 8) + (1107 / 3200000 : ℝ) * (w 0 * w 9)))) + (((759 / 3200000 : ℝ) * (w 0 * w 10) + (2039 / 3200000 : ℝ) * (w 0 * w 11)) + ((2423 / 3200000 : ℝ) * (w 0 * w 12) + ((1059 / 6400000 : ℝ) * (w 1 * w 1) + (71 / 128000 : ℝ) * (w 1 * w 2))))) + ((((1683 / 3200000 : ℝ) * (w 1 * w 3) + (1867 / 3200000 : ℝ) * (w 1 * w 4)) + ((1371 / 3200000 : ℝ) * (w 1 * w 5) + ((2391 / 3200000 : ℝ) * (w 1 * w 6) + (1419 / 3200000 : ℝ) * (w 1 * w 7)))) + (((1547 / 3200000 : ℝ) * (w 1 * w 8) + ((1131 / 3200000 : ℝ) * (w 1 * w 9) + (163 / 640000 : ℝ) * (w 1 * w 10))) + ((2063 / 3200000 : ℝ) * (w 1 * w 11) + ((2351 / 3200000 : ℝ) * (w 1 * w 12) + (319 / 1280000 : ℝ) * (w 2 * w 2)))))) + (((((1663 / 3200000 : ℝ) * (w 2 * w 3) + (1591 / 3200000 : ℝ) * (w 2 * w 4)) + ((347 / 640000 : ℝ) * (w 2 * w 5) + ((59 / 128000 : ℝ) * (w 2 * w 6) + (331 / 640000 : ℝ) * (w 2 * w 7)))) + (((331 / 640000 : ℝ) * (w 2 * w 8) + ((1783 / 3200000 : ℝ) * (w 2 * w 9) + (1787 / 3200000 : ℝ) * (w 2 * w 10))) + ((1531 / 3200000 : ℝ) * (w 2 * w 11) + ((1467 / 3200000 : ℝ) * (w 2 * w 12) + (1667 / 6400000 : ℝ) * (w 3 * w 3))))) + ((((1659 / 3200000 : ℝ) * (w 3 * w 4) + (83147 / 3200000 : ℝ) * (w 3 * w 5)) + ((1511 / 3200000 : ℝ) * (w 3 * w 6) + ((1659 / 3200000 : ℝ) * (w 3 * w 7) + (1627 / 3200000 : ℝ) * (w 3 * w 8)))) + (((1723 / 3200000 : ℝ) * (w 3 * w 9) + ((1759 / 3200000 : ℝ) * (w 3 * w 10) + (1567 / 3200000 : ℝ) * (w 3 * w 11))) + ((1503 / 3200000 : ℝ) * (w 3 * w 12) + ((1523 / 6400000 : ℝ) * (w 4 * w 4) + (1731 / 3200000 : ℝ) * (w 4 * w 5))))))) + ((((((1311 / 3200000 : ℝ) * (w 4 * w 6) + (343 / 640000 : ℝ) * (w 4 * w 7)) + ((1651 / 3200000 : ℝ) * (w 4 * w 8) + ((3 / 5120 : ℝ) * (w 4 * w 9) + (79 / 128000 : ℝ) * (w 4 * w 10)))) + (((1431 / 3200000 : ℝ) * (w 4 * w 11) + (1303 / 3200000 : ℝ) * (w 4 * w 12)) + ((1491 / 6400000 : ℝ) * (w 5 * w 5) + ((387 / 640000 : ℝ) * (w 5 * w 6) + (1539 / 3200000 : ℝ) * (w 5 * w 7))))) + ((((1571 / 3200000 : ℝ) * (w 5 * w 8) + (1379 / 3200000 : ℝ) * (w 5 * w 9)) + ((1287 / 3200000 : ℝ) * (w 5 * w 10) + ((1831 / 3200000 : ℝ) * (w 5 * w 11) + (1927 / 3200000 : ℝ) * (w 5 * w 12)))) + (((651 / 6400000 : ℝ) * (w 6 * w 6) + ((1887 / 3200000 : ℝ) * (w 6 * w 7) + (1727 / 3200000 : ℝ) * (w 6 * w 8))) + ((2271 / 3200000 : ℝ) * (w 6 * w 9) + ((2659 / 3200000 : ℝ) * (w 6 * w 10) + (1091 / 3200000 : ℝ) * (w 6 * w 11)))))) + (((((739 / 3200000 : ℝ) * (w 6 * w 12) + (1523 / 6400000 : ℝ) * (w 7 * w 7)) + ((1587 / 3200000 : ℝ) * (w 7 * w 8) + ((279 / 640000 : ℝ) * (w 7 * w 9) + (267 / 640000 : ℝ) * (w 7 * w 10)))) + (((1783 / 3200000 : ℝ) * (w 7 * w 11) + ((1943 / 3200000 : ℝ) * (w 7 * w 12) + (1587 / 6400000 : ℝ) * (w 8 * w 8))) + ((1523 / 3200000 : ℝ) * (w 8 * w 9) + ((1463 / 3200000 : ℝ) * (w 8 * w 10) + (1719 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((1783 / 3200000 : ℝ) * (w 8 * w 12) + (1139 / 6400000 : ℝ) * (w 9 * w 9)) + ((171 / 640000 : ℝ) * (w 9 * w 10) + ((2007 / 3200000 : ℝ) * (w 9 * w 11) + (2327 / 3200000 : ℝ) * (w 9 * w 12)))) + (((443 / 6400000 : ℝ) * (w 10 * w 10) + ((447 / 640000 : ℝ) * (w 10 * w 11) + (2683 / 3200000 : ℝ) * (w 10 * w 12))) + ((51 / 256000 : ℝ) * (w 11 * w 11) + ((223 / 640000 : ℝ) * (w 11 * w 12) + (127 / 1280000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h29)) (mul_nonneg (by norm_num) (mul_nonneg h0 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h17)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (mul_nonneg (by norm_num) (mul_nonneg h4 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (mul_nonneg (by norm_num) (mul_nonneg h11 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h25)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (mul_nonneg (by norm_num) (mul_nonneg h25 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (mul_nonneg (by norm_num) (mul_nonneg h25 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h33)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (mul_nonneg (by norm_num) (mul_nonneg h36 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (add_nonneg square0 square1))) (add_nonneg (add_nonneg square2 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, take075_0, take075_1, take075_2, take075_3, take075_4, take075_5, take075_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take075_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take075_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take075_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take075_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take075_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take075_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take075_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell075
end E128Session82f0.QFull
