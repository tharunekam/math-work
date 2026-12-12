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

def take083_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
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
  | _ => 0

def take083_1 (w : W) : W := fun i => match i.val with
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

def take083_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take083_3 (w : W) : W := fun i => match i.val with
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

def take083_4 (w : W) : W := fun i => match i.val with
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

def take083_5 (w : W) : W := fun i => match i.val with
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

def take083_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))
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

theorem cell083 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ cut76 w)
    (h37 : 0 ≤ (-(cut77 w)))
    (h38 : 0 ≤ (-(cut83 w))) : Good w := by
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
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi0 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut77 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap0 : ∀ i, 0 ≤ take083_0 w i ∧ take083_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take083_0 w) = mass w / 2 := by
    norm_num [mass, take083_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap1 : ∀ i, 0 ≤ take083_1 w i ∧ take083_1 w i ≤ w i := by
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
  have mass1 : mass (take083_1 w) = mass w / 2 := by
    norm_num [mass, take083_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut76 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap2 : ∀ i, 0 ≤ take083_2 w i ∧ take083_2 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take083_2 w) = mass w / 2 := by
    norm_num [mass, take083_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap3 : ∀ i, 0 ≤ take083_3 w i ∧ take083_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take083_3 w) = mass w / 2 := by
    norm_num [mass, take083_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut83 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap4 : ∀ i, 0 ≤ take083_4 w i ∧ take083_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take083_4 w) = mass w / 2 := by
    norm_num [mass, take083_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut77 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi5 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap5 : ∀ i, 0 ≤ take083_5 w i ∧ take083_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take083_5 w) = mass w / 2 := by
    norm_num [mass, take083_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut77 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have hi6 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83] ; ring
  have cap6 : ∀ i, 0 ≤ take083_6 w i ∧ take083_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take083_6 w) = mass w / 2 := by
    norm_num [mass, take083_6] ; ring
  have square0 : 0 ≤ (1199 / 10000000 : ℝ) * (((((3 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + (3 * (w 3) + (w 4 + 8 * (w 5)))) + ((5 * (w 6) + ((-5) * (w 7) + (-6) * (w 8))) + (((-4) * (w 9) + (-7) * (w 10)) + (4 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1253 / 5000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (2 * (w 2) + (-(w 5)))) + ((2 * (w 6) + (-(w 8))) + ((-2) * (w 9) + (w 10 + w 11))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (441 / 400000 : ℝ) * (((((2 * (w 0) + (-2) * (w 1)) + ((-3) * (w 2) + ((-5) * (w 3) + 3 * (w 6)))) + (((-(w 8)) + 7 * (w 9)) + ((-7) * (w 10) + ((-4) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (77 / 1250000 : ℝ) * (((((4 * (w 1) + (-3) * (w 2)) + ((-4) * (w 3) + (2 * (w 4) + (-8) * (w 5)))) + ((3 * (w 6) + (w 7 + 3 * (w 8))) + (w 10 + ((-(w 11)) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (971 / 10000000 : ℝ) * (((((6 * (w 1) + (-2) * (w 2)) + ((-4) * (w 3) + (-4) * (w 5))) + (((-4) * (w 6) + w 7) + (8 * (w 10) + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (68047 / 10000000 : ℝ) * ((((3 * (w 1) + ((-(w 2)) + (-2) * (w 3))) + ((-2) * (w 5) + ((-2) * (w 6) + 4 * (w 10))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (2809 / 10000000 : ℝ) * (((((4 * (w 0) + ((-8) * (w 1) + 4 * (w 2))) + (4 * (w 3) + ((-(w 4)) + w 5))) + (((-5) * (w 6) + (2 * (w 7) + (-(w 8)))) + ((2 * (w 9) + 6 * (w 10)) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (173 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-(w 4)) + w 5))) + ((2 * (w 6) + w 7) + ((-6) * (w 9) + (3 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (299 / 2000000 : ℝ) * (((((w 0 + w 2) + ((-2) * (w 3) + (w 4 + (-4) * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + w 8)) + ((-3) * (w 9) + (2 * (w 10) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (21771 / 10000000 : ℝ) * (((((w 0 + (-8) * (w 1)) + (3 * (w 2) + (3 * (w 3) + (-(w 4))))) + ((w 6 + (w 7 + 2 * (w 9))) + (w 10 + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (641 / 5000000 : ℝ) * (((((3 * (w 0) + (-8) * (w 1)) + (5 * (w 2) + (5 * (w 3) + w 5))) + ((2 * (w 7) + (w 8 + (-7) * (w 9))) + (4 * (w 10) + (3 * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (4307 / 5000000 : ℝ) * (((((2 * (w 0) + (-6) * (w 1)) + (4 * (w 2) + (4 * (w 3) + w 5))) + ((2 * (w 7) + (w 8 + (-5) * (w 9))) + (3 * (w 10) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (4127 / 5000000 : ℝ) * (((((w 0 + (-3) * (w 1)) + (2 * (w 2) + 2 * (w 3))) + ((w 7 + (-3) * (w 9)) + (w 10 + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (3611 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + 2 * (w 2))) + (w 4 + (w 5 + 3 * (w 6)))) + (((-2) * (w 7) + ((-4) * (w 8) + w 9)) + ((-(w 10)) + ((-2) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (25531 / 10000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + (w 5 + 2 * (w 6)))) + (((-(w 7)) + (-2) * (w 8)) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (4891 / 10000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + (-8) * (w 2))) + ((-5) * (w 3) + (w 4 + 4 * (w 5)))) + (((-(w 6)) + ((-2) * (w 7) + 2 * (w 8))) + (w 9 + ((-4) * (w 10) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (949 / 5000000 : ℝ) * (((((w 0 + (-3) * (w 2)) + ((-(w 3)) + (w 5 + (-6) * (w 6)))) + ((2 * (w 7) + (3 * (w 8) + 8 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (3077 / 10000000 : ℝ) * (((((w 0 + (7 * (w 1) + (-7) * (w 2))) + ((-4) * (w 3) + ((-6) * (w 4) + 5 * (w 5)))) + (((-4) * (w 7) + ((-2) * (w 8) + 3 * (w 9))) + ((-8) * (w 10) + (5 * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((441173 / 5000000 : ℝ) * (energy (take083_0 w)) + ((580301 / 10000000 : ℝ) * (energy (take083_1 w)) + (91693 / 1000000 : ℝ) * (energy (take083_2 w)))) + (((384573 / 2500000 : ℝ) * (energy (take083_3 w)) + (4097073 / 10000000 : ℝ) * (energy (take083_4 w))) + ((72761 / 2000000 : ℝ) * (energy (take083_5 w)) + (1621253 / 10000000 : ℝ) * (energy (take083_6 w))))) := by
    calc
      0 ≤ ((((((((137637 / 2000000 : ℝ) * ((w 0) * (f10 w)) + (199853 / 5000000 : ℝ) * ((w 1) * (cut76 w))) + ((654823 / 5000000 : ℝ) * ((w 2) * (f7 w)) + ((4247 / 2000000 : ℝ) * ((w 2) * (f9 w)) + (276169 / 10000000 : ℝ) * ((w 2) * (f12 w))))) + (((113569 / 5000000 : ℝ) * ((w 2) * (f19 w)) + (36359 / 1250000 : ℝ) * ((w 4) * (f2 w))) + ((237 / 31250 : ℝ) * ((w 4) * (f9 w)) + ((321589 / 10000000 : ℝ) * ((w 4) * (f16 w)) + (170493 / 10000000 : ℝ) * ((w 4) * (cut76 w)))))) + ((((302033 / 5000000 : ℝ) * ((w 4) * ((-(cut77 w)))) + (28567 / 625000 : ℝ) * ((w 5) * (f0 w))) + ((1706609 / 10000000 : ℝ) * ((w 5) * (f12 w)) + ((866551 / 10000000 : ℝ) * ((w 10) * (f19 w)) + (2793 / 312500 : ℝ) * ((f0 w) * (f13 w))))) + (((733 / 5000000 : ℝ) * ((f0 w) * (f20 w)) + ((2418241 / 10000000 : ℝ) * ((f1 w) * (f2 w)) + (1636477 / 5000000 : ℝ) * ((f1 w) * (f13 w)))) + ((18859 / 10000000 : ℝ) * ((f1 w) * (f19 w)) + ((2741563 / 10000000 : ℝ) * ((f1 w) * (f20 w)) + (518113 / 10000000 : ℝ) * ((f1 w) * ((-(cut45 w))))))))) + (((((2952447 / 10000000 : ℝ) * ((f1 w) * (cut76 w)) + (4680659 / 10000000 : ℝ) * ((f1 w) * ((-(cut77 w))))) + ((673843 / 2000000 : ℝ) * ((f1 w) * ((-(cut83 w)))) + ((3340031 / 10000000 : ℝ) * ((f2 w) * (f3 w)) + (673449 / 5000000 : ℝ) * ((f2 w) * (f4 w))))) + (((1189027 / 10000000 : ℝ) * ((f2 w) * (f5 w)) + ((21797 / 2500000 : ℝ) * ((f2 w) * (f8 w)) + (280383 / 2000000 : ℝ) * ((f2 w) * (f10 w)))) + ((29657 / 1250000 : ℝ) * ((f2 w) * (f15 w)) + ((564963 / 5000000 : ℝ) * ((f2 w) * (f19 w)) + (336967 / 2500000 : ℝ) * ((f2 w) * (cut76 w)))))) + ((((2647 / 10000000 : ℝ) * ((f3 w) * ((-(cut45 w)))) + (720093 / 10000000 : ℝ) * ((f4 w) * (f13 w))) + ((39003 / 10000000 : ℝ) * ((f4 w) * (f16 w)) + ((1709307 / 10000000 : ℝ) * ((f4 w) * (cut76 w)) + (1668819 / 5000000 : ℝ) * ((f5 w) * (f13 w))))) + (((517039 / 5000000 : ℝ) * ((f5 w) * (f16 w)) + ((3412643 / 10000000 : ℝ) * ((f5 w) * (f20 w)) + (1766791 / 10000000 : ℝ) * ((f5 w) * (cut76 w)))) + ((2265819 / 5000000 : ℝ) * ((f5 w) * ((-(cut77 w)))) + ((513643 / 2500000 : ℝ) * ((f6 w) * (f7 w)) + (6869 / 5000000 : ℝ) * ((f6 w) * (f16 w)))))))) + ((((((645937 / 5000000 : ℝ) * ((f6 w) * (f19 w)) + (102063 / 2500000 : ℝ) * ((f6 w) * ((-(cut77 w))))) + ((427611 / 5000000 : ℝ) * ((f7 w) * (f10 w)) + ((4277 / 156250 : ℝ) * ((f7 w) * (f13 w)) + (487871 / 5000000 : ℝ) * ((f7 w) * (f14 w))))) + (((153931 / 5000000 : ℝ) * ((f8 w) * (f12 w)) + ((497137 / 2000000 : ℝ) * ((f8 w) * (f13 w)) + (6121359 / 10000000 : ℝ) * ((f8 w) * (cut76 w)))) + ((269411 / 2500000 : ℝ) * ((f9 w) * (cut76 w)) + ((833637 / 10000000 : ℝ) * ((f10 w) * (f13 w)) + (1799177 / 10000000 : ℝ) * ((f10 w) * (cut76 w)))))) + ((((341777 / 5000000 : ℝ) * ((f13 w) * (f17 w)) + (2989 / 100000 : ℝ) * ((f13 w) * (f19 w))) + ((3687281 / 10000000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + ((392619 / 5000000 : ℝ) * ((f13 w) * ((-(cut77 w)))) + (183201 / 5000000 : ℝ) * ((f14 w) * (cut76 w))))) + (((176679 / 2000000 : ℝ) * ((f15 w) * (f19 w)) + ((303519 / 10000000 : ℝ) * ((f15 w) * ((-(cut77 w)))) + (22477 / 10000000 : ℝ) * ((f16 w) * ((-(cut0 w)))))) + ((1485447 / 10000000 : ℝ) * ((f17 w) * (f19 w)) + ((50873 / 5000000 : ℝ) * ((f19 w) * ((-(cut77 w)))) + (476769 / 1000000 : ℝ) * (((-(cut0 w))) * (cut76 w))))))) + (((((230833 / 5000000 : ℝ) * ((cut76 w) * ((-(cut77 w)))) + (1199 / 10000000 : ℝ) * (((((3 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + (3 * (w 3) + (w 4 + 8 * (w 5)))) + ((5 * (w 6) + ((-5) * (w 7) + (-6) * (w 8))) + (((-4) * (w 9) + (-7) * (w 10)) + (4 * (w 11) + w 12))))) ^ 2)) + ((1253 / 5000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (2 * (w 2) + (-(w 5)))) + ((2 * (w 6) + (-(w 8))) + ((-2) * (w 9) + (w 10 + w 11))))) ^ 2) + ((441 / 400000 : ℝ) * (((((2 * (w 0) + (-2) * (w 1)) + ((-3) * (w 2) + ((-5) * (w 3) + 3 * (w 6)))) + (((-(w 8)) + 7 * (w 9)) + ((-7) * (w 10) + ((-4) * (w 11) + 8 * (w 12)))))) ^ 2) + (77 / 1250000 : ℝ) * (((((4 * (w 1) + (-3) * (w 2)) + ((-4) * (w 3) + (2 * (w 4) + (-8) * (w 5)))) + ((3 * (w 6) + (w 7 + 3 * (w 8))) + (w 10 + ((-(w 11)) + (-2) * (w 12)))))) ^ 2)))) + (((971 / 10000000 : ℝ) * (((((6 * (w 1) + (-2) * (w 2)) + ((-4) * (w 3) + (-4) * (w 5))) + (((-4) * (w 6) + w 7) + (8 * (w 10) + (-(w 11)))))) ^ 2) + ((68047 / 10000000 : ℝ) * ((((3 * (w 1) + ((-(w 2)) + (-2) * (w 3))) + ((-2) * (w 5) + ((-2) * (w 6) + 4 * (w 10))))) ^ 2) + (2809 / 10000000 : ℝ) * (((((4 * (w 0) + ((-8) * (w 1) + 4 * (w 2))) + (4 * (w 3) + ((-(w 4)) + w 5))) + (((-5) * (w 6) + (2 * (w 7) + (-(w 8)))) + ((2 * (w 9) + 6 * (w 10)) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2))) + ((173 / 1000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-(w 4)) + w 5))) + ((2 * (w 6) + w 7) + ((-6) * (w 9) + (3 * (w 11) + (-3) * (w 12)))))) ^ 2) + ((299 / 2000000 : ℝ) * (((((w 0 + w 2) + ((-2) * (w 3) + (w 4 + (-4) * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + w 8)) + ((-3) * (w 9) + (2 * (w 10) + (-2) * (w 12)))))) ^ 2) + (21771 / 10000000 : ℝ) * (((((w 0 + (-8) * (w 1)) + (3 * (w 2) + (3 * (w 3) + (-(w 4))))) + ((w 6 + (w 7 + 2 * (w 9))) + (w 10 + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2))))) + ((((641 / 5000000 : ℝ) * (((((3 * (w 0) + (-8) * (w 1)) + (5 * (w 2) + (5 * (w 3) + w 5))) + ((2 * (w 7) + (w 8 + (-7) * (w 9))) + (4 * (w 10) + (3 * (w 11) + (-4) * (w 12)))))) ^ 2) + (4307 / 5000000 : ℝ) * (((((2 * (w 0) + (-6) * (w 1)) + (4 * (w 2) + (4 * (w 3) + w 5))) + ((2 * (w 7) + (w 8 + (-5) * (w 9))) + (3 * (w 10) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2)) + ((4127 / 5000000 : ℝ) * (((((w 0 + (-3) * (w 1)) + (2 * (w 2) + 2 * (w 3))) + ((w 7 + (-3) * (w 9)) + (w 10 + (w 11 + (-(w 12))))))) ^ 2) + ((3611 / 10000000 : ℝ) * (((((w 0 + ((-4) * (w 1) + 2 * (w 2))) + (w 4 + (w 5 + 3 * (w 6)))) + (((-2) * (w 7) + ((-4) * (w 8) + w 9)) + ((-(w 10)) + ((-2) * (w 11) + 6 * (w 12)))))) ^ 2) + (25531 / 10000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + (w 5 + 2 * (w 6)))) + (((-(w 7)) + (-2) * (w 8)) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2)))) + (((4891 / 10000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + (-8) * (w 2))) + ((-5) * (w 3) + (w 4 + 4 * (w 5)))) + (((-(w 6)) + ((-2) * (w 7) + 2 * (w 8))) + (w 9 + ((-4) * (w 10) + 5 * (w 12)))))) ^ 2) + ((949 / 5000000 : ℝ) * (((((w 0 + (-3) * (w 2)) + ((-(w 3)) + (w 5 + (-6) * (w 6)))) + ((2 * (w 7) + (3 * (w 8) + 8 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) + (3077 / 10000000 : ℝ) * (((((w 0 + (7 * (w 1) + (-7) * (w 2))) + ((-4) * (w 3) + ((-6) * (w 4) + 5 * (w 5)))) + (((-4) * (w 7) + ((-2) * (w 8) + 3 * (w 9))) + ((-8) * (w 10) + (5 * (w 11) + 2 * (w 12)))))) ^ 2))) + ((26937 / 640000000 : ℝ) * (w 0 * w 0) + ((213 / 2560000 : ℝ) * (w 0 * w 1) + (27701 / 320000000 : ℝ) * (w 0 * w 2)))))))) + (((((((27537 / 320000000 : ℝ) * (w 0 * w 3) + (27161 / 320000000 : ℝ) * (w 0 * w 4)) + ((27269 / 320000000 : ℝ) * (w 0 * w 5) + ((27341 / 320000000 : ℝ) * (w 0 * w 6) + (26757 / 320000000 : ℝ) * (w 0 * w 7)))) + (((5309 / 64000000 : ℝ) * (w 0 * w 8) + ((25781 / 320000000 : ℝ) * (w 0 * w 9) + (27077 / 320000000 : ℝ) * (w 0 * w 10))) + ((27493 / 320000000 : ℝ) * (w 0 * w 11) + ((26241 / 320000000 : ℝ) * (w 0 * w 12) + (24649 / 640000000 : ℝ) * (w 1 * w 1))))) + ((((28029 / 320000000 : ℝ) * (w 1 * w 2) + (27641 / 320000000 : ℝ) * (w 1 * w 3)) + ((27777 / 320000000 : ℝ) * (w 1 * w 4) + ((5097 / 64000000 : ℝ) * (w 1 * w 5) + (26933 / 320000000 : ℝ) * (w 1 * w 6)))) + (((27981 / 320000000 : ℝ) * (w 1 * w 7) + ((27641 / 320000000 : ℝ) * (w 1 * w 8) + (27869 / 320000000 : ℝ) * (w 1 * w 9))) + ((28013 / 320000000 : ℝ) * (w 1 * w 10) + ((5001 / 64000000 : ℝ) * (w 1 * w 11) + (27209 / 320000000 : ℝ) * (w 1 * w 12)))))) + (((((25457 / 640000000 : ℝ) * (w 2 * w 2) + (25773 / 320000000 : ℝ) * (w 2 * w 3)) + ((25973 / 320000000 : ℝ) * (w 2 * w 4) + ((28769 / 320000000 : ℝ) * (w 2 * w 5) + (5461 / 64000000 : ℝ) * (w 2 * w 6)))) + (((25857 / 320000000 : ℝ) * (w 2 * w 7) + ((26157 / 320000000 : ℝ) * (w 2 * w 8) + (27377 / 320000000 : ℝ) * (w 2 * w 9))) + ((24449 / 320000000 : ℝ) * (w 2 * w 10) + ((27937 / 320000000 : ℝ) * (w 2 * w 11) + (28093 / 320000000 : ℝ) * (w 2 * w 12))))) + ((((25769 / 640000000 : ℝ) * (w 3 * w 3) + (26417 / 320000000 : ℝ) * (w 3 * w 4)) + ((27997 / 320000000 : ℝ) * (w 3 * w 5) + ((27269 / 320000000 : ℝ) * (w 3 * w 6) + (26269 / 320000000 : ℝ) * (w 3 * w 7)))) + (((5269 / 64000000 : ℝ) * (w 3 * w 8) + ((27597 / 320000000 : ℝ) * (w 3 * w 9) + (25053 / 320000000 : ℝ) * (w 3 * w 10))) + ((27293 / 320000000 : ℝ) * (w 3 * w 11) + ((28217 / 320000000 : ℝ) * (w 3 * w 12) + (25977 / 640000000 : ℝ) * (w 4 * w 4))))))) + ((((((27749 / 320000000 : ℝ) * (w 4 * w 5) + (27021 / 320000000 : ℝ) * (w 4 * w 6)) + ((26213 / 320000000 : ℝ) * (w 4 * w 7) + ((26513 / 320000000 : ℝ) * (w 4 * w 8) + (27381 / 320000000 : ℝ) * (w 4 * w 9)))) + (((25573 / 320000000 : ℝ) * (w 4 * w 10) + ((27653 / 320000000 : ℝ) * (w 4 * w 11) + (27297 / 320000000 : ℝ) * (w 4 * w 12))) + ((27601 / 640000000 : ℝ) * (w 5 * w 5) + ((27577 / 320000000 : ℝ) * (w 5 * w 6) + (26673 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((25981 / 320000000 : ℝ) * (w 5 * w 8) + (5133 / 64000000 : ℝ) * (w 5 * w 9)) + ((27249 / 320000000 : ℝ) * (w 5 * w 10) + ((26993 / 320000000 : ℝ) * (w 5 * w 11) + (5353 / 64000000 : ℝ) * (w 5 * w 12)))) + (((26657 / 640000000 : ℝ) * (w 6 * w 6) + ((5317 / 64000000 : ℝ) * (w 6 * w 7) + (26533 / 320000000 : ℝ) * (w 6 * w 8))) + ((26409 / 320000000 : ℝ) * (w 6 * w 9) + ((27417 / 320000000 : ℝ) * (w 6 * w 10) + (1089 / 12800000 : ℝ) * (w 6 * w 11)))))) + (((((26677 / 320000000 : ℝ) * (w 6 * w 12) + (1081 / 25600000 : ℝ) * (w 7 * w 7)) + ((27421 / 320000000 : ℝ) * (w 7 * w 8) + ((27073 / 320000000 : ℝ) * (w 7 * w 9) + (26641 / 320000000 : ℝ) * (w 7 * w 10)))) + (((27409 / 320000000 : ℝ) * (w 7 * w 11) + ((26637 / 320000000 : ℝ) * (w 7 * w 12) + (27561 / 640000000 : ℝ) * (w 8 * w 8))) + ((27341 / 320000000 : ℝ) * (w 8 * w 9) + ((27261 / 320000000 : ℝ) * (w 8 * w 10) + (26877 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((26617 / 320000000 : ℝ) * (w 8 * w 12) + (25521 / 640000000 : ℝ) * (w 9 * w 9)) + ((28993 / 320000000 : ℝ) * (w 9 * w 10) + ((27297 / 320000000 : ℝ) * (w 9 * w 11) + (5049 / 64000000 : ℝ) * (w 9 * w 12)))) + (((23761 / 640000000 : ℝ) * (w 10 * w 10) + ((27057 / 320000000 : ℝ) * (w 10 * w 11) + (28493 / 320000000 : ℝ) * (w 10 * w 12))) + ((25873 / 640000000 : ℝ) * (w 11 * w 11) + ((27501 / 320000000 : ℝ) * (w 11 * w 12) + (25481 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h1 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (mul_nonneg (by norm_num) (mul_nonneg h2 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h29)) (mul_nonneg (by norm_num) (mul_nonneg h4 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (mul_nonneg (by norm_num) (mul_nonneg h5 h13))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h36)) (mul_nonneg (by norm_num) (mul_nonneg h14 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h37)) (mul_nonneg (by norm_num) (mul_nonneg h27 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (mul_nonneg (by norm_num) (mul_nonneg h29 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h37)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 (add_nonneg square5 square6)) (add_nonneg square7 (add_nonneg square8 square9)))) (add_nonneg (add_nonneg (add_nonneg square10 square11) (add_nonneg square12 (add_nonneg square13 square14))) (add_nonneg (add_nonneg square15 (add_nonneg square16 square17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut77, cut83, take083_0, take083_1, take083_2, take083_3, take083_4, take083_5, take083_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take083_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take083_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take083_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take083_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take083_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take083_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take083_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell083
end E128Session82f0.QFull
