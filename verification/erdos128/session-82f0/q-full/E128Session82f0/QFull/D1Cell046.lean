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

def take046_0 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take046_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take046_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take046_3 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take046_4 (w : W) : W := fun i => match i.val with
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

def take046_5 (w : W) : W := fun i => match i.val with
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

def take046_6 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell046 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ cut48 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut48 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi0 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap0 : ∀ i, 0 ≤ take046_0 w i ∧ take046_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take046_0 w) = mass w / 2 := by
    norm_num [mass, take046_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut48 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi1 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f12 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap1 : ∀ i, 0 ≤ take046_1 w i ∧ take046_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take046_1 w) = mass w / 2 := by
    norm_num [mass, take046_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ (-(cut47 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut48 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap2 : ∀ i, 0 ≤ take046_2 w i ∧ take046_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take046_2 w) = mass w / 2 := by
    norm_num [mass, take046_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut48 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap3 : ∀ i, 0 ≤ take046_3 w i ∧ take046_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take046_3 w) = mass w / 2 := by
    norm_num [mass, take046_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap4 : ∀ i, 0 ≤ take046_4 w i ∧ take046_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take046_4 w) = mass w / 2 := by
    norm_num [mass, take046_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap5 : ∀ i, 0 ≤ take046_5 w i ∧ take046_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take046_5 w) = mass w / 2 := by
    norm_num [mass, take046_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut46 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut47 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48] ; ring
  have cap6 : ∀ i, 0 ≤ take046_6 w i ∧ take046_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take046_6 w) = mass w / 2 := by
    norm_num [mass, take046_6] ; ring
  have square0 : 0 ≤ (67 / 25000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-(w 3)) + ((-2) * (w 4) + 3 * (w 5)))) + (((-(w 6)) + (2 * (w 7) + (-(w 8)))) + (2 * (w 9) + ((-(w 10)) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((2999 / 50000 : ℝ) * (energy (take046_0 w)) + ((4247 / 100000 : ℝ) * (energy (take046_1 w)) + (14271 / 100000 : ℝ) * (energy (take046_2 w)))) + (((309 / 20000 : ℝ) * (energy (take046_3 w)) + (30447 / 100000 : ℝ) * (energy (take046_4 w))) + ((38791 / 100000 : ℝ) * (energy (take046_5 w)) + (4701 / 100000 : ℝ) * (energy (take046_6 w))))) := by
    calc
      0 ≤ ((((((((1529 / 100000 : ℝ) * ((w 2) * (f9 w)) + (2017 / 12500 : ℝ) * ((w 2) * ((-(cut0 w))))) + ((3483 / 100000 : ℝ) * ((w 2) * (cut48 w)) + ((24391 / 100000 : ℝ) * ((w 4) * (cut48 w)) + (2239 / 4000 : ℝ) * ((w 5) * (f12 w))))) + (((39027 / 100000 : ℝ) * ((w 6) * (cut45 w)) + (531 / 12500 : ℝ) * ((w 6) * (cut46 w))) + ((9079 / 100000 : ℝ) * ((w 7) * (f13 w)) + ((19311 / 50000 : ℝ) * ((w 10) * (f10 w)) + (2387 / 20000 : ℝ) * ((w 10) * (f13 w)))))) + ((((1427 / 5000 : ℝ) * ((w 10) * (f17 w)) + (2671 / 100000 : ℝ) * ((w 10) * (f20 w))) + ((21567 / 100000 : ℝ) * ((w 10) * (cut48 w)) + ((2571 / 20000 : ℝ) * ((f0 w) * (f6 w)) + (531 / 50000 : ℝ) * ((f1 w) * (f6 w))))) + (((1541 / 10000 : ℝ) * ((f1 w) * (f10 w)) + ((28337 / 100000 : ℝ) * ((f2 w) * (f2 w)) + (5223 / 20000 : ℝ) * ((f2 w) * (f3 w)))) + ((17479 / 100000 : ℝ) * ((f2 w) * (f5 w)) + ((11129 / 50000 : ℝ) * ((f2 w) * (f8 w)) + (3213 / 12500 : ℝ) * ((f2 w) * (f9 w))))))) + (((((3137 / 20000 : ℝ) * ((f2 w) * (f12 w)) + (17023 / 50000 : ℝ) * ((f2 w) * (f13 w))) + ((737 / 100000 : ℝ) * ((f2 w) * (f15 w)) + ((8597 / 100000 : ℝ) * ((f2 w) * (f19 w)) + (37953 / 100000 : ℝ) * ((f2 w) * (cut45 w))))) + (((15377 / 100000 : ℝ) * ((f2 w) * (cut46 w)) + (4393 / 100000 : ℝ) * ((f3 w) * (f12 w))) + ((2471 / 12500 : ℝ) * ((f3 w) * ((-(cut0 w)))) + ((17489 / 50000 : ℝ) * ((f3 w) * (cut48 w)) + (12889 / 100000 : ℝ) * ((f4 w) * (f7 w)))))) + ((((401 / 4000 : ℝ) * ((f4 w) * (f10 w)) + (139 / 12500 : ℝ) * ((f4 w) * ((-(cut0 w))))) + ((6281 / 100000 : ℝ) * ((f4 w) * (cut48 w)) + ((8589 / 100000 : ℝ) * ((f5 w) * (f6 w)) + (12603 / 100000 : ℝ) * ((f5 w) * (f7 w))))) + (((449 / 25000 : ℝ) * ((f5 w) * (f10 w)) + ((5339 / 50000 : ℝ) * ((f5 w) * (cut48 w)) + (5137 / 100000 : ℝ) * ((f6 w) * (f6 w)))) + ((1613 / 25000 : ℝ) * ((f6 w) * (f7 w)) + ((2039 / 20000 : ℝ) * ((f6 w) * (f8 w)) + (323 / 10000 : ℝ) * ((f6 w) * ((-(cut0 w)))))))))) + ((((((1453 / 100000 : ℝ) * ((f6 w) * (cut45 w)) + (341 / 100000 : ℝ) * ((f6 w) * (cut46 w))) + ((10879 / 100000 : ℝ) * ((f6 w) * ((-(cut47 w)))) + ((5329 / 100000 : ℝ) * ((f7 w) * (f7 w)) + (8027 / 100000 : ℝ) * ((f7 w) * (f10 w))))) + (((11493 / 50000 : ℝ) * ((f7 w) * (f13 w)) + (21 / 250 : ℝ) * ((f7 w) * (cut45 w))) + ((6519 / 100000 : ℝ) * ((f7 w) * (cut48 w)) + ((16811 / 50000 : ℝ) * ((f8 w) * (cut45 w)) + (1401 / 50000 : ℝ) * ((f9 w) * (f15 w)))))) + ((((8007 / 100000 : ℝ) * ((f9 w) * (f20 w)) + (1651 / 25000 : ℝ) * ((f9 w) * (cut45 w))) + ((20153 / 100000 : ℝ) * ((f9 w) * (cut46 w)) + ((5807 / 50000 : ℝ) * ((f10 w) * (f10 w)) + (45331 / 100000 : ℝ) * ((f10 w) * ((-(cut0 w))))))) + (((1231 / 25000 : ℝ) * ((f10 w) * (cut45 w)) + ((753 / 4000 : ℝ) * ((f10 w) * (cut46 w)) + (1609 / 6250 : ℝ) * ((f12 w) * (f14 w)))) + ((4359 / 100000 : ℝ) * ((f12 w) * (f15 w)) + ((137 / 20000 : ℝ) * ((f12 w) * (cut46 w)) + (6277 / 100000 : ℝ) * ((f13 w) * (f14 w))))))) + (((((27273 / 100000 : ℝ) * ((f13 w) * (f17 w)) + (9133 / 100000 : ℝ) * ((f13 w) * ((-(cut47 w))))) + ((11493 / 50000 : ℝ) * ((f13 w) * (cut48 w)) + ((3621 / 100000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (22499 / 100000 : ℝ) * ((f15 w) * (f18 w))))) + (((743 / 6250 : ℝ) * ((f16 w) * (cut45 w)) + ((1 / 2000 : ℝ) * ((f16 w) * (cut46 w)) + (13979 / 50000 : ℝ) * ((f17 w) * (cut46 w)))) + ((3103 / 25000 : ℝ) * ((f18 w) * (f20 w)) + ((5711 / 50000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (1117 / 10000 : ℝ) * (((-(cut0 w))) * (cut46 w)))))) + ((((267 / 3125 : ℝ) * ((cut45 w) * ((-(cut47 w)))) + (20131 / 50000 : ℝ) * ((cut45 w) * (cut48 w))) + ((11699 / 100000 : ℝ) * ((cut46 w) * (cut48 w)) + ((2171 / 100000 : ℝ) * ((cut48 w) * (cut48 w)) + (67 / 25000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + (-(w 2)))) + ((-(w 3)) + ((-2) * (w 4) + 3 * (w 5)))) + (((-(w 6)) + (2 * (w 7) + (-(w 8)))) + (2 * (w 9) + ((-(w 10)) + (-4) * (w 11)))))) ^ 2)))) + (((267 / 3200000 : ℝ) * (w 0 * w 0) + ((267 / 1600000 : ℝ) * (w 0 * w 1) + (207 / 1600000 : ℝ) * (w 0 * w 2))) + ((199 / 1600000 : ℝ) * (w 0 * w 3) + ((181 / 1600000 : ℝ) * (w 0 * w 4) + (53 / 320000 : ℝ) * (w 0 * w 5)))))))) + (((((((193 / 1600000 : ℝ) * (w 0 * w 6) + (251 / 1600000 : ℝ) * (w 0 * w 7)) + ((39 / 320000 : ℝ) * (w 0 * w 8) + ((269 / 1600000 : ℝ) * (w 0 * w 9) + (193 / 1600000 : ℝ) * (w 0 * w 10)))) + (((139 / 1600000 : ℝ) * (w 0 * w 11) + (207 / 1600000 : ℝ) * (w 0 * w 12)) + ((267 / 3200000 : ℝ) * (w 1 * w 1) + ((207 / 1600000 : ℝ) * (w 1 * w 2) + (199 / 1600000 : ℝ) * (w 1 * w 3))))) + ((((181 / 1600000 : ℝ) * (w 1 * w 4) + (53 / 320000 : ℝ) * (w 1 * w 5)) + ((209 / 1600000 : ℝ) * (w 1 * w 6) + ((251 / 1600000 : ℝ) * (w 1 * w 7) + (39 / 320000 : ℝ) * (w 1 * w 8)))) + (((269 / 1600000 : ℝ) * (w 1 * w 9) + ((193 / 1600000 : ℝ) * (w 1 * w 10) + (139 / 1600000 : ℝ) * (w 1 * w 11))) + ((207 / 1600000 : ℝ) * (w 1 * w 12) + ((243 / 3200000 : ℝ) * (w 2 * w 2) + (47 / 320000 : ℝ) * (w 2 * w 3)))))) + (((((233 / 1600000 : ℝ) * (w 2 * w 4) + (189 / 1600000 : ℝ) * (w 2 * w 5)) + ((213 / 1600000 : ℝ) * (w 2 * w 6) + ((191 / 1600000 : ℝ) * (w 2 * w 7) + (231 / 1600000 : ℝ) * (w 2 * w 8)))) + (((193 / 1600000 : ℝ) * (w 2 * w 9) + (229 / 1600000 : ℝ) * (w 2 * w 10)) + ((239 / 1600000 : ℝ) * (w 2 * w 11) + ((243 / 1600000 : ℝ) * (w 2 * w 12) + (227 / 3200000 : ℝ) * (w 3 * w 3))))) + ((((9 / 64000 : ℝ) * (w 3 * w 4) + (197 / 1600000 : ℝ) * (w 3 * w 5)) + ((221 / 1600000 : ℝ) * (w 3 * w 6) + ((199 / 1600000 : ℝ) * (w 3 * w 7) + (239 / 1600000 : ℝ) * (w 3 * w 8)))) + (((201 / 1600000 : ℝ) * (w 3 * w 9) + ((237 / 1600000 : ℝ) * (w 3 * w 10) + (247 / 1600000 : ℝ) * (w 3 * w 11))) + ((47 / 320000 : ℝ) * (w 3 * w 12) + ((51 / 640000 : ℝ) * (w 4 * w 4) + (163 / 1600000 : ℝ) * (w 4 * w 5))))))) + ((((((251 / 1600000 : ℝ) * (w 4 * w 6) + (181 / 1600000 : ℝ) * (w 4 * w 7)) + ((253 / 1600000 : ℝ) * (w 4 * w 8) + ((167 / 1600000 : ℝ) * (w 4 * w 9) + (251 / 1600000 : ℝ) * (w 4 * w 10)))) + (((293 / 1600000 : ℝ) * (w 4 * w 11) + (249 / 1600000 : ℝ) * (w 4 * w 12)) + ((327 / 3200000 : ℝ) * (w 5 * w 5) + ((207 / 1600000 : ℝ) * (w 5 * w 6) + (297 / 1600000 : ℝ) * (w 5 * w 7))))) + ((((193 / 1600000 : ℝ) * (w 5 * w 8) + (267 / 1600000 : ℝ) * (w 5 * w 9)) + ((207 / 1600000 : ℝ) * (w 5 * w 10) + ((121 / 1600000 : ℝ) * (w 5 * w 11) + (221 / 1600000 : ℝ) * (w 5 * w 12)))) + (((247 / 3200000 : ℝ) * (w 6 * w 6) + ((9 / 64000 : ℝ) * (w 6 * w 7) + (233 / 1600000 : ℝ) * (w 6 * w 8))) + ((179 / 1600000 : ℝ) * (w 6 * w 9) + ((247 / 1600000 : ℝ) * (w 6 * w 10) + (273 / 1600000 : ℝ) * (w 6 * w 11)))))) + (((((213 / 1600000 : ℝ) * (w 6 * w 12) + (267 / 3200000 : ℝ) * (w 7 * w 7)) + ((39 / 320000 : ℝ) * (w 7 * w 8) + ((253 / 1600000 : ℝ) * (w 7 * w 9) + (209 / 1600000 : ℝ) * (w 7 * w 10)))) + (((31 / 320000 : ℝ) * (w 7 * w 11) + ((223 / 1600000 : ℝ) * (w 7 * w 12) + (219 / 3200000 : ℝ) * (w 8 * w 8))) + ((197 / 1600000 : ℝ) * (w 8 * w 9) + ((249 / 1600000 : ℝ) * (w 8 * w 10) + (259 / 1600000 : ℝ) * (w 8 * w 11))))) + ((((43 / 320000 : ℝ) * (w 8 * w 12) + (271 / 3200000 : ℝ) * (w 9 * w 9)) + ((163 / 1600000 : ℝ) * (w 9 * w 10) + ((157 / 1600000 : ℝ) * (w 9 * w 11) + (9 / 64000 : ℝ) * (w 9 * w 12)))) + (((40183 / 3200000 : ℝ) * (w 10 * w 10) + ((241 / 1600000 : ℝ) * (w 10 * w 11) + (49 / 320000 : ℝ) * (w 10 * w 12))) + ((79 / 640000 : ℝ) * (w 11 * w 11) + ((207 / 1600000 : ℝ) * (w 11 * w 12) + (211 / 3200000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (mul_nonneg (by norm_num) (mul_nonneg h2 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h38)) (mul_nonneg (by norm_num) (mul_nonneg h5 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h10 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h10 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (mul_nonneg (by norm_num) (mul_nonneg h14 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h16 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (mul_nonneg (by norm_num) (mul_nonneg h17 h20)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h28)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h25 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h34 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) square0))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, take046_0, take046_1, take046_2, take046_3, take046_4, take046_5, take046_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take046_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take046_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take046_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take046_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take046_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take046_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take046_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell046
end E128Session82f0.QFull
