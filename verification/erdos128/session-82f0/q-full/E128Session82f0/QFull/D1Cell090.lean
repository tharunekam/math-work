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

def take090_0 (w : W) : W := fun i => match i.val with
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

def take090_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take090_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take090_3 (w : W) : W := fun i => match i.val with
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

def take090_4 (w : W) : W := fun i => match i.val with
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

def take090_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take090_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell090 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (_h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ cut92 w)
    (h43 : 0 ≤ cut93 w) : Good w := by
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
      0 ≤ (cut93 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap0 : ∀ i, 0 ≤ take090_0 w i ∧ take090_0 w i ≤ w i := by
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
  have mass0 : mass (take090_0 w) = mass w / 2 := by
    norm_num [mass, take090_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap1 : ∀ i, 0 ≤ take090_1 w i ∧ take090_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take090_1 w) = mass w / 2 := by
    norm_num [mass, take090_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap2 : ∀ i, 0 ≤ take090_2 w i ∧ take090_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take090_2 w) = mass w / 2 := by
    norm_num [mass, take090_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap3 : ∀ i, 0 ≤ take090_3 w i ∧ take090_3 w i ≤ w i := by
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
  have mass3 : mass (take090_3 w) = mass w / 2 := by
    norm_num [mass, take090_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut93 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap4 : ∀ i, 0 ≤ take090_4 w i ∧ take090_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take090_4 w) = mass w / 2 := by
    norm_num [mass, take090_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap5 : ∀ i, 0 ≤ take090_5 w i ∧ take090_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take090_5 w) = mass w / 2 := by
    norm_num [mass, take090_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((2 / 3 : ℝ) * (f1 w) + (1 / 3 : ℝ) * (f2 w)) + ((1 / 3 : ℝ) * (f3 w) + (1 / 3 : ℝ) * (f5 w))) + (((1 / 3 : ℝ) * (f6 w) + (1 / 3 : ℝ) * (f13 w)) + ((1 / 3 : ℝ) * (f19 w) + ((1 / 3 : ℝ) * (cut84 w) + (2 / 3 : ℝ) * (cut93 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93] ; ring
  have cap6 : ∀ i, 0 ≤ take090_6 w i ∧ take090_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take090_6 w) = mass w / 2 := by
    norm_num [mass, take090_6] ; ring
  have square0 : 0 ≤ (1279 / 100000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + w 6) + (w 7 + ((-(w 8)) + (-(w 9))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (33 / 50000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 2) + 4 * (w 3))) + (3 * (w 4) + (4 * (w 5) + (-3) * (w 6)))) + (((-(w 7)) + ((-3) * (w 8) + (-5) * (w 9))) + ((-8) * (w 10) + (w 11 + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (1 / 4000 : ℝ) * (((((3 * (w 0) + (-5) * (w 1)) + (5 * (w 2) + (w 4 + (-5) * (w 5)))) + ((5 * (w 8) + (-6) * (w 9)) + ((-(w 10)) + (3 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (731 / 100000 : ℝ) * ((((w 0 + ((-2) * (w 1) + 2 * (w 2))) + (((-2) * (w 5) + 2 * (w 8)) + ((-2) * (w 9) + w 11)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (57 / 50000 : ℝ) * (((((8 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-6) * (w 3) + (7 * (w 4) + (-5) * (w 5)))) + ((4 * (w 6) + ((-5) * (w 7) + w 8)) + ((7 * (w 9) + (-(w 10))) + ((-7) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((2039 / 20000 : ℝ) * (energy (take090_0 w)) + ((12981 / 100000 : ℝ) * (energy (take090_1 w)) + (14971 / 100000 : ℝ) * (energy (take090_2 w)))) + (((14879 / 100000 : ℝ) * (energy (take090_3 w)) + (34879 / 100000 : ℝ) * (energy (take090_4 w))) + ((241 / 6250 : ℝ) * (energy (take090_5 w)) + (8239 / 100000 : ℝ) * (energy (take090_6 w))))) := by
    calc
      0 ≤ ((((((((951 / 100000 : ℝ) * ((w 2) * (f0 w)) + (19973 / 100000 : ℝ) * ((w 2) * (f9 w))) + ((4313 / 100000 : ℝ) * ((w 2) * (cut88 w)) + ((419 / 4000 : ℝ) * ((w 5) * (f0 w)) + (14041 / 100000 : ℝ) * ((w 5) * (f9 w))))) + (((329 / 50000 : ℝ) * ((w 5) * (f12 w)) + (1893 / 10000 : ℝ) * ((w 5) * ((-(cut85 w))))) + ((6081 / 100000 : ℝ) * ((w 10) * (f8 w)) + ((1089 / 3125 : ℝ) * ((w 12) * (cut93 w)) + (109 / 100000 : ℝ) * ((f0 w) * (cut84 w)))))) + ((((3009 / 100000 : ℝ) * ((f0 w) * (cut92 w)) + (633 / 4000 : ℝ) * ((f1 w) * (f2 w))) + ((4337 / 50000 : ℝ) * ((f1 w) * (f6 w)) + ((15773 / 100000 : ℝ) * ((f1 w) * (f18 w)) + (241 / 20000 : ℝ) * ((f1 w) * (f20 w))))) + (((2607 / 50000 : ℝ) * ((f1 w) * ((-(cut45 w)))) + ((846 / 3125 : ℝ) * ((f1 w) * (cut93 w)) + (19211 / 50000 : ℝ) * ((f2 w) * (f3 w)))) + ((6927 / 50000 : ℝ) * ((f2 w) * (f4 w)) + ((31131 / 100000 : ℝ) * ((f2 w) * (f6 w)) + (1307 / 50000 : ℝ) * ((f2 w) * (f8 w))))))) + (((((36503 / 100000 : ℝ) * ((f2 w) * (f10 w)) + (1537 / 10000 : ℝ) * ((f2 w) * (f16 w))) + ((1673 / 50000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((5687 / 100000 : ℝ) * ((f2 w) * ((-(cut76 w)))) + (349 / 25000 : ℝ) * ((f2 w) * (cut84 w))))) + (((1539 / 10000 : ℝ) * ((f2 w) * ((-(cut89 w)))) + ((181 / 100000 : ℝ) * ((f3 w) * (f6 w)) + (6201 / 100000 : ℝ) * ((f3 w) * (f13 w)))) + ((6497 / 100000 : ℝ) * ((f3 w) * (f19 w)) + ((667 / 50000 : ℝ) * ((f3 w) * (f20 w)) + (4453 / 50000 : ℝ) * ((f4 w) * (f18 w)))))) + ((((5869 / 50000 : ℝ) * ((f4 w) * (f19 w)) + (827 / 50000 : ℝ) * ((f4 w) * (cut88 w))) + ((4377 / 100000 : ℝ) * ((f5 w) * (f10 w)) + ((7633 / 50000 : ℝ) * ((f5 w) * (f18 w)) + (1163 / 20000 : ℝ) * ((f5 w) * (f20 w))))) + (((11117 / 50000 : ℝ) * ((f5 w) * (cut93 w)) + ((633 / 10000 : ℝ) * ((f6 w) * (f7 w)) + (3171 / 50000 : ℝ) * ((f6 w) * (f8 w)))) + ((4881 / 100000 : ℝ) * ((f6 w) * (f16 w)) + ((2177 / 50000 : ℝ) * ((f7 w) * (f15 w)) + (1 / 3125 : ℝ) * ((f7 w) * (f18 w)))))))) + ((((((3331 / 20000 : ℝ) * ((f7 w) * (f19 w)) + (10883 / 100000 : ℝ) * ((f7 w) * (f20 w))) + ((201 / 10000 : ℝ) * ((f7 w) * (cut92 w)) + ((753 / 100000 : ℝ) * ((f8 w) * (f12 w)) + (866 / 3125 : ℝ) * ((f8 w) * (f18 w))))) + (((23583 / 100000 : ℝ) * ((f8 w) * (f19 w)) + (1533 / 100000 : ℝ) * ((f8 w) * (f20 w))) + ((377 / 2500 : ℝ) * ((f8 w) * ((-(cut45 w)))) + ((4717 / 20000 : ℝ) * ((f8 w) * (cut88 w)) + (11723 / 50000 : ℝ) * ((f8 w) * (cut93 w)))))) + ((((117 / 1000 : ℝ) * ((f9 w) * (f17 w)) + (2161 / 20000 : ℝ) * ((f9 w) * (f19 w))) + ((967 / 25000 : ℝ) * ((f9 w) * ((-(cut89 w)))) + ((9011 / 50000 : ℝ) * ((f9 w) * (cut92 w)) + (10669 / 100000 : ℝ) * ((f9 w) * (cut93 w))))) + (((193 / 2500 : ℝ) * ((f10 w) * (f13 w)) + ((2753 / 10000 : ℝ) * ((f10 w) * (f18 w)) + (2327 / 100000 : ℝ) * ((f10 w) * (cut92 w)))) + ((883 / 2000 : ℝ) * ((f10 w) * (cut93 w)) + ((9 / 5000 : ℝ) * ((f12 w) * (f13 w)) + (1479 / 25000 : ℝ) * ((f12 w) * (cut84 w))))))) + (((((959 / 10000 : ℝ) * ((f13 w) * (f16 w)) + (2009 / 25000 : ℝ) * ((f13 w) * (cut84 w))) + ((463 / 25000 : ℝ) * ((f16 w) * (f16 w)) + ((1789 / 100000 : ℝ) * ((f16 w) * (f19 w)) + (99 / 25000 : ℝ) * ((f18 w) * (f18 w))))) + (((10573 / 50000 : ℝ) * ((f19 w) * ((-(cut0 w)))) + ((303 / 50000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + (1213 / 20000 : ℝ) * (((-(cut0 w))) * (cut92 w)))) + ((1401 / 100000 : ℝ) * (((-(cut0 w))) * (cut93 w)) + ((2981 / 25000 : ℝ) * ((cut84 w) * (cut84 w)) + (5699 / 100000 : ℝ) * (((-(cut85 w))) * (cut92 w)))))) + ((((4967 / 100000 : ℝ) * (((-(cut85 w))) * (cut93 w)) + (263 / 5000 : ℝ) * ((cut93 w) * (cut93 w))) + ((1279 / 100000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + w 6) + (w 7 + ((-(w 8)) + (-(w 9))))))) ^ 2) + ((33 / 50000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 2) + 4 * (w 3))) + (3 * (w 4) + (4 * (w 5) + (-3) * (w 6)))) + (((-(w 7)) + ((-3) * (w 8) + (-5) * (w 9))) + ((-8) * (w 10) + (w 11 + 3 * (w 12)))))) ^ 2) + (1 / 4000 : ℝ) * (((((3 * (w 0) + (-5) * (w 1)) + (5 * (w 2) + (w 4 + (-5) * (w 5)))) + ((5 * (w 8) + (-6) * (w 9)) + ((-(w 10)) + (3 * (w 11) + w 12))))) ^ 2)))) + (((731 / 100000 : ℝ) * ((((w 0 + ((-2) * (w 1) + 2 * (w 2))) + (((-2) * (w 5) + 2 * (w 8)) + ((-2) * (w 9) + w 11)))) ^ 2) + ((57 / 50000 : ℝ) * (((((8 * (w 0) + ((-(w 1)) + (-2) * (w 2))) + ((-6) * (w 3) + (7 * (w 4) + (-5) * (w 5)))) + ((4 * (w 6) + ((-5) * (w 7) + w 8)) + ((7 * (w 9) + (-(w 10))) + ((-7) * (w 11) + 3 * (w 12)))))) ^ 2) + (149 / 400000 : ℝ) * (w 0 * w 0))) + ((213 / 400000 : ℝ) * (w 0 * w 1) + ((101 / 400000 : ℝ) * (w 0 * w 2) + (1 / 10000 : ℝ) * (w 0 * w 3)))))))) + (((((((119 / 160000 : ℝ) * (w 0 * w 4) + (23 / 80000 : ℝ) * (w 0 * w 5)) + ((277 / 400000 : ℝ) * (w 0 * w 6) + ((173 / 800000 : ℝ) * (w 0 * w 7) + (171 / 400000 : ℝ) * (w 0 * w 8)))) + (((159 / 160000 : ℝ) * (w 0 * w 9) + (103 / 200000 : ℝ) * (w 0 * w 10)) + ((11 / 400000 : ℝ) * (w 0 * w 11) + ((441 / 800000 : ℝ) * (w 0 * w 12) + (13 / 100000 : ℝ) * (w 1 * w 1))))) + ((((33 / 50000 : ℝ) * (w 1 * w 2) + (199 / 400000 : ℝ) * (w 1 * w 3)) + ((369 / 800000 : ℝ) * (w 1 * w 4) + ((61 / 200000 : ℝ) * (w 1 * w 5) + (9 / 20000 : ℝ) * (w 1 * w 6)))) + (((387 / 800000 : ℝ) * (w 1 * w 7) + ((131 / 200000 : ℝ) * (w 1 * w 8) + (137 / 800000 : ℝ) * (w 1 * w 9))) + ((173 / 400000 : ℝ) * (w 1 * w 10) + ((121 / 200000 : ℝ) * (w 1 * w 11) + (399 / 800000 : ℝ) * (w 1 * w 12)))))) + (((((3 / 20000 : ℝ) * (w 2 * w 2) + (23983 / 400000 : ℝ) * (w 2 * w 3)) + ((281 / 800000 : ℝ) * (w 2 * w 4) + ((29 / 40000 : ℝ) * (w 2 * w 5) + (1 / 2500 : ℝ) * (w 2 * w 6)))) + (((419 / 800000 : ℝ) * (w 2 * w 7) + ((9 / 40000 : ℝ) * (w 2 * w 8) + (481 / 800000 : ℝ) * (w 2 * w 9))) + ((197 / 400000 : ℝ) * (w 2 * w 10) + ((17 / 40000 : ℝ) * (w 2 * w 11) + (319 / 800000 : ℝ) * (w 2 * w 12))))) + ((((27 / 80000 : ℝ) * (w 3 * w 3) + (151 / 800000 : ℝ) * (w 3 * w 4)) + ((7661 / 400000 : ℝ) * (w 3 * w 5) + ((131 / 400000 : ℝ) * (w 3 * w 6) + (521 / 800000 : ℝ) * (w 3 * w 7)))) + (((169 / 400000 : ℝ) * (w 3 * w 8) + ((199 / 800000 : ℝ) * (w 3 * w 9) + (7 / 12500 : ℝ) * (w 3 * w 10))) + ((281 / 400000 : ℝ) * (w 3 * w 11) + ((269 / 800000 : ℝ) * (w 3 * w 12) + (297 / 800000 : ℝ) * (w 4 * w 4))))))) + ((((((213 / 800000 : ℝ) * (w 4 * w 5) + (513 / 800000 : ℝ) * (w 4 * w 6)) + ((51 / 200000 : ℝ) * (w 4 * w 7) + ((373 / 800000 : ℝ) * (w 4 * w 8) + (341 / 400000 : ℝ) * (w 4 * w 9)))) + (((371 / 800000 : ℝ) * (w 4 * w 10) + ((101 / 800000 : ℝ) * (w 4 * w 11) + (7 / 12500 : ℝ) * (w 4 * w 12))) + ((39 / 200000 : ℝ) * (w 5 * w 5) + ((67 / 200000 : ℝ) * (w 5 * w 6) + (503 / 800000 : ℝ) * (w 5 * w 7))))) + ((((2 / 3125 : ℝ) * (w 5 * w 8) + (37 / 800000 : ℝ) * (w 5 * w 9)) + ((203 / 400000 : ℝ) * (w 5 * w 10) + ((1 / 1250 : ℝ) * (w 5 * w 11) + (299 / 800000 : ℝ) * (w 5 * w 12)))) + (((13 / 50000 : ℝ) * (w 6 * w 6) + ((11 / 32000 : ℝ) * (w 6 * w 7) + (93 / 200000 : ℝ) * (w 6 * w 8))) + ((489 / 800000 : ℝ) * (w 6 * w 9) + ((153 / 400000 : ℝ) * (w 6 * w 10) + (61 / 200000 : ℝ) * (w 6 * w 11)))))) + (((((431 / 800000 : ℝ) * (w 6 * w 12) + (243 / 800000 : ℝ) * (w 7 * w 7)) + ((67 / 160000 : ℝ) * (w 7 * w 8) + ((47 / 200000 : ℝ) * (w 7 * w 9) + (389 / 800000 : ℝ) * (w 7 * w 10)))) + (((543 / 800000 : ℝ) * (w 7 * w 11) + ((149 / 400000 : ℝ) * (w 7 * w 12) + (27 / 200000 : ℝ) * (w 8 * w 8))) + ((573 / 800000 : ℝ) * (w 8 * w 9) + ((7 / 16000 : ℝ) * (w 8 * w 10) + (1 / 3125 : ℝ) * (w 8 * w 11))))) + ((((71 / 160000 : ℝ) * (w 8 * w 12) + (177 / 800000 : ℝ) * (w 9 * w 9)) + ((243 / 800000 : ℝ) * (w 9 * w 10) + ((229 / 800000 : ℝ) * (w 9 * w 11) + (67 / 100000 : ℝ) * (w 9 * w 12)))) + (((69 / 400000 : ℝ) * (w 10 * w 10) + ((219 / 400000 : ℝ) * (w 10 * w 11) + (77 / 160000 : ℝ) * (w 10 * w 12))) + ((69 / 200000 : ℝ) * (w 11 * w 11) + ((243 / 800000 : ℝ) * (w 11 * w 12) + (191 / 800000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h13)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h13)) (mul_nonneg (by norm_num) (mul_nonneg h5 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h5 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h43)) (mul_nonneg (by norm_num) (mul_nonneg h13 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h42)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h31)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h31)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h28)) (mul_nonneg (by norm_num) (mul_nonneg h20 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (mul_nonneg (by norm_num) (mul_nonneg h21 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h30)) (mul_nonneg (by norm_num) (mul_nonneg h22 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h26)) (mul_nonneg (by norm_num) (mul_nonneg h25 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h29)) (mul_nonneg (by norm_num) (mul_nonneg h26 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h38 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h43)) (mul_nonneg (by norm_num) (mul_nonneg h43 h43))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg square4 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut93, take090_0, take090_1, take090_2, take090_3, take090_4, take090_5, take090_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take090_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take090_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take090_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take090_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take090_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take090_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take090_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell090
end E128Session82f0.QFull
