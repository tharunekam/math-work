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

def take062_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take062_1 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))

def take062_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take062_3 (w : W) : W := fun i => match i.val with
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

def take062_4 (w : W) : W := fun i => match i.val with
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

def take062_5 (w : W) : W := fun i => match i.val with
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

def take062_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take062_7 (w : W) : W := fun i => match i.val with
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

theorem cell062 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h37 : 0 ≤ cut63 w)
    (h38 : 0 ≤ cut64 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ cut64 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap0 : ∀ i, 0 ≤ take062_0 w i ∧ take062_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take062_0 w) = mass w / 2 := by
    norm_num [mass, take062_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (cut45 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap1 : ∀ i, 0 ≤ take062_1 w i ∧ take062_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take062_1 w) = mass w / 2 := by
    norm_num [mass, take062_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11))) := by
    calc
      0 ≤ cut63 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 9) + (w 10 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f13 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * ((-(cut46 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap2 : ∀ i, 0 ≤ take062_2 w i ∧ take062_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take062_2 w) = mass w / 2 := by
    norm_num [mass, take062_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut63 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap3 : ∀ i, 0 ≤ take062_3 w i ∧ take062_3 w i ≤ w i := by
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
  have mass3 : mass (take062_3 w) = mass w / 2 := by
    norm_num [mass, take062_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f13 w)) + ((1 / 2 : ℝ) * (f14 w) + ((1 / 2 : ℝ) * (f15 w) + (1 / 2 : ℝ) * (cut45 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap4 : ∀ i, 0 ≤ take062_4 w i ∧ take062_4 w i ≤ w i := by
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
  have mass4 : mass (take062_4 w) = mass w / 2 := by
    norm_num [mass, take062_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap5 : ∀ i, 0 ≤ take062_5 w i ∧ take062_5 w i ≤ w i := by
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
  have mass5 : mass (take062_5 w) = mass w / 2 := by
    norm_num [mass, take062_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut46 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap6 : ∀ i, 0 ≤ take062_6 w i ∧ take062_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take062_6 w) = mass w / 2 := by
    norm_num [mass, take062_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut64 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64] ; ring
  have cap7 : ∀ i, 0 ≤ take062_7 w i ∧ take062_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take062_7 w) = mass w / 2 := by
    norm_num [mass, take062_7] ; ring
  have square0 : 0 ≤ (677 / 1000000 : ℝ) * (((((5 * (w 1) + (-8) * (w 2)) + ((-(w 4)) + (7 * (w 5) + (-7) * (w 6)))) + ((2 * (w 7) + 5 * (w 9)) + ((-3) * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (883 / 1000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 6 * (w 2))) + ((-(w 3)) + ((-5) * (w 4) + w 5))) + ((4 * (w 6) + (2 * (w 7) + (-5) * (w 8))) + ((w 9 + w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (61 / 500000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-3) * (w 4) + w 5))) + ((2 * (w 6) + (w 7 + (-2) * (w 8))) + (w 9 + (w 10 + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((8167 / 100000 : ℝ) * (energy (take062_0 w)) + (36081 / 1000000 : ℝ) * (energy (take062_1 w))) + ((53593 / 500000 : ℝ) * (energy (take062_2 w)) + (65301 / 500000 : ℝ) * (energy (take062_3 w)))) + (((218499 / 1000000 : ℝ) * (energy (take062_4 w)) + (213923 / 1000000 : ℝ) * (energy (take062_5 w))) + ((52391 / 500000 : ℝ) * (energy (take062_6 w)) + (107257 / 1000000 : ℝ) * (energy (take062_7 w))))) := by
    calc
      0 ≤ ((((((((84553 / 1000000 : ℝ) * ((w 1) * (cut45 w)) + (43853 / 500000 : ℝ) * ((w 2) * (f12 w))) + ((1499 / 62500 : ℝ) * ((w 4) * (f13 w)) + ((290673 / 1000000 : ℝ) * ((w 5) * (f12 w)) + (23861 / 200000 : ℝ) * ((w 6) * (f13 w))))) + (((12081 / 200000 : ℝ) * ((w 10) * (f6 w)) + (11263 / 500000 : ℝ) * ((w 10) * (f15 w))) + ((69819 / 500000 : ℝ) * ((w 10) * (f20 w)) + ((112863 / 500000 : ℝ) * ((w 10) * (cut45 w)) + (42809 / 1000000 : ℝ) * ((f0 w) * (f2 w)))))) + ((((6711 / 1000000 : ℝ) * ((f1 w) * (f6 w)) + (247251 / 1000000 : ℝ) * ((f2 w) * (f2 w))) + ((69319 / 250000 : ℝ) * ((f2 w) * (f5 w)) + ((166293 / 1000000 : ℝ) * ((f2 w) * (f9 w)) + (59 / 625 : ℝ) * ((f2 w) * (f13 w))))) + (((30503 / 200000 : ℝ) * ((f2 w) * (f14 w)) + ((19997 / 200000 : ℝ) * ((f2 w) * (f15 w)) + (271523 / 1000000 : ℝ) * ((f2 w) * (f16 w)))) + ((50619 / 250000 : ℝ) * ((f2 w) * (f18 w)) + ((8617 / 1000000 : ℝ) * ((f2 w) * (f19 w)) + (8027 / 25000 : ℝ) * ((f2 w) * (cut45 w))))))) + (((((218423 / 500000 : ℝ) * ((f2 w) * ((-(cut46 w)))) + (4577 / 500000 : ℝ) * ((f3 w) * (f7 w))) + ((4777 / 1000000 : ℝ) * ((f3 w) * (f13 w)) + ((353539 / 1000000 : ℝ) * ((f3 w) * (cut63 w)) + (53029 / 1000000 : ℝ) * ((f4 w) * (f7 w))))) + (((19777 / 1000000 : ℝ) * ((f4 w) * (f10 w)) + ((32683 / 1000000 : ℝ) * ((f4 w) * ((-(cut46 w)))) + (8631 / 62500 : ℝ) * ((f5 w) * (f6 w)))) + ((256217 / 1000000 : ℝ) * ((f5 w) * (f10 w)) + ((91441 / 1000000 : ℝ) * ((f5 w) * (f16 w)) + (149071 / 1000000 : ℝ) * ((f5 w) * ((-(cut46 w)))))))) + ((((1542 / 15625 : ℝ) * ((f5 w) * (cut63 w)) + (77201 / 1000000 : ℝ) * ((f5 w) * (cut64 w))) + ((27797 / 1000000 : ℝ) * ((f6 w) * (f7 w)) + ((15683 / 500000 : ℝ) * ((f6 w) * (f9 w)) + (13653 / 1000000 : ℝ) * ((f6 w) * (f12 w))))) + (((39409 / 500000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + ((33239 / 500000 : ℝ) * ((f6 w) * (cut45 w)) + (10671 / 200000 : ℝ) * ((f6 w) * ((-(cut46 w)))))) + ((1327 / 20000 : ℝ) * ((f7 w) * (f7 w)) + ((133517 / 1000000 : ℝ) * ((f7 w) * (f10 w)) + (837 / 12500 : ℝ) * ((f7 w) * ((-(cut46 w)))))))))) + ((((((31073 / 500000 : ℝ) * ((f8 w) * (f13 w)) + (3973 / 200000 : ℝ) * ((f9 w) * (f20 w))) + ((3651 / 20000 : ℝ) * ((f9 w) * (cut63 w)) + ((7339 / 125000 : ℝ) * ((f10 w) * ((-(cut0 w)))) + (34343 / 250000 : ℝ) * ((f10 w) * ((-(cut46 w))))))) + (((13797 / 500000 : ℝ) * ((f10 w) * (cut63 w)) + (25697 / 250000 : ℝ) * ((f12 w) * (f13 w))) + ((29451 / 200000 : ℝ) * ((f12 w) * (f14 w)) + ((16341 / 200000 : ℝ) * ((f12 w) * (f20 w)) + (266013 / 1000000 : ℝ) * ((f12 w) * (cut45 w)))))) + ((((47139 / 1000000 : ℝ) * ((f13 w) * (f16 w)) + (220359 / 1000000 : ℝ) * ((f13 w) * (f17 w))) + ((7757 / 100000 : ℝ) * ((f13 w) * ((-(cut46 w)))) + ((23121 / 250000 : ℝ) * ((f13 w) * (cut63 w)) + (18113 / 100000 : ℝ) * ((f13 w) * (cut64 w))))) + (((1543 / 125000 : ℝ) * ((f14 w) * ((-(cut46 w)))) + ((184517 / 1000000 : ℝ) * ((f14 w) * (cut63 w)) + (267393 / 1000000 : ℝ) * ((f15 w) * (f18 w)))) + ((222 / 15625 : ℝ) * ((f15 w) * (cut45 w)) + ((6621 / 125000 : ℝ) * ((f15 w) * (cut63 w)) + (643 / 40000 : ℝ) * ((f16 w) * (f18 w))))))) + (((((127241 / 500000 : ℝ) * ((f16 w) * (cut45 w)) + (837 / 20000 : ℝ) * ((f16 w) * (cut63 w))) + ((54727 / 500000 : ℝ) * ((f17 w) * (f18 w)) + ((155029 / 1000000 : ℝ) * ((f17 w) * (cut45 w)) + (273 / 500000 : ℝ) * ((f17 w) * (cut63 w))))) + (((15807 / 500000 : ℝ) * ((f18 w) * (f18 w)) + ((2221 / 250000 : ℝ) * ((f18 w) * (f20 w)) + (118857 / 500000 : ℝ) * ((f18 w) * (cut64 w)))) + ((2173 / 100000 : ℝ) * ((f19 w) * (cut63 w)) + ((104109 / 500000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (104033 / 1000000 : ℝ) * ((f20 w) * (cut63 w)))))) + ((((301843 / 1000000 : ℝ) * ((cut45 w) * ((-(cut46 w)))) + (94303 / 125000 : ℝ) * ((cut45 w) * (cut63 w))) + ((380031 / 1000000 : ℝ) * ((cut45 w) * (cut64 w)) + ((1212 / 15625 : ℝ) * ((cut63 w) * (cut64 w)) + (677 / 1000000 : ℝ) * (((((5 * (w 1) + (-8) * (w 2)) + ((-(w 4)) + (7 * (w 5) + (-7) * (w 6)))) + ((2 * (w 7) + 5 * (w 9)) + ((-3) * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2)))) + (((883 / 1000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 6 * (w 2))) + ((-(w 3)) + ((-5) * (w 4) + w 5))) + ((4 * (w 6) + (2 * (w 7) + (-5) * (w 8))) + ((w 9 + w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) + ((61 / 500000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-3) * (w 4) + w 5))) + ((2 * (w 6) + (w 7 + (-2) * (w 8))) + (w 9 + (w 10 + (-(w 11))))))) ^ 2) + (4451 / 64000000 : ℝ) * (w 0 * w 0))) + ((4771 / 32000000 : ℝ) * (w 0 * w 1) + ((4403 / 32000000 : ℝ) * (w 0 * w 2) + (4803 / 32000000 : ℝ) * (w 0 * w 3)))))))) + (((((((987 / 6400000 : ℝ) * (w 0 * w 4) + (4587 / 32000000 : ℝ) * (w 0 * w 5)) + ((4439 / 32000000 : ℝ) * (w 0 * w 6) + ((4559 / 32000000 : ℝ) * (w 0 * w 7) + (4943 / 32000000 : ℝ) * (w 0 * w 8)))) + (((947 / 6400000 : ℝ) * (w 0 * w 9) + (4607 / 32000000 : ℝ) * (w 0 * w 10)) + ((4783 / 32000000 : ℝ) * (w 0 * w 11) + ((4743 / 32000000 : ℝ) * (w 0 * w 12) + (5219 / 64000000 : ℝ) * (w 1 * w 1))))) + ((((791 / 6400000 : ℝ) * (w 1 * w 2) + (4707 / 32000000 : ℝ) * (w 1 * w 3)) + ((4551 / 32000000 : ℝ) * (w 1 * w 4) + ((1071 / 6400000 : ℝ) * (w 1 * w 5) + (3959 / 32000000 : ℝ) * (w 1 * w 6)))) + (((4879 / 32000000 : ℝ) * (w 1 * w 7) + ((4623 / 32000000 : ℝ) * (w 1 * w 8) + (5279 / 32000000 : ℝ) * (w 1 * w 9))) + ((4383 / 32000000 : ℝ) * (w 1 * w 10) + ((4239 / 32000000 : ℝ) * (w 1 * w 11) + (4871 / 32000000 : ℝ) * (w 1 * w 12)))))) + (((((1127 / 12800000 : ℝ) * (w 2 * w 2) + (4723 / 32000000 : ℝ) * (w 2 * w 3)) + ((5047 / 32000000 : ℝ) * (w 2 * w 4) + ((3547 / 32000000 : ℝ) * (w 2 * w 5) + (5607 / 32000000 : ℝ) * (w 2 * w 6)))) + (((4287 / 32000000 : ℝ) * (w 2 * w 7) + ((4991 / 32000000 : ℝ) * (w 2 * w 8) + (3887 / 32000000 : ℝ) * (w 2 * w 9))) + ((3976047 / 32000000 : ℝ) * (w 2 * w 10) + ((5567 / 32000000 : ℝ) * (w 2 * w 11) + (7 / 51200 : ℝ) * (w 2 * w 12))))) + ((((4643 / 64000000 : ℝ) * (w 3 * w 3) + (4583 / 32000000 : ℝ) * (w 3 * w 4)) + ((943 / 6400000 : ℝ) * (w 3 * w 5) + ((4759 / 32000000 : ℝ) * (w 3 * w 6) + (4719 / 32000000 : ℝ) * (w 3 * w 7)))) + (((4687 / 32000000 : ℝ) * (w 3 * w 8) + ((947 / 6400000 : ℝ) * (w 3 * w 9) + (4703 / 32000000 : ℝ) * (w 3 * w 10))) + ((4719 / 32000000 : ℝ) * (w 3 * w 11) + ((923 / 6400000 : ℝ) * (w 3 * w 12) + (4523 / 64000000 : ℝ) * (w 4 * w 4))))))) + ((((((931 / 6400000 : ℝ) * (w 4 * w 5) + (5051 / 32000000 : ℝ) * (w 4 * w 6)) + ((4787 / 32000000 : ℝ) * (w 4 * w 7) + ((4499 / 32000000 : ℝ) * (w 4 * w 8) + (4611 / 32000000 : ℝ) * (w 4 * w 9)))) + (((967 / 6400000 : ℝ) * (w 4 * w 10) + ((951 / 6400000 : ℝ) * (w 4 * w 11) + (4587 / 32000000 : ℝ) * (w 4 * w 12))) + ((5747 / 64000000 : ℝ) * (w 5 * w 5) + ((3743 / 32000000 : ℝ) * (w 5 * w 6) + (1003 / 6400000 : ℝ) * (w 5 * w 7))))) + ((((4759 / 32000000 : ℝ) * (w 5 * w 8) + (5319 / 32000000 : ℝ) * (w 5 * w 9)) + ((4327 / 32000000 : ℝ) * (w 5 * w 10) + ((3959 / 32000000 : ℝ) * (w 5 * w 11) + (5007 / 32000000 : ℝ) * (w 5 * w 12)))) + (((5579 / 64000000 : ℝ) * (w 6 * w 6) + ((4387 / 32000000 : ℝ) * (w 6 * w 7) + (4899 / 32000000 : ℝ) * (w 6 * w 8))) + ((3923 / 32000000 : ℝ) * (w 6 * w 9) + ((5139 / 32000000 : ℝ) * (w 6 * w 10) + (5411 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((4507 / 32000000 : ℝ) * (w 6 * w 12) + (959 / 12800000 : ℝ) * (w 7 * w 7)) + ((959 / 6400000 : ℝ) * (w 7 * w 8) + ((4843 / 32000000 : ℝ) * (w 7 * w 9) + (4587 / 32000000 : ℝ) * (w 7 * w 10)))) + (((179 / 1280000 : ℝ) * (w 7 * w 11) + ((4787 / 32000000 : ℝ) * (w 7 * w 12) + (179 / 2560000 : ℝ) * (w 8 * w 8))) + ((4747 / 32000000 : ℝ) * (w 8 * w 9) + ((4747 / 32000000 : ℝ) * (w 8 * w 10) + (4667 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((4659 / 32000000 : ℝ) * (w 8 * w 12) + (5211 / 64000000 : ℝ) * (w 9 * w 9)) + ((863 / 6400000 : ℝ) * (w 9 * w 10) + ((847 / 6400000 : ℝ) * (w 9 * w 11) + (4867 / 32000000 : ℝ) * (w 9 * w 12)))) + (((991 / 12800000 : ℝ) * (w 10 * w 10) + ((4939 / 32000000 : ℝ) * (w 10 * w 11) + (4643 / 32000000 : ℝ) * (w 10 * w 12))) + ((5243 / 64000000 : ℝ) * (w 11 * w 11) + ((4467 / 32000000 : ℝ) * (w 11 * w 12) + (4843 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (mul_nonneg (by norm_num) (mul_nonneg h2 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (mul_nonneg (by norm_num) (mul_nonneg h6 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (mul_nonneg (by norm_num) (mul_nonneg h10 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h16 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (mul_nonneg (by norm_num) (mul_nonneg h18 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h18 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h36)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h36)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h25 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h33)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h29)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h37)) (mul_nonneg (by norm_num) (mul_nonneg h26 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (mul_nonneg (by norm_num) (mul_nonneg h29 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h35)) (mul_nonneg (by norm_num) (mul_nonneg h29 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (mul_nonneg (by norm_num) (mul_nonneg h30 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) square0))) (add_nonneg (add_nonneg square1 (add_nonneg square2 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut64, take062_0, take062_1, take062_2, take062_3, take062_4, take062_5, take062_6, take062_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take062_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take062_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take062_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take062_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take062_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take062_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take062_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take062_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell062
end E128Session82f0.QFull
