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

def take031_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))

def take031_1 (w : W) : W := fun i => match i.val with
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

def take031_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take031_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take031_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take031_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take031_6 (w : W) : W := fun i => match i.val with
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

def take031_7 (w : W) : W := fun i => match i.val with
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

def take031_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take031_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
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

def take031_10 (w : W) : W := fun i => match i.val with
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

theorem cell031 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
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
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ cut30 w)
    (h39 : 0 ≤ (-(cut31 w)))
    (h40 : 0 ≤ (-(cut32 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f4 w)) + (f19 w + (cut0 w + (-(cut32 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut30 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap0 : ∀ i, 0 ≤ take031_0 w i ∧ take031_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take031_0 w) = mass w / 2 := by
    norm_num [mass, take031_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap1 : ∀ i, 0 ≤ take031_1 w i ∧ take031_1 w i ≤ w i := by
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
  have mass1 : mass (take031_1 w) = mass w / 2 := by
    norm_num [mass, take031_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((-(cut32 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap2 : ∀ i, 0 ≤ take031_2 w i ∧ take031_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take031_2 w) = mass w / 2 := by
    norm_num [mass, take031_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut32 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f12 w)) + (f19 w + (cut0 w + cut30 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap3 : ∀ i, 0 ≤ take031_3 w i ∧ take031_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take031_3 w) = mass w / 2 := by
    norm_num [mass, take031_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut32 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap4 : ∀ i, 0 ≤ take031_4 w i ∧ take031_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take031_4 w) = mass w / 2 := by
    norm_num [mass, take031_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi5 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap5 : ∀ i, 0 ≤ take031_5 w i ∧ take031_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take031_5 w) = mass w / 2 := by
    norm_num [mass, take031_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * ((-(cut13 w)))) + ((1 / 2 : ℝ) * ((-(cut31 w))) + ((1 / 2 : ℝ) * ((-(cut32 w))) + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut30 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap6 : ∀ i, 0 ≤ take031_6 w i ∧ take031_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take031_6 w) = mass w / 2 := by
    norm_num [mass, take031_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f14 w + f18 w)) + (f19 w + (cut30 w + (-(cut32 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut13 w)) + (cut30 w + (-(cut32 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap7 : ∀ i, 0 ≤ take031_7 w i ∧ take031_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take031_7 w) = mass w / 2 := by
    norm_num [mass, take031_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut31 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((1 / 7 : ℝ) * (f2 w) + (2 / 7 : ℝ) * (f5 w)) + ((1 / 7 : ℝ) * (f6 w) + ((1 / 7 : ℝ) * (f10 w) + (2 / 7 : ℝ) * (f12 w)))) + (((2 / 7 : ℝ) * (f18 w) + ((1 / 7 : ℝ) * (f20 w) + (4 / 7 : ℝ) * ((-(cut13 w))))) + ((9 / 7 : ℝ) * (cut30 w) + ((4 / 7 : ℝ) * ((-(cut32 w))) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap8 : ∀ i, 0 ≤ take031_8 w i ∧ take031_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take031_8 w) = mass w / 2 := by
    norm_num [mass, take031_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap9 : ∀ i, 0 ≤ take031_9 w i ∧ take031_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
  have mass9 : mass (take031_9 w) = mass w / 2 := by
    norm_num [mass, take031_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32] ; ring
  have cap10 : ∀ i, 0 ≤ take031_10 w i ∧ take031_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take031_10 w) = mass w / 2 := by
    norm_num [mass, take031_10] ; ring
  have square0 : 0 ≤ (1 / 400 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + ((-3) * (w 3) + w 4))) + (((-2) * (w 5) + (4 * (w 6) + (-2) * (w 8))) + (3 * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((271 / 2000 : ℝ) * (energy (take031_0 w)) + (1651 / 10000 : ℝ) * (energy (take031_1 w))) + ((481 / 5000 : ℝ) * (energy (take031_2 w)) + ((1751 / 10000 : ℝ) * (energy (take031_3 w)) + (293 / 5000 : ℝ) * (energy (take031_4 w))))) + (((187 / 10000 : ℝ) * (energy (take031_5 w)) + ((409 / 10000 : ℝ) * (energy (take031_6 w)) + (33 / 2000 : ℝ) * (energy (take031_7 w)))) + ((1421 / 10000 : ℝ) * (energy (take031_8 w)) + ((81 / 1000 : ℝ) * (energy (take031_9 w)) + (703 / 10000 : ℝ) * (energy (take031_10 w)))))) := by
    calc
      0 ≤ ((((((((1117 / 10000 : ℝ) * ((w 1) * (f2 w)) + (271 / 10000 : ℝ) * ((w 1) * (f10 w))) + ((17 / 1250 : ℝ) * ((w 1) * (f19 w)) + ((581 / 5000 : ℝ) * ((w 2) * (f17 w)) + (1859 / 5000 : ℝ) * ((w 2) * (cut30 w))))) + (((157 / 5000 : ℝ) * ((w 4) * (f12 w)) + (17 / 1250 : ℝ) * ((w 4) * (f13 w))) + ((49 / 5000 : ℝ) * ((w 5) * (f12 w)) + ((2433 / 5000 : ℝ) * ((w 6) * (f19 w)) + (3183 / 10000 : ℝ) * ((w 6) * ((-(cut13 w)))))))) + ((((2349 / 10000 : ℝ) * ((w 6) * (cut30 w)) + (401 / 2500 : ℝ) * ((w 6) * ((-(cut32 w))))) + ((597 / 10000 : ℝ) * ((w 8) * (cut30 w)) + ((3089 / 10000 : ℝ) * ((w 10) * (f2 w)) + (3029 / 10000 : ℝ) * ((w 10) * (cut0 w))))) + (((441 / 2000 : ℝ) * ((w 10) * (cut30 w)) + ((291 / 2000 : ℝ) * ((w 12) * (f20 w)) + (62 / 125 : ℝ) * ((f0 w) * (f2 w)))) + ((797 / 10000 : ℝ) * ((f0 w) * (f20 w)) + ((217 / 1000 : ℝ) * ((f0 w) * (cut30 w)) + (9 / 2500 : ℝ) * ((f1 w) * (f17 w))))))) + (((((479 / 5000 : ℝ) * ((f1 w) * (f20 w)) + (247 / 10000 : ℝ) * ((f1 w) * (cut30 w))) + ((239 / 10000 : ℝ) * ((f2 w) * (f5 w)) + ((37 / 625 : ℝ) * ((f2 w) * (f6 w)) + (359 / 2000 : ℝ) * ((f2 w) * (f12 w))))) + (((951 / 10000 : ℝ) * ((f2 w) * (f13 w)) + (23 / 625 : ℝ) * ((f2 w) * (f14 w))) + ((139 / 1250 : ℝ) * ((f2 w) * (f17 w)) + ((2537 / 10000 : ℝ) * ((f2 w) * (f19 w)) + (899 / 2500 : ℝ) * ((f2 w) * (f20 w)))))) + ((((1119 / 5000 : ℝ) * ((f2 w) * (cut0 w)) + (2867 / 10000 : ℝ) * ((f2 w) * ((-(cut31 w))))) + ((31 / 10000 : ℝ) * ((f3 w) * (f13 w)) + ((709 / 10000 : ℝ) * ((f4 w) * (f13 w)) + (156 / 625 : ℝ) * ((f4 w) * (f14 w))))) + (((49 / 2000 : ℝ) * ((f4 w) * (f17 w)) + ((697 / 10000 : ℝ) * ((f4 w) * (f20 w)) + (821 / 5000 : ℝ) * ((f5 w) * (f18 w)))) + ((193 / 1250 : ℝ) * ((f6 w) * (f10 w)) + ((1079 / 5000 : ℝ) * ((f6 w) * (f19 w)) + (209 / 5000 : ℝ) * ((f6 w) * (f20 w)))))))) + ((((((211 / 10000 : ℝ) * ((f6 w) * ((-(cut1 w)))) + (64 / 625 : ℝ) * ((f6 w) * ((-(cut13 w))))) + ((869 / 2000 : ℝ) * ((f6 w) * ((-(cut32 w)))) + ((13 / 250 : ℝ) * ((f8 w) * (f20 w)) + (441 / 1250 : ℝ) * ((f8 w) * (cut30 w))))) + (((231 / 2500 : ℝ) * ((f10 w) * (f12 w)) + (9 / 2500 : ℝ) * ((f10 w) * (f18 w))) + ((111 / 400 : ℝ) * ((f10 w) * (cut0 w)) + ((143 / 5000 : ℝ) * ((f12 w) * (f19 w)) + (2837 / 10000 : ℝ) * ((f12 w) * (cut0 w)))))) + ((((291 / 2000 : ℝ) * ((f12 w) * ((-(cut32 w)))) + (521 / 5000 : ℝ) * ((f13 w) * ((-(cut1 w))))) + ((4291 / 10000 : ℝ) * ((f13 w) * (cut30 w)) + ((11 / 10000 : ℝ) * ((f14 w) * (f17 w)) + (3063 / 10000 : ℝ) * ((f14 w) * (cut0 w))))) + (((113 / 400 : ℝ) * ((f14 w) * ((-(cut32 w)))) + ((101 / 5000 : ℝ) * ((f15 w) * (f18 w)) + (469 / 10000 : ℝ) * ((f15 w) * (cut0 w)))) + ((663 / 5000 : ℝ) * ((f16 w) * (f19 w)) + ((77 / 2500 : ℝ) * ((f17 w) * (f19 w)) + (2883 / 10000 : ℝ) * ((f17 w) * ((-(cut13 w))))))))) + (((((689 / 10000 : ℝ) * ((f17 w) * ((-(cut31 w)))) + (1323 / 10000 : ℝ) * ((f18 w) * (cut0 w))) + ((179 / 2500 : ℝ) * ((f18 w) * (cut30 w)) + ((166 / 625 : ℝ) * ((f19 w) * (f19 w)) + (287 / 10000 : ℝ) * ((f19 w) * (f20 w))))) + (((7831 / 10000 : ℝ) * ((f19 w) * (cut0 w)) + (973 / 5000 : ℝ) * ((f19 w) * ((-(cut13 w))))) + ((257 / 2500 : ℝ) * ((f19 w) * (cut30 w)) + ((339 / 2000 : ℝ) * ((f20 w) * (cut0 w)) + (273 / 5000 : ℝ) * ((f20 w) * ((-(cut31 w)))))))) + ((((299 / 10000 : ℝ) * ((cut0 w) * ((-(cut13 w)))) + (139 / 2000 : ℝ) * (((-(cut12 w))) * (cut30 w))) + ((229 / 2500 : ℝ) * (((-(cut13 w))) * ((-(cut13 w)))) + ((1 / 400 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + ((-3) * (w 3) + w 4))) + (((-2) * (w 5) + (4 * (w 6) + (-2) * (w 8))) + (3 * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) + (121 / 160000 : ℝ) * (w 0 * w 0)))) + (((457 / 5000 : ℝ) * (w 0 * w 1) + ((61 / 40000 : ℝ) * (w 0 * w 2) + (23 / 40000 : ℝ) * (w 0 * w 3))) + ((3 / 3200 : ℝ) * (w 0 * w 4) + ((21 / 40000 : ℝ) * (w 0 * w 5) + (9 / 8000 : ℝ) * (w 0 * w 6)))))))) + (((((((57 / 80000 : ℝ) * (w 0 * w 7) + (33 / 80000 : ℝ) * (w 0 * w 8)) + ((81 / 80000 : ℝ) * (w 0 * w 9) + ((13 / 10000 : ℝ) * (w 0 * w 10) + (41 / 80000 : ℝ) * (w 0 * w 11)))) + (((19 / 20000 : ℝ) * (w 0 * w 12) + (103 / 160000 : ℝ) * (w 1 * w 1)) + ((73 / 80000 : ℝ) * (w 1 * w 2) + ((17 / 16000 : ℝ) * (w 1 * w 3) + (1 / 1600 : ℝ) * (w 1 * w 4))))) + ((((73 / 80000 : ℝ) * (w 1 * w 5) + (1 / 3200 : ℝ) * (w 1 * w 6)) + ((3 / 5000 : ℝ) * (w 1 * w 7) + ((1 / 1000 : ℝ) * (w 1 * w 8) + (1 / 1000 : ℝ) * (w 1 * w 9)))) + (((47 / 80000 : ℝ) * (w 1 * w 10) + ((1 / 1250 : ℝ) * (w 1 * w 11) + (91 / 80000 : ℝ) * (w 1 * w 12))) + ((123 / 160000 : ℝ) * (w 2 * w 2) + ((47 / 80000 : ℝ) * (w 2 * w 3) + (13 / 20000 : ℝ) * (w 2 * w 4)))))) + (((((7 / 16000 : ℝ) * (w 2 * w 5) + (83 / 80000 : ℝ) * (w 2 * w 6)) + ((1 / 1600 : ℝ) * (w 2 * w 7) + ((29 / 40000 : ℝ) * (w 2 * w 8) + (9 / 8000 : ℝ) * (w 2 * w 9)))) + (((13 / 16000 : ℝ) * (w 2 * w 10) + (1 / 1600 : ℝ) * (w 2 * w 11)) + ((69 / 80000 : ℝ) * (w 2 * w 12) + ((83 / 160000 : ℝ) * (w 3 * w 3) + (1 / 1250 : ℝ) * (w 3 * w 4))))) + ((((87 / 80000 : ℝ) * (w 3 * w 5) + (31 / 80000 : ℝ) * (w 3 * w 6)) + ((39 / 40000 : ℝ) * (w 3 * w 7) + ((51 / 40000 : ℝ) * (w 3 * w 8) + (7 / 8000 : ℝ) * (w 3 * w 9)))) + (((37 / 80000 : ℝ) * (w 3 * w 10) + ((39 / 40000 : ℝ) * (w 3 * w 11) + (73 / 80000 : ℝ) * (w 3 * w 12))) + ((77 / 160000 : ℝ) * (w 4 * w 4) + ((19 / 20000 : ℝ) * (w 4 * w 5) + (51 / 800 : ℝ) * (w 4 * w 6))))))) + ((((((83 / 80000 : ℝ) * (w 4 * w 7) + (83 / 80000 : ℝ) * (w 4 * w 8)) + ((67 / 80000 : ℝ) * (w 4 * w 9) + ((41 / 40000 : ℝ) * (w 4 * w 10) + (3 / 3200 : ℝ) * (w 4 * w 11)))) + (((27 / 40000 : ℝ) * (w 4 * w 12) + (91 / 160000 : ℝ) * (w 5 * w 5)) + ((67 / 80000 : ℝ) * (w 5 * w 6) + ((41 / 40000 : ℝ) * (w 5 * w 7) + (41 / 40000 : ℝ) * (w 5 * w 8))))) + ((((29 / 40000 : ℝ) * (w 5 * w 9) + (13 / 16000 : ℝ) * (w 5 * w 10)) + ((41 / 40000 : ℝ) * (w 5 * w 11) + ((61 / 80000 : ℝ) * (w 5 * w 12) + (139 / 160000 : ℝ) * (w 6 * w 6)))) + (((9 / 8000 : ℝ) * (w 6 * w 7) + ((21 / 40000 : ℝ) * (w 6 * w 8) + (33 / 40000 : ℝ) * (w 6 * w 9))) + ((129 / 80000 : ℝ) * (w 6 * w 10) + ((37 / 40000 : ℝ) * (w 6 * w 11) + (37 / 80000 : ℝ) * (w 6 * w 12)))))) + (((((73 / 160000 : ℝ) * (w 7 * w 7) + (89 / 80000 : ℝ) * (w 7 * w 8)) + ((57 / 80000 : ℝ) * (w 7 * w 9) + ((11 / 10000 : ℝ) * (w 7 * w 10) + (73 / 80000 : ℝ) * (w 7 * w 11)))) + (((19 / 20000 : ℝ) * (w 7 * w 12) + (73 / 160000 : ℝ) * (w 8 * w 8)) + ((81 / 80000 : ℝ) * (w 8 * w 9) + ((7 / 10000 : ℝ) * (w 8 * w 10) + (81 / 80000 : ℝ) * (w 8 * w 11))))) + ((((13 / 20000 : ℝ) * (w 8 * w 12) + (57 / 160000 : ℝ) * (w 9 * w 9)) + ((7 / 10000 : ℝ) * (w 9 * w 10) + ((13 / 16000 : ℝ) * (w 9 * w 11) + (21 / 20000 : ℝ) * (w 9 * w 12)))) + (((103 / 160000 : ℝ) * (w 10 * w 10) + ((1 / 1000 : ℝ) * (w 10 * w 11) + (51 / 80000 : ℝ) * (w 10 * w 12))) + ((89 / 160000 : ℝ) * (w 11 * w 11) + ((17 / 20000 : ℝ) * (w 11 * w 12) + (79 / 160000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h30)) (mul_nonneg (by norm_num) (mul_nonneg h2 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h25)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h32)) (mul_nonneg (by norm_num) (mul_nonneg h6 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (mul_nonneg (by norm_num) (mul_nonneg h27 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h36 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg square0 (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut31, cut32, take031_0, take031_1, take031_2, take031_3, take031_4, take031_5, take031_6, take031_7, take031_8, take031_9, take031_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take031_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take031_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take031_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take031_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take031_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take031_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take031_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take031_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take031_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take031_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take031_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell031
end E128Session82f0.QFull
