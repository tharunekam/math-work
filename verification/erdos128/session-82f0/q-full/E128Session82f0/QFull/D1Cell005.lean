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

def take005_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take005_1 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take005_2 (w : W) : W := fun i => match i.val with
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

def take005_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take005_4 (w : W) : W := fun i => match i.val with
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
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 11 => 0
  | _ => w 12

def take005_5 (w : W) : W := fun i => match i.val with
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

def take005_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take005_7 (w : W) : W := fun i => match i.val with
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

theorem cell005 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ cut7 w)
    (h39 : 0 ≤ cut8 w)
    (h40 : 0 ≤ cut9 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f4 w + (f5 w + f9 w)) + (f16 w + ((-(cut3 w)) + cut9 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take005_0 w i ∧ take005_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take005_0 w) = mass w / 2 := by
    norm_num [mass, take005_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f5 w)) + ((f19 w + cut0 w) + (cut9 w + w 7))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take005_1 w i ∧ take005_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take005_1 w) = mass w / 2 := by
    norm_num [mass, take005_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take005_2 w i ∧ take005_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take005_2 w) = mass w / 2 := by
    norm_num [mass, take005_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take005_3 w i ∧ take005_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take005_3 w) = mass w / 2 := by
    norm_num [mass, take005_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f9 w)) + (f18 w + (cut0 w + cut9 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take005_4 w i ∧ take005_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take005_4 w) = mass w / 2 := by
    norm_num [mass, take005_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap5 : ∀ i, 0 ≤ take005_5 w i ∧ take005_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take005_5 w) = mass w / 2 := by
    norm_num [mass, take005_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((4 / 7 : ℝ) * (f2 w) + ((1 / 7 : ℝ) * (f3 w) + (4 / 7 : ℝ) * (f4 w))) + ((3 / 7 : ℝ) * (f5 w) + ((2 / 7 : ℝ) * (f6 w) + (8 / 7 : ℝ) * (f17 w)))) + (((3 / 7 : ℝ) * (f19 w) + ((1 / 7 : ℝ) * (f20 w) + (5 / 7 : ℝ) * (cut0 w))) + ((3 / 7 : ℝ) * ((-(cut3 w))) + ((5 / 7 : ℝ) * (cut9 w) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut9 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap6 : ∀ i, 0 ≤ take005_6 w i ∧ take005_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take005_6 w) = mass w / 2 := by
    norm_num [mass, take005_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f17 w)) + (f19 w + (cut0 w + cut9 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f1 w + (f5 w + f8 w)) + (f17 w + ((-(cut3 w)) + cut9 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9] ; ring
  have cap7 : ∀ i, 0 ≤ take005_7 w i ∧ take005_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take005_7 w) = mass w / 2 := by
    norm_num [mass, take005_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((4 / 125 : ℝ) * (energy (take005_0 w)) + (89 / 1000 : ℝ) * (energy (take005_1 w))) + ((53 / 250 : ℝ) * (energy (take005_2 w)) + (31 / 1000 : ℝ) * (energy (take005_3 w)))) + (((9 / 125 : ℝ) * (energy (take005_4 w)) + (21 / 1000 : ℝ) * (energy (take005_5 w))) + ((233 / 1000 : ℝ) * (energy (take005_6 w)) + (31 / 100 : ℝ) * (energy (take005_7 w))))) := by
    calc
      0 ≤ ((((((((51 / 1000 : ℝ) * ((w 2) * (cut9 w)) + (29 / 100 : ℝ) * ((w 4) * (f1 w))) + ((29 / 100 : ℝ) * ((w 4) * (f8 w)) + ((17 / 250 : ℝ) * ((w 4) * (f9 w)) + (159 / 250 : ℝ) * ((w 4) * (f17 w))))) + (((147 / 1000 : ℝ) * ((w 4) * (cut0 w)) + (36 / 125 : ℝ) * ((w 4) * (cut9 w))) + ((129 / 1000 : ℝ) * ((w 5) * (f1 w)) + ((133 / 1000 : ℝ) * ((w 5) * (f19 w)) + (1 / 125 : ℝ) * ((w 7) * (f16 w)))))) + ((((1 / 10 : ℝ) * ((w 7) * (f19 w)) + (21 / 100 : ℝ) * ((w 7) * (cut0 w))) + ((39 / 200 : ℝ) * ((w 7) * (cut1 w)) + ((703 / 1000 : ℝ) * ((w 10) * (f10 w)) + (289 / 500 : ℝ) * ((w 12) * (cut9 w))))) + (((301 / 1000 : ℝ) * ((f1 w) * (f4 w)) + ((129 / 1000 : ℝ) * ((f1 w) * (f8 w)) + (11 / 250 : ℝ) * ((f1 w) * (f10 w)))) + ((59 / 1000 : ℝ) * ((f1 w) * (f13 w)) + ((17 / 500 : ℝ) * ((f1 w) * (f15 w)) + (27 / 125 : ℝ) * ((f1 w) * (f17 w))))))) + (((((211 / 500 : ℝ) * ((f1 w) * (cut1 w)) + (97 / 250 : ℝ) * ((f1 w) * ((-(cut3 w))))) + ((27 / 200 : ℝ) * ((f1 w) * (cut9 w)) + ((17 / 500 : ℝ) * ((f2 w) * (f6 w)) + (127 / 250 : ℝ) * ((f2 w) * (f16 w))))) + (((72 / 125 : ℝ) * ((f2 w) * (f18 w)) + (123 / 500 : ℝ) * ((f2 w) * (cut1 w))) + ((271 / 1000 : ℝ) * ((f2 w) * ((-(cut3 w)))) + ((203 / 1000 : ℝ) * ((f3 w) * (f6 w)) + (17 / 1000 : ℝ) * ((f3 w) * (f9 w)))))) + ((((21 / 500 : ℝ) * ((f3 w) * (f16 w)) + (51 / 1000 : ℝ) * ((f4 w) * (f6 w))) + ((11 / 40 : ℝ) * ((f4 w) * (f8 w)) + ((17 / 500 : ℝ) * ((f4 w) * (cut1 w)) + (123 / 250 : ℝ) * ((f5 w) * (f10 w))))) + (((301 / 1000 : ℝ) * ((f5 w) * (f16 w)) + ((11 / 200 : ℝ) * ((f7 w) * (f16 w)) + (17 / 500 : ℝ) * ((f7 w) * (f19 w)))) + ((17 / 500 : ℝ) * ((f8 w) * (f10 w)) + ((117 / 1000 : ℝ) * ((f8 w) * (f11 w)) + (71 / 500 : ℝ) * ((f8 w) * (f13 w)))))))) + ((((((123 / 500 : ℝ) * ((f8 w) * (f15 w)) + (203 / 1000 : ℝ) * ((f8 w) * (f17 w))) + ((37 / 250 : ℝ) * ((f8 w) * (f18 w)) + ((73 / 250 : ℝ) * ((f8 w) * (cut1 w)) + (163 / 1000 : ℝ) * ((f8 w) * ((-(cut3 w))))))) + (((37 / 250 : ℝ) * ((f8 w) * (cut9 w)) + (181 / 1000 : ℝ) * ((f9 w) * (cut0 w))) + ((89 / 500 : ℝ) * ((f9 w) * (cut1 w)) + ((17 / 125 : ℝ) * ((f9 w) * ((-(cut3 w)))) + (21 / 250 : ℝ) * ((f9 w) * (cut9 w)))))) + ((((47 / 1000 : ℝ) * ((f10 w) * (f11 w)) + (53 / 500 : ℝ) * ((f10 w) * (f15 w))) + ((57 / 500 : ℝ) * ((f10 w) * (f18 w)) + ((87 / 500 : ℝ) * ((f10 w) * (cut0 w)) + (53 / 500 : ℝ) * ((f10 w) * (cut7 w))))) + (((97 / 1000 : ℝ) * ((f10 w) * (cut8 w)) + ((109 / 250 : ℝ) * ((f10 w) * (cut9 w)) + (19 / 200 : ℝ) * ((f13 w) * (cut0 w)))) + ((59 / 1000 : ℝ) * ((f14 w) * (f19 w)) + ((27 / 200 : ℝ) * ((f15 w) * (cut9 w)) + (163 / 1000 : ℝ) * ((f16 w) * (f19 w))))))) + (((((49 / 200 : ℝ) * ((f16 w) * (cut0 w)) + (39 / 200 : ℝ) * ((f16 w) * (cut7 w))) + ((763 / 1000 : ℝ) * ((f16 w) * (cut8 w)) + ((517 / 1000 : ℝ) * ((f17 w) * (f17 w)) + (49 / 200 : ℝ) * ((f17 w) * (cut0 w))))) + (((53 / 250 : ℝ) * ((f17 w) * (cut1 w)) + ((11 / 100 : ℝ) * ((f17 w) * ((-(cut3 w)))) + (119 / 200 : ℝ) * ((f18 w) * (f19 w)))) + ((37 / 200 : ℝ) * ((f18 w) * (cut0 w)) + ((53 / 1000 : ℝ) * ((f19 w) * (cut7 w)) + (87 / 250 : ℝ) * ((f19 w) * (cut9 w)))))) + ((((11 / 125 : ℝ) * ((cut0 w) * (cut0 w)) + (1 / 200 : ℝ) * ((cut0 w) * (cut1 w))) + ((17 / 40 : ℝ) * ((cut1 w) * (cut9 w)) + ((51 / 500 : ℝ) * (((-(cut3 w))) * ((-(cut3 w)))) + (51 / 1000 : ℝ) * (((-(cut3 w))) * (cut8 w))))) + (((81 / 250 : ℝ) * (((-(cut3 w))) * (cut9 w)) + ((27 / 6400 : ℝ) * (w 0 * w 0) + (151 / 16000 : ℝ) * (w 0 * w 1))) + ((149 / 16000 : ℝ) * (w 0 * w 2) + ((169 / 16000 : ℝ) * (w 0 * w 3) + (157 / 16000 : ℝ) * (w 0 * w 4)))))))) + (((((((203 / 16000 : ℝ) * (w 0 * w 5) + (157 / 16000 : ℝ) * (w 0 * w 6)) + ((163 / 16000 : ℝ) * (w 0 * w 7) + ((153 / 16000 : ℝ) * (w 0 * w 8) + (159 / 16000 : ℝ) * (w 0 * w 9)))) + (((161 / 16000 : ℝ) * (w 0 * w 10) + (151 / 16000 : ℝ) * (w 0 * w 11)) + ((137 / 16000 : ℝ) * (w 0 * w 12) + ((167 / 32000 : ℝ) * (w 1 * w 1) + (149 / 16000 : ℝ) * (w 1 * w 2))))) + ((((153 / 16000 : ℝ) * (w 1 * w 3) + (141 / 16000 : ℝ) * (w 1 * w 4)) + ((171 / 16000 : ℝ) * (w 1 * w 5) + ((157 / 16000 : ℝ) * (w 1 * w 6) + (147 / 16000 : ℝ) * (w 1 * w 7)))) + (((153 / 16000 : ℝ) * (w 1 * w 8) + ((159 / 16000 : ℝ) * (w 1 * w 9) + (29 / 3200 : ℝ) * (w 1 * w 10))) + ((167 / 16000 : ℝ) * (w 1 * w 11) + ((137 / 16000 : ℝ) * (w 1 * w 12) + (163 / 32000 : ℝ) * (w 2 * w 2)))))) + (((((167 / 16000 : ℝ) * (w 2 * w 3) + (171 / 16000 : ℝ) * (w 2 * w 4)) + ((153 / 16000 : ℝ) * (w 2 * w 5) + ((139 / 16000 : ℝ) * (w 2 * w 6) + (161 / 16000 : ℝ) * (w 2 * w 7)))) + (((27 / 3200 : ℝ) * (w 2 * w 8) + ((157 / 16000 : ℝ) * (w 2 * w 9) + (159 / 16000 : ℝ) * (w 2 * w 10))) + ((33 / 3200 : ℝ) * (w 2 * w 11) + ((27 / 3200 : ℝ) * (w 2 * w 12) + (171 / 32000 : ℝ) * (w 3 * w 3))))) + ((((159 / 16000 : ℝ) * (w 3 * w 4) + (1 / 128 : ℝ) * (w 3 * w 5)) + ((143 / 16000 : ℝ) * (w 3 * w 6) + ((149 / 16000 : ℝ) * (w 3 * w 7) + (139 / 16000 : ℝ) * (w 3 * w 8)))) + (((161 / 16000 : ℝ) * (w 3 * w 9) + ((147 / 16000 : ℝ) * (w 3 * w 10) + (153 / 16000 : ℝ) * (w 3 * w 11))) + ((139 / 16000 : ℝ) * (w 3 * w 12) + ((179 / 32000 : ℝ) * (w 4 * w 4) + (29 / 3200 : ℝ) * (w 4 * w 5))))))) + ((((((147 / 16000 : ℝ) * (w 4 * w 6) + (169 / 16000 : ℝ) * (w 4 * w 7)) + ((143 / 16000 : ℝ) * (w 4 * w 8) + ((33 / 3200 : ℝ) * (w 4 * w 9) + (167 / 16000 : ℝ) * (w 4 * w 10)))) + (((141 / 16000 : ℝ) * (w 4 * w 11) + (7 / 640 : ℝ) * (w 4 * w 12)) + ((111 / 32000 : ℝ) * (w 5 * w 5) + ((177 / 16000 : ℝ) * (w 5 * w 6) + (151 / 16000 : ℝ) * (w 5 * w 7))))) + ((((189 / 16000 : ℝ) * (w 5 * w 8) + (163 / 16000 : ℝ) * (w 5 * w 9)) + ((133 / 16000 : ℝ) * (w 5 * w 10) + ((187 / 16000 : ℝ) * (w 5 * w 11) + (173 / 16000 : ℝ) * (w 5 * w 12)))) + (((179 / 32000 : ℝ) * (w 6 * w 6) + ((169 / 16000 : ℝ) * (w 6 * w 7) + (7 / 640 : ℝ) * (w 6 * w 8))) + ((149 / 16000 : ℝ) * (w 6 * w 9) + ((167 / 16000 : ℝ) * (w 6 * w 10) + (157 / 16000 : ℝ) * (w 6 * w 11)))))) + (((((7 / 640 : ℝ) * (w 6 * w 12) + (159 / 32000 : ℝ) * (w 7 * w 7)) + ((149 / 16000 : ℝ) * (w 7 * w 8) + ((139 / 16000 : ℝ) * (w 7 * w 9) + (173 / 16000 : ℝ) * (w 7 * w 10)))) + (((163 / 16000 : ℝ) * (w 7 * w 11) + ((33 / 3200 : ℝ) * (w 7 * w 12) + (171 / 32000 : ℝ) * (w 8 * w 8))) + ((29 / 3200 : ℝ) * (w 8 * w 9) + ((179 / 16000 : ℝ) * (w 8 * w 10) + (169 / 16000 : ℝ) * (w 8 * w 11))))) + ((((171 / 16000 : ℝ) * (w 8 * w 12) + (151 / 32000 : ℝ) * (w 9 * w 9)) + ((169 / 16000 : ℝ) * (w 9 * w 10) + ((159 / 16000 : ℝ) * (w 9 * w 11) + (161 / 16000 : ℝ) * (w 9 * w 12)))) + (((31 / 6400 : ℝ) * (w 10 * w 10) + ((29 / 3200 : ℝ) * (w 10 * w 11) + (179 / 16000 : ℝ) * (w 10 * w 12))) + ((167 / 32000 : ℝ) * (w 11 * w 11) + ((137 / 16000 : ℝ) * (w 11 * w 12) + (171 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h40)) (mul_nonneg (by norm_num) (mul_nonneg h4 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (mul_nonneg (by norm_num) (mul_nonneg h4 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h34)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h7 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h32)) (mul_nonneg (by norm_num) (mul_nonneg h7 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h12 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h28)) (mul_nonneg (by norm_num) (mul_nonneg h14 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h35)) (mul_nonneg (by norm_num) (mul_nonneg h14 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h29)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h24)) (mul_nonneg (by norm_num) (mul_nonneg h21 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h28)) (mul_nonneg (by norm_num) (mul_nonneg h21 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h40)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h37)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h24)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h40)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h34)) (mul_nonneg (by norm_num) (mul_nonneg h29 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h34)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut8, cut9, take005_0, take005_1, take005_2, take005_3, take005_4, take005_5, take005_6, take005_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take005_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take005_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take005_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take005_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take005_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take005_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take005_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take005_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell005
end E128Session82f0.QFull
