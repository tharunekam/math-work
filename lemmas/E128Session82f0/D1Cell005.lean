import E128Session82f0.D1Definitions
/-!
Exact asymmetric donor proof generated from an independently replayed rational
certificate. The finite graph, donor maps and proof pattern retain W9061604,
W160, W17, @AmfixXx and @sanchan's original attribution. New interval extension
and translation: session sess-20261211-2255-82f0. No ordering or symmetry premise.
-/
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable section
namespace E128Session82f0

def take005_0 (w : W) : W := fun i => match i.val with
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

def take005_1 (w : W) : W := fun i => match i.val with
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

def take005_2 (w : W) : W := fun i => match i.val with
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

def take005_3 (w : W) : W := fun i => match i.val with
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

def take005_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 8 + (w 10 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take005_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => w 5
  | 6 => 0
  | 7 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take005_6 (w : W) : W := fun i => match i.val with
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

theorem cell005 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (_h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (_h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (_h31 : 0 ≤ f18 w)
    (_h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ cut0 w)
    (_h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut2 w)))
    (_h37 : 0 ≤ (-(cut3 w)))
    (_h38 : 0 ≤ (-(cut4 w)))
    (_h39 : 0 ≤ (-(cut5 w)))
    (_h40 : 0 ≤ cut6 w) : Good w := by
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
      0 ≤ ((f2 w + (f7 w + f10 w)) + ((f15 w + (-(cut5 w))) + (cut6 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap0 : ∀ i, 0 ≤ take005_0 w i ∧ take005_0 w i ≤ w i := by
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
  have mass0 : mass (take005_0 w) = mass w / 2 := by
    norm_num [mass, take005_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi1 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f7 w))) + ((1 / 2 : ℝ) * (f18 w) + ((1 / 2 : ℝ) * (cut6 w) + (3 / 100 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap1 : ∀ i, 0 ≤ take005_1 w i ∧ take005_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass1 : mass (take005_1 w) = mass w / 2 := by
    norm_num [mass, take005_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 5 : ℝ) * (f2 w) + (3 / 5 : ℝ) * (f4 w)) + ((1 / 5 : ℝ) * (f6 w) + ((1 / 5 : ℝ) * (f13 w) + (2 / 5 : ℝ) * (f14 w)))) + (((1 / 5 : ℝ) * (f15 w) + ((2 / 5 : ℝ) * (f17 w) + (1 / 5 : ℝ) * (f20 w))) + ((1 / 5 : ℝ) * ((-(cut2 w))) + ((1 / 5 : ℝ) * (cut6 w) + (1 / 125 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap2 : ∀ i, 0 ≤ take005_2 w i ∧ take005_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take005_2 w) = mass w / 2 := by
    norm_num [mass, take005_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut2 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f7 w + f10 w)) + ((f15 w + (-(cut5 w))) + (cut6 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap3 : ∀ i, 0 ≤ take005_3 w i ∧ take005_3 w i ≤ w i := by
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
  have mass3 : mass (take005_3 w) = mass w / 2 := by
    norm_num [mass, take005_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut5 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut6 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap4 : ∀ i, 0 ≤ take005_4 w i ∧ take005_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take005_4 w) = mass w / 2 := by
    norm_num [mass, take005_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut5 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f10 w + (f18 w + (3 / 50 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap5 : ∀ i, 0 ≤ take005_5 w i ∧ take005_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take005_5 w) = mass w / 2 := by
    norm_num [mass, take005_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut4 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9] ; ring
  have cap6 : ∀ i, 0 ≤ take005_6 w i ∧ take005_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take005_6 w) = mass w / 2 := by
    norm_num [mass, take005_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((29 / 125 : ℝ) * (energy (take005_0 w)) + ((289 / 1000 : ℝ) * (energy (take005_1 w)) + (6 / 125 : ℝ) * (energy (take005_2 w)))) + (((57 / 1000 : ℝ) * (energy (take005_3 w)) + (1 / 125 : ℝ) * (energy (take005_4 w))) + ((149 / 1000 : ℝ) * (energy (take005_5 w)) + (217 / 1000 : ℝ) * (energy (take005_6 w))))) := by
    calc
      0 ≤ ((((((((153 / 1000 : ℝ) * ((w 0) * (f2 w)) + (17 / 200 : ℝ) * ((w 0) * (f15 w))) + ((303 / 1000 : ℝ) * ((w 2) * (f7 w)) + ((131 / 1000 : ℝ) * ((w 2) * (f10 w)) + (199 / 1000 : ℝ) * ((w 2) * (f13 w))))) + (((89 / 125 : ℝ) * ((w 2) * (f19 w)) + (17 / 100 : ℝ) * ((w 4) * (f2 w))) + ((91 / 500 : ℝ) * ((w 5) * (f8 w)) + ((49 / 500 : ℝ) * ((w 6) * (f8 w)) + (84 / 125 : ℝ) * ((w 8) * (f2 w)))))) + ((((1 / 500 : ℝ) * ((w 8) * (f6 w)) + (283 / 1000 : ℝ) * ((w 10) * (f4 w))) + ((51 / 500 : ℝ) * ((w 10) * (f15 w)) + ((181 / 1000 : ℝ) * ((w 10) * (f19 w)) + (413 / 1000 : ℝ) * ((w 10) * (cut6 w))))) + (((33 / 500 : ℝ) * ((w 12) * (f8 w)) + ((63 / 200 : ℝ) * ((f0 w) * (f15 w)) + (631 / 1000 : ℝ) * ((f1 w) * (f2 w)))) + ((29 / 200 : ℝ) * ((f1 w) * (f6 w)) + ((89 / 250 : ℝ) * ((f1 w) * (f7 w)) + (163 / 1000 : ℝ) * ((f1 w) * (f14 w))))))) + (((((69 / 250 : ℝ) * ((f2 w) * (f4 w)) + (31 / 250 : ℝ) * ((f2 w) * (f7 w))) + ((17 / 200 : ℝ) * ((f2 w) * (f11 w)) + ((39 / 200 : ℝ) * ((f2 w) * (f13 w)) + (473 / 1000 : ℝ) * ((f2 w) * (f14 w))))) + (((39 / 100 : ℝ) * ((f2 w) * (f15 w)) + ((37 / 250 : ℝ) * ((f2 w) * (f17 w)) + (6 / 125 : ℝ) * ((f2 w) * (f20 w)))) + ((713 / 1000 : ℝ) * ((f2 w) * (cut6 w)) + ((139 / 1000 : ℝ) * ((f3 w) * (f6 w)) + (9 / 40 : ℝ) * ((f3 w) * ((-(cut2 w)))))))) + ((((9 / 1000 : ℝ) * ((f4 w) * (f16 w)) + (97 / 1000 : ℝ) * ((f4 w) * (f17 w))) + ((1047 / 1000 : ℝ) * ((f4 w) * (cut6 w)) + ((287 / 1000 : ℝ) * ((f5 w) * (f8 w)) + (73 / 500 : ℝ) * ((f5 w) * (f15 w))))) + (((9 / 1000 : ℝ) * ((f5 w) * (f17 w)) + ((63 / 200 : ℝ) * ((f5 w) * (f19 w)) + (207 / 1000 : ℝ) * ((f5 w) * (f20 w)))) + ((31 / 200 : ℝ) * ((f5 w) * ((-(cut2 w)))) + ((291 / 1000 : ℝ) * ((f5 w) * ((-(cut4 w)))) + (839 / 1000 : ℝ) * ((f5 w) * (cut6 w)))))))) + ((((((131 / 1000 : ℝ) * ((f6 w) * (f6 w)) + (319 / 1000 : ℝ) * ((f6 w) * (f7 w))) + ((49 / 1000 : ℝ) * ((f6 w) * (f9 w)) + ((601 / 1000 : ℝ) * ((f6 w) * (f15 w)) + (1 / 40 : ℝ) * ((f6 w) * (f16 w))))) + (((61 / 500 : ℝ) * ((f6 w) * (f17 w)) + ((93 / 1000 : ℝ) * ((f6 w) * ((-(cut3 w)))) + (501 / 1000 : ℝ) * ((f7 w) * (f13 w)))) + ((909 / 1000 : ℝ) * ((f7 w) * (f14 w)) + ((147 / 1000 : ℝ) * ((f7 w) * (cut6 w)) + (9 / 200 : ℝ) * ((f8 w) * (f10 w)))))) + ((((271 / 1000 : ℝ) * ((f8 w) * (f11 w)) + (253 / 1000 : ℝ) * ((f8 w) * (f16 w))) + ((463 / 1000 : ℝ) * ((f8 w) * ((-(cut3 w)))) + ((217 / 1000 : ℝ) * ((f8 w) * ((-(cut5 w)))) + (427 / 500 : ℝ) * ((f8 w) * (cut6 w))))) + (((13 / 500 : ℝ) * ((f9 w) * (f13 w)) + ((87 / 1000 : ℝ) * ((f10 w) * (f19 w)) + (131 / 125 : ℝ) * ((f10 w) * (cut6 w)))) + ((279 / 1000 : ℝ) * ((f13 w) * (f13 w)) + ((79 / 1000 : ℝ) * ((f13 w) * (f17 w)) + (13 / 200 : ℝ) * ((f13 w) * (f18 w))))))) + (((((283 / 1000 : ℝ) * ((f13 w) * ((-(cut5 w)))) + (249 / 200 : ℝ) * ((f13 w) * (cut6 w))) + ((43 / 1000 : ℝ) * ((f14 w) * (f14 w)) + ((179 / 500 : ℝ) * ((f15 w) * (f16 w)) + (3 / 100 : ℝ) * ((f15 w) * (f19 w))))) + (((2 / 125 : ℝ) * ((f17 w) * (f18 w)) + ((3 / 250 : ℝ) * ((f17 w) * (f19 w)) + (19 / 200 : ℝ) * ((f18 w) * (f19 w)))) + ((117 / 1000 : ℝ) * ((f19 w) * ((-(cut5 w)))) + ((441 / 1000 : ℝ) * ((f19 w) * (cut6 w)) + (109 / 1000 : ℝ) * ((f20 w) * ((-(cut3 w)))))))) + ((((261 / 1000 : ℝ) * ((f20 w) * ((-(cut5 w)))) + (281 / 1000 : ℝ) * ((f20 w) * (cut6 w))) + ((453 / 500 : ℝ) * ((cut0 w) * (cut6 w)) + ((627 / 1000 : ℝ) * (((-(cut3 w))) * ((-(cut3 w)))) + (397 / 1000 : ℝ) * (((-(cut3 w))) * ((-(cut5 w))))))) + (((279 / 500 : ℝ) * (((-(cut3 w))) * (cut6 w)) + ((37 / 1000 : ℝ) * (((-(cut5 w))) * ((-(cut5 w)))) + (1143 / 312500 : ℝ) * (w 0 * w 0))) + ((843 / 156250 : ℝ) * (w 0 * w 1) + ((8719 / 1250000 : ℝ) * (w 0 * w 2) + (1043 / 156250 : ℝ) * (w 0 * w 3)))))))) + (((((((7469 / 1250000 : ℝ) * (w 0 * w 4) + (4047 / 625000 : ℝ) * (w 0 * w 5)) + ((8069 / 1250000 : ℝ) * (w 0 * w 6) + ((7519 / 1250000 : ℝ) * (w 0 * w 7) + (2011 / 312500 : ℝ) * (w 0 * w 8)))) + (((4747 / 625000 : ℝ) * (w 0 * w 9) + (4347 / 625000 : ℝ) * (w 0 * w 10)) + ((8619 / 1250000 : ℝ) * (w 0 * w 11) + ((3597 / 625000 : ℝ) * (w 0 * w 12) + (1711 / 625000 : ℝ) * (w 1 * w 1))))) + ((((8819 / 1250000 : ℝ) * (w 1 * w 2) + (4847 / 625000 : ℝ) * (w 1 * w 3)) + ((8819 / 1250000 : ℝ) * (w 1 * w 4) + ((4097 / 625000 : ℝ) * (w 1 * w 5) + (9419 / 1250000 : ℝ) * (w 1 * w 6)))) + (((7619 / 1250000 : ℝ) * (w 1 * w 7) + ((509 / 78125 : ℝ) * (w 1 * w 8) + (2711 / 312500 : ℝ) * (w 1 * w 9))) + ((4397 / 625000 : ℝ) * (w 1 * w 10) + ((7469 / 1250000 : ℝ) * (w 1 * w 11) + (534 / 78125 : ℝ) * (w 1 * w 12)))))) + (((((2897 / 1250000 : ℝ) * (w 2 * w 2) + (7919 / 1250000 : ℝ) * (w 2 * w 3)) + ((4147 / 625000 : ℝ) * (w 2 * w 4) + ((7669 / 1250000 : ℝ) * (w 2 * w 5) + (4447 / 625000 : ℝ) * (w 2 * w 6)))) + (((3547 / 625000 : ℝ) * (w 2 * w 7) + ((6369 / 1250000 : ℝ) * (w 2 * w 8) + (9069 / 1250000 : ℝ) * (w 2 * w 9))) + ((8269 / 1250000 : ℝ) * (w 2 * w 10) + ((4097 / 625000 : ℝ) * (w 2 * w 11) + (9269 / 1250000 : ℝ) * (w 2 * w 12))))) + ((((943 / 312500 : ℝ) * (w 3 * w 3) + (7919 / 1250000 : ℝ) * (w 3 * w 4)) + ((1511 / 312500 : ℝ) * (w 3 * w 5) + ((8519 / 1250000 : ℝ) * (w 3 * w 6) + (6719 / 1250000 : ℝ) * (w 3 * w 7)))) + (((1811 / 312500 : ℝ) * (w 3 * w 8) + ((1243 / 156250 : ℝ) * (w 3 * w 9) + (1661 / 312500 : ℝ) * (w 3 * w 10))) + ((7819 / 1250000 : ℝ) * (w 3 * w 11) + ((4447 / 625000 : ℝ) * (w 3 * w 12) + (4147 / 1250000 : ℝ) * (w 4 * w 4))))))) + ((((((7669 / 1250000 : ℝ) * (w 4 * w 5) + (3197 / 625000 : ℝ) * (w 4 * w 6)) + ((1043 / 156250 : ℝ) * (w 4 * w 7) + ((7619 / 1250000 : ℝ) * (w 4 * w 8) + (6569 / 1250000 : ℝ) * (w 4 * w 9)))) + (((7019 / 1250000 : ℝ) * (w 4 * w 10) + ((434 / 78125 : ℝ) * (w 4 * w 11) + (8019 / 1250000 : ℝ) * (w 4 * w 12))) + ((1761 / 625000 : ℝ) * (w 5 * w 5) + ((8269 / 1250000 : ℝ) * (w 5 * w 6) + (8969 / 1250000 : ℝ) * (w 5 * w 7))))) + ((((4747 / 625000 : ℝ) * (w 5 * w 8) + (3597 / 625000 : ℝ) * (w 5 * w 9)) + ((3197 / 625000 : ℝ) * (w 5 * w 10) + ((8819 / 1250000 : ℝ) * (w 5 * w 11) + (3697 / 625000 : ℝ) * (w 5 * w 12)))) + (((3497 / 1250000 : ℝ) * (w 6 * w 6) + ((3847 / 625000 : ℝ) * (w 6 * w 7) + (8219 / 1250000 : ℝ) * (w 6 * w 8))) + ((5919 / 1250000 : ℝ) * (w 6 * w 9) + ((7619 / 1250000 : ℝ) * (w 6 * w 10) + (4397 / 625000 : ℝ) * (w 6 * w 11)))))) + (((((7369 / 1250000 : ℝ) * (w 6 * w 12) + (4197 / 1250000 : ℝ) * (w 7 * w 7)) + ((8919 / 1250000 : ℝ) * (w 7 * w 8) + ((5369 / 1250000 : ℝ) * (w 7 * w 9) + (8319 / 1250000 : ℝ) * (w 7 * w 10)))) + (((3497 / 625000 : ℝ) * (w 7 * w 11) + ((10569 / 1250000 : ℝ) * (w 7 * w 12) + (2361 / 625000 : ℝ) * (w 8 * w 8))) + ((893 / 156250 : ℝ) * (w 8 * w 9) + ((2211 / 312500 : ℝ) * (w 8 * w 10) + (10019 / 1250000 : ℝ) * (w 8 * w 11))))) + ((((3047 / 625000 : ℝ) * (w 8 * w 12) + (2461 / 625000 : ℝ) * (w 9 * w 9)) + ((3897 / 625000 : ℝ) * (w 9 * w 10) + ((6469 / 1250000 : ℝ) * (w 9 * w 11) + (4397 / 625000 : ℝ) * (w 9 * w 12)))) + (((359 / 156250 : ℝ) * (w 10 * w 10) + ((8169 / 1250000 : ℝ) * (w 10 * w 11) + (3997 / 625000 : ℝ) * (w 10 * w 12))) + ((4047 / 1250000 : ℝ) * (w 11 * w 11) + ((9169 / 1250000 : ℝ) * (w 11 * w 12) + (242 / 78125 : ℝ) * (w 12 * w 12))))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, cut5, cut6, cut7, cut8, cut9, take005_0, take005_1, take005_2, take005_3, take005_4, take005_5, take005_6] ; ring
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
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell005
end E128Session82f0
