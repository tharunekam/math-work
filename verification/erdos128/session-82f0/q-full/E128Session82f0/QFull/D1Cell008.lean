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

def take008_0 (w : W) : W := fun i => match i.val with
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

def take008_1 (w : W) : W := fun i => match i.val with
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

def take008_2 (w : W) : W := fun i => match i.val with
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

def take008_3 (w : W) : W := fun i => match i.val with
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

def take008_4 (w : W) : W := fun i => match i.val with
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

def take008_5 (w : W) : W := fun i => match i.val with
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

def take008_6 (w : W) : W := fun i => match i.val with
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

theorem cell008 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ (-(cut7 w)))
    (h39 : 0 ≤ cut10 w)
    (h40 : 0 ≤ cut11 w) : Good w := by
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
      0 ≤ (((1 / 2 : ℝ) * (f3 w) + (f4 w + (1 / 2 : ℝ) * (f12 w))) + ((1 / 2 : ℝ) * (cut1 w) + ((1 / 2 : ℝ) * ((-(cut7 w))) + (1 / 2 : ℝ) * (cut11 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap0 : ∀ i, 0 ≤ take008_0 w i ∧ take008_0 w i ≤ w i := by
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
  have mass0 : mass (take008_0 w) = mass w / 2 := by
    norm_num [mass, take008_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap1 : ∀ i, 0 ≤ take008_1 w i ∧ take008_1 w i ≤ w i := by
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
  have mass1 : mass (take008_1 w) = mass w / 2 := by
    norm_num [mass, take008_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut10 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap2 : ∀ i, 0 ≤ take008_2 w i ∧ take008_2 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take008_2 w) = mass w / 2 := by
    norm_num [mass, take008_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut10 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap3 : ∀ i, 0 ≤ take008_3 w i ∧ take008_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take008_3 w) = mass w / 2 := by
    norm_num [mass, take008_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f10 w)) + (f19 w + (cut0 w + (-(cut7 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut11 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap4 : ∀ i, 0 ≤ take008_4 w i ∧ take008_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take008_4 w) = mass w / 2 := by
    norm_num [mass, take008_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi5 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap5 : ∀ i, 0 ≤ take008_5 w i ∧ take008_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take008_5 w) = mass w / 2 := by
    norm_num [mass, take008_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap6 : ∀ i, 0 ≤ take008_6 w i ∧ take008_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take008_6 w) = mass w / 2 := by
    norm_num [mass, take008_6] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - (((1 / 50 : ℝ) * (energy (take008_0 w)) + ((337 / 1000 : ℝ) * (energy (take008_1 w)) + (117 / 1000 : ℝ) * (energy (take008_2 w)))) + (((47 / 250 : ℝ) * (energy (take008_3 w)) + (217 / 1000 : ℝ) * (energy (take008_4 w))) + ((11 / 250 : ℝ) * (energy (take008_5 w)) + (77 / 1000 : ℝ) * (energy (take008_6 w))))) := by
    calc
      0 ≤ ((((((((9 / 1000 : ℝ) * ((w 0) * ((-(cut7 w)))) + (41 / 100 : ℝ) * ((w 2) * (cut1 w))) + ((11 / 40 : ℝ) * ((w 2) * (cut11 w)) + ((87 / 1000 : ℝ) * ((w 3) * ((-(cut7 w)))) + (16 / 125 : ℝ) * ((w 4) * (cut0 w))))) + (((37 / 1000 : ℝ) * ((w 5) * (cut1 w)) + (81 / 1000 : ℝ) * ((w 5) * (cut11 w))) + ((107 / 500 : ℝ) * ((f1 w) * (f17 w)) + ((12 / 125 : ℝ) * ((f1 w) * (f20 w)) + (77 / 1000 : ℝ) * ((f1 w) * (cut1 w)))))) + ((((181 / 1000 : ℝ) * ((f1 w) * (cut11 w)) + (11 / 125 : ℝ) * ((f2 w) * (f2 w))) + ((19 / 500 : ℝ) * ((f2 w) * (f15 w)) + ((43 / 125 : ℝ) * ((f2 w) * (f18 w)) + (67 / 500 : ℝ) * ((f2 w) * (f19 w))))) + (((57 / 500 : ℝ) * ((f2 w) * (f20 w)) + ((89 / 250 : ℝ) * ((f2 w) * ((-(cut3 w)))) + (3 / 25 : ℝ) * ((f2 w) * ((-(cut7 w)))))) + ((491 / 1000 : ℝ) * ((f2 w) * (cut11 w)) + ((9 / 125 : ℝ) * ((f3 w) * (f12 w)) + (17 / 250 : ℝ) * ((f3 w) * (f20 w))))))) + (((((19 / 125 : ℝ) * ((f3 w) * (cut1 w)) + (51 / 500 : ℝ) * ((f3 w) * (cut11 w))) + ((187 / 1000 : ℝ) * ((f4 w) * (f12 w)) + ((287 / 1000 : ℝ) * ((f4 w) * (f17 w)) + (59 / 500 : ℝ) * ((f4 w) * (f20 w))))) + (((27 / 100 : ℝ) * ((f4 w) * (cut0 w)) + ((13 / 500 : ℝ) * ((f5 w) * (f12 w)) + (87 / 1000 : ℝ) * ((f5 w) * (f15 w)))) + ((21 / 500 : ℝ) * ((f5 w) * (f18 w)) + ((16 / 125 : ℝ) * ((f5 w) * (f20 w)) + (183 / 1000 : ℝ) * ((f5 w) * ((-(cut3 w)))))))) + ((((29 / 1000 : ℝ) * ((f6 w) * (f20 w)) + (81 / 1000 : ℝ) * ((f6 w) * (cut0 w))) + ((147 / 1000 : ℝ) * ((f7 w) * (f19 w)) + ((67 / 1000 : ℝ) * ((f8 w) * (f12 w)) + (37 / 250 : ℝ) * ((f8 w) * (f18 w))))) + (((1 / 8 : ℝ) * ((f8 w) * (f20 w)) + ((53 / 500 : ℝ) * ((f8 w) * (cut1 w)) + (277 / 1000 : ℝ) * ((f8 w) * (cut11 w)))) + ((3 / 1000 : ℝ) * ((f9 w) * (f19 w)) + ((7 / 1000 : ℝ) * ((f10 w) * (f10 w)) + (439 / 1000 : ℝ) * ((f10 w) * (f12 w)))))))) + ((((((99 / 500 : ℝ) * ((f10 w) * (f14 w)) + (9 / 100 : ℝ) * ((f10 w) * (f17 w))) + ((139 / 1000 : ℝ) * ((f10 w) * (f18 w)) + ((33 / 250 : ℝ) * ((f10 w) * (cut1 w)) + (13 / 100 : ℝ) * ((f10 w) * ((-(cut3 w))))))) + (((189 / 1000 : ℝ) * ((f10 w) * (cut11 w)) + ((21 / 50 : ℝ) * ((f12 w) * (f19 w)) + (13 / 200 : ℝ) * ((f12 w) * (cut0 w)))) + ((59 / 1000 : ℝ) * ((f12 w) * ((-(cut3 w)))) + ((11 / 500 : ℝ) * ((f12 w) * (cut10 w)) + (29 / 1000 : ℝ) * ((f13 w) * ((-(cut3 w)))))))) + ((((1 / 50 : ℝ) * ((f13 w) * (cut10 w)) + (7 / 100 : ℝ) * ((f14 w) * (cut0 w))) + ((91 / 500 : ℝ) * ((f14 w) * ((-(cut3 w)))) + ((47 / 1000 : ℝ) * ((f14 w) * ((-(cut7 w)))) + (113 / 1000 : ℝ) * ((f15 w) * (f18 w))))) + (((29 / 1000 : ℝ) * ((f15 w) * (f19 w)) + ((29 / 1000 : ℝ) * ((f15 w) * (cut0 w)) + (87 / 500 : ℝ) * ((f16 w) * (f19 w)))) + ((3 / 50 : ℝ) * ((f16 w) * (cut10 w)) + ((7 / 40 : ℝ) * ((f17 w) * (f17 w)) + (2 / 25 : ℝ) * ((f17 w) * (f19 w))))))) + (((((483 / 1000 : ℝ) * ((f17 w) * (cut0 w)) + (83 / 500 : ℝ) * ((f17 w) * (cut1 w))) + ((137 / 1000 : ℝ) * ((f17 w) * (cut10 w)) + ((1 / 20 : ℝ) * ((f18 w) * (f18 w)) + (17 / 200 : ℝ) * ((f18 w) * (cut1 w))))) + (((1 / 50 : ℝ) * ((f18 w) * ((-(cut3 w)))) + ((133 / 1000 : ℝ) * ((f19 w) * (f19 w)) + (27 / 1000 : ℝ) * ((f19 w) * (cut10 w)))) + ((79 / 1000 : ℝ) * ((f19 w) * (cut11 w)) + ((51 / 1000 : ℝ) * ((f20 w) * (cut0 w)) + (3 / 125 : ℝ) * ((f20 w) * ((-(cut3 w)))))))) + ((((14 / 125 : ℝ) * ((f20 w) * ((-(cut7 w)))) + (49 / 125 : ℝ) * ((cut0 w) * (cut0 w))) + ((3 / 20 : ℝ) * ((cut1 w) * (cut1 w)) + ((39 / 250 : ℝ) * ((cut1 w) * (cut10 w)) + (81 / 1000 : ℝ) * (((-(cut3 w))) * ((-(cut3 w))))))) + (((9 / 200 : ℝ) * (((-(cut7 w))) * (cut11 w)) + ((303 / 1000 : ℝ) * ((cut10 w) * (cut11 w)) + (49 / 64000 : ℝ) * (w 0 * w 0))) + ((49 / 32000 : ℝ) * (w 0 * w 1) + ((73 / 32000 : ℝ) * (w 0 * w 2) + (33 / 6400 : ℝ) * (w 0 * w 3)))))))) + (((((((117 / 32000 : ℝ) * (w 0 * w 4) + (1 / 256 : ℝ) * (w 0 * w 5)) + ((73 / 32000 : ℝ) * (w 0 * w 6) + ((1 / 256 : ℝ) * (w 0 * w 7) + (73 / 32000 : ℝ) * (w 0 * w 8)))) + (((73 / 32000 : ℝ) * (w 0 * w 9) + (29 / 6400 : ℝ) * (w 0 * w 10)) + ((73 / 32000 : ℝ) * (w 0 * w 11) + ((73 / 32000 : ℝ) * (w 0 * w 12) + (49 / 64000 : ℝ) * (w 1 * w 1))))) + ((((73 / 32000 : ℝ) * (w 1 * w 2) + (133 / 32000 : ℝ) * (w 1 * w 3)) + ((117 / 32000 : ℝ) * (w 1 * w 4) + ((1 / 256 : ℝ) * (w 1 * w 5) + (21 / 6400 : ℝ) * (w 1 * w 6)))) + (((1 / 256 : ℝ) * (w 1 * w 7) + ((73 / 32000 : ℝ) * (w 1 * w 8) + (73 / 32000 : ℝ) * (w 1 * w 9))) + ((29 / 6400 : ℝ) * (w 1 * w 10) + ((73 / 32000 : ℝ) * (w 1 * w 11) + (73 / 32000 : ℝ) * (w 1 * w 12)))))) + (((((97 / 64000 : ℝ) * (w 2 * w 2) + (93 / 32000 : ℝ) * (w 2 * w 3)) + ((77 / 32000 : ℝ) * (w 2 * w 4) + ((17 / 6400 : ℝ) * (w 2 * w 5) + (129 / 32000 : ℝ) * (w 2 * w 6)))) + (((117 / 32000 : ℝ) * (w 2 * w 7) + ((161 / 32000 : ℝ) * (w 2 * w 8) + (97 / 32000 : ℝ) * (w 2 * w 9))) + ((21 / 6400 : ℝ) * (w 2 * w 10) + ((129 / 32000 : ℝ) * (w 2 * w 11) + (33 / 32000 : ℝ) * (w 2 * w 12))))) + ((((89 / 64000 : ℝ) * (w 3 * w 3) + (73 / 32000 : ℝ) * (w 3 * w 4)) + ((49 / 32000 : ℝ) * (w 3 * w 5) + ((93 / 32000 : ℝ) * (w 3 * w 6) + (81 / 32000 : ℝ) * (w 3 * w 7)))) + (((157 / 32000 : ℝ) * (w 3 * w 8) + ((93 / 32000 : ℝ) * (w 3 * w 9) + (37 / 32000 : ℝ) * (w 3 * w 10))) + ((157 / 32000 : ℝ) * (w 3 * w 11) + ((93 / 32000 : ℝ) * (w 3 * w 12) + (121 / 64000 : ℝ) * (w 4 * w 4))))))) + ((((((97 / 32000 : ℝ) * (w 4 * w 5) + (141 / 32000 : ℝ) * (w 4 * w 6)) + ((97 / 32000 : ℝ) * (w 4 * w 7) + ((109 / 32000 : ℝ) * (w 4 * w 8) + (77 / 32000 : ℝ) * (w 4 * w 9)))) + (((17 / 6400 : ℝ) * (w 4 * w 10) + ((141 / 32000 : ℝ) * (w 4 * w 11) + (109 / 32000 : ℝ) * (w 4 * w 12))) + ((73 / 64000 : ℝ) * (w 5 * w 5) + ((117 / 32000 : ℝ) * (w 5 * w 6) + (21 / 6400 : ℝ) * (w 5 * w 7))))) + ((((17 / 6400 : ℝ) * (w 5 * w 8) + (17 / 6400 : ℝ) * (w 5 * w 9)) + ((61 / 32000 : ℝ) * (w 5 * w 10) + ((117 / 32000 : ℝ) * (w 5 * w 11) + (117 / 32000 : ℝ) * (w 5 * w 12)))) + (((33 / 64000 : ℝ) * (w 6 * w 6) + ((149 / 32000 : ℝ) * (w 6 * w 7) + (33 / 32000 : ℝ) * (w 6 * w 8))) + ((129 / 32000 : ℝ) * (w 6 * w 9) + ((21 / 6400 : ℝ) * (w 6 * w 10) + (33 / 32000 : ℝ) * (w 6 * w 11)))))) + (((((13 / 6400 : ℝ) * (w 6 * w 12) + (73 / 64000 : ℝ) * (w 7 * w 7)) + ((149 / 32000 : ℝ) * (w 7 * w 8) + ((17 / 6400 : ℝ) * (w 7 * w 9) + (93 / 32000 : ℝ) * (w 7 * w 10)))) + (((117 / 32000 : ℝ) * (w 7 * w 11) + ((17 / 6400 : ℝ) * (w 7 * w 12) + (33 / 64000 : ℝ) * (w 8 * w 8))) + ((129 / 32000 : ℝ) * (w 8 * w 9) + ((21 / 6400 : ℝ) * (w 8 * w 10) + (33 / 32000 : ℝ) * (w 8 * w 11))))) + ((((13 / 6400 : ℝ) * (w 8 * w 12) + (97 / 64000 : ℝ) * (w 9 * w 9)) + ((21 / 6400 : ℝ) * (w 9 * w 10) + ((129 / 32000 : ℝ) * (w 9 * w 11) + (129 / 32000 : ℝ) * (w 9 * w 12)))) + (((49 / 64000 : ℝ) * (w 10 * w 10) + ((169 / 32000 : ℝ) * (w 10 * w 11) + (21 / 6400 : ℝ) * (w 10 * w 12))) + ((33 / 64000 : ℝ) * (w 11 * w 11) + ((97 / 32000 : ℝ) * (w 11 * w 12) + (161 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h38)) (mul_nonneg (by norm_num) (mul_nonneg h2 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h38)) (mul_nonneg (by norm_num) (mul_nonneg h4 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h25)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (mul_nonneg (by norm_num) (mul_nonneg h16 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h25)) (mul_nonneg (by norm_num) (mul_nonneg h18 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h39)) (mul_nonneg (by norm_num) (mul_nonneg h26 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h39)) (mul_nonneg (by norm_num) (mul_nonneg h27 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h38)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h34)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h30 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h40)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11, take008_0, take008_1, take008_2, take008_3, take008_4, take008_5, take008_6] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take008_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take008_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take008_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take008_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take008_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take008_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take008_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6]
#print axioms cell008
end E128Session82f0.QFull
