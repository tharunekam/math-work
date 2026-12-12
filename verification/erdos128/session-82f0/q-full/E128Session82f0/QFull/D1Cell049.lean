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

def take049_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take049_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take049_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take049_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take049_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take049_5 (w : W) : W := fun i => match i.val with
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

def take049_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take049_7 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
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
  | 11 => 0
  | _ => w 12

def take049_8 (w : W) : W := fun i => match i.val with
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

def take049_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell049 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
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
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ cut50 w)
    (h41 : 0 ≤ cut51 w)
    (h42 : 0 ≤ (-(cut52 w)))
    (h43 : 0 ≤ cut53 w)
    (h44 : 0 ≤ (-(cut54 w)))
    (h45 : 0 ≤ cut55 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut51 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut54 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap0 : ∀ i, 0 ≤ take049_0 w i ∧ take049_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take049_0 w) = mass w / 2 := by
    norm_num [mass, take049_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap1 : ∀ i, 0 ≤ take049_1 w i ∧ take049_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take049_1 w) = mass w / 2 := by
    norm_num [mass, take049_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap2 : ∀ i, 0 ≤ take049_2 w i ∧ take049_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take049_2 w) = mass w / 2 := by
    norm_num [mass, take049_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ (-(cut47 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap3 : ∀ i, 0 ≤ take049_3 w i ∧ take049_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take049_3 w) = mass w / 2 := by
    norm_num [mass, take049_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut50 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap4 : ∀ i, 0 ≤ take049_4 w i ∧ take049_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take049_4 w) = mass w / 2 := by
    norm_num [mass, take049_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f12 w) + (1 / 2 : ℝ) * (f13 w))) + ((1 / 2 : ℝ) * (f15 w) + (cut45 w + (1 / 2 : ℝ) * (cut46 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap5 : ∀ i, 0 ≤ take049_5 w i ∧ take049_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take049_5 w) = mass w / 2 := by
    norm_num [mass, take049_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap6 : ∀ i, 0 ≤ take049_6 w i ∧ take049_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take049_6 w) = mass w / 2 := by
    norm_num [mass, take049_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi7 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut50 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap7 : ∀ i, 0 ≤ take049_7 w i ∧ take049_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take049_7 w) = mass w / 2 := by
    norm_num [mass, take049_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap8 : ∀ i, 0 ≤ take049_8 w i ∧ take049_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take049_8 w) = mass w / 2 := by
    norm_num [mass, take049_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut54 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut55 w + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55] ; ring
  have cap9 : ∀ i, 0 ≤ take049_9 w i ∧ take049_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take049_9 w) = mass w / 2 := by
    norm_num [mass, take049_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1 / 20 : ℝ) * (energy (take049_0 w)) + (1057 / 10000 : ℝ) * (energy (take049_1 w))) + ((303 / 10000 : ℝ) * (energy (take049_2 w)) + ((127 / 2500 : ℝ) * (energy (take049_3 w)) + (241 / 1250 : ℝ) * (energy (take049_4 w))))) + (((1243 / 5000 : ℝ) * (energy (take049_5 w)) + (197 / 2500 : ℝ) * (energy (take049_6 w))) + ((171 / 2000 : ℝ) * (energy (take049_7 w)) + ((749 / 5000 : ℝ) * (energy (take049_8 w)) + (77 / 10000 : ℝ) * (energy (take049_9 w)))))) := by
    calc
      0 ≤ ((((((((347 / 10000 : ℝ) * ((w 1) * (f6 w)) + (2641 / 10000 : ℝ) * ((w 1) * (cut55 w))) + ((67 / 625 : ℝ) * ((w 4) * (f2 w)) + ((18 / 125 : ℝ) * ((w 4) * (cut45 w)) + (77 / 2500 : ℝ) * ((w 4) * (cut49 w))))) + (((1213 / 10000 : ℝ) * ((w 4) * ((-(cut54 w)))) + (503 / 10000 : ℝ) * ((w 6) * (f4 w))) + ((1809 / 5000 : ℝ) * ((w 10) * (f15 w)) + ((227 / 2000 : ℝ) * ((w 10) * (f17 w)) + (6 / 625 : ℝ) * ((f2 w) * (f2 w)))))) + ((((87 / 400 : ℝ) * ((f2 w) * (f3 w)) + (1139 / 10000 : ℝ) * ((f2 w) * (f4 w))) + ((151 / 2500 : ℝ) * ((f2 w) * (f7 w)) + ((1309 / 5000 : ℝ) * ((f2 w) * (f8 w)) + (2089 / 5000 : ℝ) * ((f2 w) * ((-(cut0 w))))))) + (((177 / 10000 : ℝ) * ((f2 w) * (cut45 w)) + (19 / 80 : ℝ) * ((f2 w) * (cut53 w))) + ((133 / 1250 : ℝ) * ((f3 w) * (f9 w)) + ((287 / 1250 : ℝ) * ((f3 w) * (f19 w)) + (27 / 5000 : ℝ) * ((f3 w) * (f20 w))))))) + (((((33 / 2000 : ℝ) * ((f3 w) * ((-(cut54 w)))) + (183 / 5000 : ℝ) * ((f4 w) * (f12 w))) + ((3579 / 10000 : ℝ) * ((f4 w) * (f19 w)) + ((691 / 10000 : ℝ) * ((f4 w) * (f20 w)) + (359 / 5000 : ℝ) * ((f4 w) * ((-(cut0 w))))))) + (((114 / 625 : ℝ) * ((f4 w) * (cut51 w)) + (509 / 10000 : ℝ) * ((f4 w) * ((-(cut52 w))))) + ((27 / 1250 : ℝ) * ((f4 w) * (cut55 w)) + ((177 / 2000 : ℝ) * ((f5 w) * (f20 w)) + (97 / 5000 : ℝ) * ((f6 w) * (f20 w)))))) + ((((299 / 5000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + (21 / 400 : ℝ) * ((f6 w) * (cut51 w))) + ((77 / 5000 : ℝ) * ((f7 w) * (f7 w)) + ((71 / 625 : ℝ) * ((f7 w) * ((-(cut0 w)))) + (419 / 2000 : ℝ) * ((f7 w) * (cut45 w))))) + (((81 / 5000 : ℝ) * ((f7 w) * (cut49 w)) + ((303 / 5000 : ℝ) * ((f7 w) * (cut50 w)) + (1547 / 10000 : ℝ) * ((f8 w) * (f19 w)))) + ((1923 / 10000 : ℝ) * ((f8 w) * (cut45 w)) + ((839 / 2500 : ℝ) * ((f8 w) * (cut55 w)) + (369 / 2000 : ℝ) * ((f10 w) * (f14 w)))))))) + ((((((167 / 1000 : ℝ) * ((f10 w) * (f19 w)) + (8 / 625 : ℝ) * ((f10 w) * (f20 w))) + ((1059 / 2500 : ℝ) * ((f10 w) * ((-(cut0 w)))) + ((23 / 625 : ℝ) * ((f10 w) * (cut46 w)) + (167 / 10000 : ℝ) * ((f10 w) * (cut51 w))))) + (((3847 / 10000 : ℝ) * ((f12 w) * (f15 w)) + (211 / 2000 : ℝ) * ((f12 w) * (f17 w))) + ((377 / 10000 : ℝ) * ((f12 w) * ((-(cut48 w)))) + ((67 / 625 : ℝ) * ((f12 w) * (cut55 w)) + (1927 / 10000 : ℝ) * ((f13 w) * (f16 w)))))) + ((((347 / 10000 : ℝ) * ((f13 w) * (f20 w)) + (347 / 5000 : ℝ) * ((f13 w) * ((-(cut0 w))))) + ((4467 / 10000 : ℝ) * ((f13 w) * (cut51 w)) + ((1021 / 10000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (1927 / 10000 : ℝ) * ((f15 w) * (f16 w))))) + (((723 / 10000 : ℝ) * ((f15 w) * (f19 w)) + ((117 / 2000 : ℝ) * ((f15 w) * (cut55 w)) + (509 / 10000 : ℝ) * ((f16 w) * (f16 w)))) + ((3477 / 10000 : ℝ) * ((f19 w) * (cut53 w)) + ((1497 / 10000 : ℝ) * ((f20 w) * (cut45 w)) + (2289 / 10000 : ℝ) * ((f20 w) * ((-(cut48 w))))))))) + (((((119 / 5000 : ℝ) * ((f20 w) * (cut50 w)) + (67 / 10000 : ℝ) * ((f20 w) * (cut53 w))) + ((37 / 1250 : ℝ) * ((f20 w) * (cut55 w)) + ((2279 / 10000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (4441 / 10000 : ℝ) * (((-(cut0 w))) * (cut55 w))))) + (((32 / 625 : ℝ) * ((cut45 w) * (cut45 w)) + (641 / 2000 : ℝ) * ((cut45 w) * (cut51 w))) + ((347 / 5000 : ℝ) * ((cut45 w) * (cut53 w)) + ((561 / 10000 : ℝ) * ((cut46 w) * (cut51 w)) + (99 / 2500 : ℝ) * (((-(cut48 w))) * (cut51 w)))))) + ((((73 / 2000 : ℝ) * ((cut50 w) * (cut50 w)) + (1103 / 10000 : ℝ) * ((cut51 w) * (cut53 w))) + ((839 / 10000 : ℝ) * ((cut51 w) * (cut55 w)) + ((187 / 640000 : ℝ) * (w 0 * w 0) + (211 / 320000 : ℝ) * (w 0 * w 1)))) + (((67 / 320000 : ℝ) * (w 0 * w 2) + ((83 / 320000 : ℝ) * (w 0 * w 3) + (51 / 320000 : ℝ) * (w 0 * w 4))) + ((207 / 320000 : ℝ) * (w 0 * w 5) + ((323 / 320000 : ℝ) * (w 0 * w 6) + (191 / 320000 : ℝ) * (w 0 * w 7)))))))) + (((((((243 / 320000 : ℝ) * (w 0 * w 8) + (127 / 320000 : ℝ) * (w 0 * w 9)) + ((179 / 320000 : ℝ) * (w 0 * w 10) + ((271 / 320000 : ℝ) * (w 0 * w 11) + (123 / 320000 : ℝ) * (w 0 * w 12)))) + (((47 / 128000 : ℝ) * (w 1 * w 1) + (123 / 320000 : ℝ) * (w 1 * w 2)) + ((3 / 12800 : ℝ) * (w 1 * w 3) + ((43 / 320000 : ℝ) * (w 1 * w 4) + (167 / 320000 : ℝ) * (w 1 * w 5))))) + ((((219 / 320000 : ℝ) * (w 1 * w 6) + (183 / 320000 : ℝ) * (w 1 * w 7)) + ((47 / 64000 : ℝ) * (w 1 * w 8) + ((119 / 320000 : ℝ) * (w 1 * w 9) + (171 / 320000 : ℝ) * (w 1 * w 10)))) + (((231 / 320000 : ℝ) * (w 1 * w 11) + (147 / 320000 : ℝ) * (w 1 * w 12)) + ((203 / 640000 : ℝ) * (w 2 * w 2) + ((123 / 320000 : ℝ) * (w 2 * w 3) + (123 / 320000 : ℝ) * (w 2 * w 4)))))) + (((((247 / 320000 : ℝ) * (w 2 * w 5) + (299 / 320000 : ℝ) * (w 2 * w 6)) + ((231 / 320000 : ℝ) * (w 2 * w 7) + ((31 / 64000 : ℝ) * (w 2 * w 8) + (27 / 64000 : ℝ) * (w 2 * w 9)))) + (((251 / 320000 : ℝ) * (w 2 * w 10) + (151 / 320000 : ℝ) * (w 2 * w 11)) + ((163 / 320000 : ℝ) * (w 2 * w 12) + ((47 / 128000 : ℝ) * (w 3 * w 3) + (47 / 64000 : ℝ) * (w 3 * w 4))))) + ((((231 / 320000 : ℝ) * (w 3 * w 5) + (91 / 320000 : ℝ) * (w 3 * w 6)) + ((247 / 320000 : ℝ) * (w 3 * w 7) + ((107 / 320000 : ℝ) * (w 3 * w 8) + (311 / 320000 : ℝ) * (w 3 * w 9)))) + (((171 / 320000 : ℝ) * (w 3 * w 10) + ((231 / 320000 : ℝ) * (w 3 * w 11) + (83 / 320000 : ℝ) * (w 3 * w 12))) + ((17263 / 128000 : ℝ) * (w 4 * w 4) + ((199 / 320000 : ℝ) * (w 4 * w 5) + (91 / 320000 : ℝ) * (w 4 * w 6))))))) + ((((((43 / 64000 : ℝ) * (w 4 * w 7) + (139 / 320000 : ℝ) * (w 4 * w 8)) + ((279 / 320000 : ℝ) * (w 4 * w 9) + ((171 / 320000 : ℝ) * (w 4 * w 10) + (231 / 320000 : ℝ) * (w 4 * w 11)))) + (((147 / 320000 : ℝ) * (w 4 * w 12) + (99 / 640000 : ℝ) * (w 5 * w 5)) + ((23 / 320000 : ℝ) * (w 5 * w 6) + ((147 / 320000 : ℝ) * (w 5 * w 7) + (71 / 320000 : ℝ) * (w 5 * w 8))))) + ((((211 / 320000 : ℝ) * (w 5 * w 9) + (39 / 320000 : ℝ) * (w 5 * w 10)) + ((163 / 320000 : ℝ) * (w 5 * w 11) + ((7 / 12800 : ℝ) * (w 5 * w 12) + (203 / 640000 : ℝ) * (w 6 * w 6)))) + (((7 / 320000 : ℝ) * (w 6 * w 7) + ((283 / 320000 : ℝ) * (w 6 * w 8) + (71 / 320000 : ℝ) * (w 6 * w 9))) + ((219 / 320000 : ℝ) * (w 6 * w 10) + ((23 / 320000 : ℝ) * (w 6 * w 11) + (71 / 64000 : ℝ) * (w 6 * w 12)))))) + (((((39 / 128000 : ℝ) * (w 7 * w 7) + (11 / 64000 : ℝ) * (w 7 * w 8)) + ((227 / 320000 : ℝ) * (w 7 * w 9) + ((11 / 64000 : ℝ) * (w 7 * w 10) + (147 / 320000 : ℝ) * (w 7 * w 11)))) + (((127 / 320000 : ℝ) * (w 7 * w 12) + (363 / 640000 : ℝ) * (w 8 * w 8)) + ((119 / 320000 : ℝ) * (w 8 * w 9) + ((267 / 320000 : ℝ) * (w 8 * w 10) + (27 / 64000 : ℝ) * (w 8 * w 11))))) + ((((243 / 320000 : ℝ) * (w 8 * w 12) + (259 / 640000 : ℝ) * (w 9 * w 9)) + ((119 / 320000 : ℝ) * (w 9 * w 10) + ((179 / 320000 : ℝ) * (w 9 * w 11) + (19 / 64000 : ℝ) * (w 9 * w 12)))) + (((299 / 640000 : ℝ) * (w 10 * w 10) + ((71 / 320000 : ℝ) * (w 10 * w 11) + (11 / 12800 : ℝ) * (w 10 * w 12))) + ((163 / 640000 : ℝ) * (w 11 * w 11) + ((111 / 320000 : ℝ) * (w 11 * w 12) + (251 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h1 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h35)) (mul_nonneg (by norm_num) (mul_nonneg h4 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h44)) (mul_nonneg (by norm_num) (mul_nonneg h6 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h44)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h45)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h45)) (mul_nonneg (by norm_num) (mul_nonneg h26 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h28 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h45)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h45))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h41)) (mul_nonneg (by norm_num) (mul_nonneg h38 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (mul_nonneg (by norm_num) (mul_nonneg h41 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut51, cut52, cut53, cut54, cut55, take049_0, take049_1, take049_2, take049_3, take049_4, take049_5, take049_6, take049_7, take049_8, take049_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take049_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take049_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take049_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take049_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take049_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take049_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take049_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take049_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take049_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take049_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell049
end E128Session82f0.QFull
