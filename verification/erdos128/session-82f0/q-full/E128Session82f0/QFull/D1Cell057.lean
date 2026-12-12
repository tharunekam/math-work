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

def take057_0 (w : W) : W := fun i => match i.val with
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

def take057_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take057_2 (w : W) : W := fun i => match i.val with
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

def take057_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))

def take057_4 (w : W) : W := fun i => match i.val with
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

def take057_5 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => w 11
  | _ => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))

def take057_6 (w : W) : W := fun i => match i.val with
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

def take057_7 (w : W) : W := fun i => match i.val with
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

def take057_8 (w : W) : W := fun i => match i.val with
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

theorem cell057 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (_h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ (-(cut50 w)))
    (h41 : 0 ≤ cut59 w)
    (h42 : 0 ≤ (-(cut60 w)))
    (h43 : 0 ≤ cut61 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (cut45 w + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap0 : ∀ i, 0 ≤ take057_0 w i ∧ take057_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take057_0 w) = mass w / 2 := by
    norm_num [mass, take057_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut60 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut61 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap1 : ∀ i, 0 ≤ take057_1 w i ∧ take057_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take057_1 w) = mass w / 2 := by
    norm_num [mass, take057_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap2 : ∀ i, 0 ≤ take057_2 w i ∧ take057_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take057_2 w) = mass w / 2 := by
    norm_num [mass, take057_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + w 9) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap3 : ∀ i, 0 ≤ take057_3 w i ∧ take057_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take057_3 w) = mass w / 2 := by
    norm_num [mass, take057_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap4 : ∀ i, 0 ≤ take057_4 w i ∧ take057_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take057_4 w) = mass w / 2 := by
    norm_num [mass, take057_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi5 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut48 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap5 : ∀ i, 0 ≤ take057_5 w i ∧ take057_5 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
  have mass5 : mass (take057_5 w) = mass w / 2 := by
    norm_num [mass, take057_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap6 : ∀ i, 0 ≤ take057_6 w i ∧ take057_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take057_6 w) = mass w / 2 := by
    norm_num [mass, take057_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap7 : ∀ i, 0 ≤ take057_7 w i ∧ take057_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take057_7 w) = mass w / 2 := by
    norm_num [mass, take057_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61] ; ring
  have cap8 : ∀ i, 0 ≤ take057_8 w i ∧ take057_8 w i ≤ w i := by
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
  have mass8 : mass (take057_8 w) = mass w / 2 := by
    norm_num [mass, take057_8] ; ring
  have square0 : 0 ≤ (699 / 625000 : ℝ) * (((((4 * (w 0) + ((-6) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + (-3) * (w 5)))) + ((5 * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-2) * (w 9) + (-3) * (w 10)) + (4 * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (579 / 2000000 : ℝ) * (((((6 * (w 0) + (w 1 + (-2) * (w 2))) + ((-5) * (w 3) + (3 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + 8 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (8577 / 5000000 : ℝ) * (((((5 * (w 0) + (w 1 + (-(w 2)))) + ((-4) * (w 3) + (3 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + 6 * (w 9))) + (w 10 + ((-4) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (3951 / 2000000 : ℝ) * (((((3 * (w 0) + (w 1 + (-(w 2)))) + ((-3) * (w 3) + (2 * (w 5) + w 6))) + ((w 7 + ((-(w 8)) + 4 * (w 9))) + (w 10 + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((504451 / 10000000 : ℝ) * (energy (take057_0 w)) + (23093 / 312500 : ℝ) * (energy (take057_1 w))) + ((85619 / 1000000 : ℝ) * (energy (take057_2 w)) + (267083 / 2500000 : ℝ) * (energy (take057_3 w)))) + (((52451 / 400000 : ℝ) * (energy (take057_4 w)) + (75959 / 10000000 : ℝ) * (energy (take057_5 w))) + ((123431 / 1250000 : ℝ) * (energy (take057_6 w)) + ((511469 / 2500000 : ℝ) * (energy (take057_7 w)) + (2411493 / 10000000 : ℝ) * (energy (take057_8 w)))))) := by
    calc
      0 ≤ ((((((((1544269 / 10000000 : ℝ) * ((w 0) * (f8 w)) + (1195237 / 10000000 : ℝ) * ((w 0) * ((-(cut50 w))))) + ((219739 / 10000000 : ℝ) * ((w 1) * (cut45 w)) + ((149929 / 10000000 : ℝ) * ((w 1) * (cut46 w)) + (290829 / 5000000 : ℝ) * ((w 3) * (f4 w))))) + (((2074559 / 10000000 : ℝ) * ((w 3) * (f8 w)) + (654491 / 2500000 : ℝ) * ((w 6) * (cut45 w))) + ((1609403 / 10000000 : ℝ) * ((w 6) * (cut46 w)) + ((120091 / 5000000 : ℝ) * ((w 7) * (cut46 w)) + (25827 / 1250000 : ℝ) * ((w 8) * (f2 w)))))) + ((((306341 / 2500000 : ℝ) * ((w 12) * (f2 w)) + (3009 / 10000000 : ℝ) * ((f1 w) * (cut59 w))) + ((955251 / 2500000 : ℝ) * ((f2 w) * (f3 w)) + ((944513 / 10000000 : ℝ) * ((f2 w) * (f4 w)) + (4407 / 80000 : ℝ) * ((f2 w) * (f5 w))))) + (((171381 / 2500000 : ℝ) * ((f2 w) * (f8 w)) + ((338717 / 2000000 : ℝ) * ((f2 w) * (f10 w)) + (337051 / 10000000 : ℝ) * ((f2 w) * ((-(cut0 w)))))) + ((1071939 / 10000000 : ℝ) * ((f2 w) * (cut45 w)) + ((9947 / 78125 : ℝ) * ((f2 w) * (cut49 w)) + (696581 / 10000000 : ℝ) * ((f2 w) * (cut61 w))))))) + (((((2293639 / 10000000 : ℝ) * ((f3 w) * (f12 w)) + (3161381 / 10000000 : ℝ) * ((f3 w) * (f19 w))) + ((66401 / 2000000 : ℝ) * ((f4 w) * (f9 w)) + ((88237 / 5000000 : ℝ) * ((f4 w) * (f12 w)) + (313451 / 1000000 : ℝ) * ((f4 w) * (f19 w))))) + (((1086109 / 10000000 : ℝ) * ((f5 w) * (f20 w)) + ((1616113 / 10000000 : ℝ) * ((f5 w) * (cut46 w)) + (147823 / 1250000 : ℝ) * ((f5 w) * (cut59 w)))) + ((744593 / 10000000 : ℝ) * ((f6 w) * (f7 w)) + ((17393 / 156250 : ℝ) * ((f6 w) * (f8 w)) + (19389 / 1000000 : ℝ) * ((f6 w) * (f16 w)))))) + ((((656109 / 10000000 : ℝ) * ((f6 w) * (f20 w)) + (403963 / 1250000 : ℝ) * ((f7 w) * (f10 w))) + ((685201 / 10000000 : ℝ) * ((f7 w) * (f13 w)) + ((96703 / 1250000 : ℝ) * ((f7 w) * (f18 w)) + (437457 / 5000000 : ℝ) * ((f7 w) * (f20 w))))) + (((306173 / 5000000 : ℝ) * ((f7 w) * ((-(cut50 w)))) + ((240789 / 5000000 : ℝ) * ((f8 w) * (f9 w)) + (92927 / 625000 : ℝ) * ((f8 w) * (cut45 w)))) + ((109599 / 5000000 : ℝ) * ((f9 w) * (f20 w)) + ((1011277 / 2500000 : ℝ) * ((f9 w) * (cut46 w)) + (102381 / 625000 : ℝ) * ((f10 w) * ((-(cut0 w)))))))))) + ((((((43849 / 10000000 : ℝ) * ((f10 w) * ((-(cut50 w)))) + (285521 / 10000000 : ℝ) * ((f10 w) * (cut59 w))) + ((75701 / 10000000 : ℝ) * ((f10 w) * ((-(cut60 w)))) + ((140383 / 2500000 : ℝ) * ((f12 w) * (f17 w)) + (543717 / 10000000 : ℝ) * ((f12 w) * (f20 w))))) + (((4766629 / 10000000 : ℝ) * ((f12 w) * (cut46 w)) + (4928689 / 10000000 : ℝ) * ((f12 w) * ((-(cut50 w))))) + ((197331 / 10000000 : ℝ) * ((f12 w) * (cut61 w)) + ((119967 / 5000000 : ℝ) * ((f13 w) * (f20 w)) + (934277 / 10000000 : ℝ) * ((f13 w) * ((-(cut0 w)))))))) + ((((75209 / 5000000 : ℝ) * ((f13 w) * ((-(cut50 w)))) + (2214087 / 10000000 : ℝ) * ((f13 w) * (cut59 w))) + ((2060853 / 5000000 : ℝ) * ((f16 w) * (cut46 w)) + ((54541 / 10000000 : ℝ) * ((f16 w) * ((-(cut50 w)))) + (328481 / 10000000 : ℝ) * ((f18 w) * (f20 w))))) + (((481579 / 10000000 : ℝ) * ((f18 w) * (cut46 w)) + ((869943 / 2500000 : ℝ) * ((f18 w) * ((-(cut50 w)))) + (287521 / 5000000 : ℝ) * ((f18 w) * (cut59 w)))) + ((143101 / 625000 : ℝ) * ((f19 w) * (cut45 w)) + ((9397 / 312500 : ℝ) * ((f19 w) * (cut46 w)) + (439951 / 10000000 : ℝ) * ((f19 w) * (cut61 w))))))) + (((((111193 / 500000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (301227 / 10000000 : ℝ) * ((f20 w) * ((-(cut48 w))))) + ((1009599 / 5000000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((44551 / 400000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (730063 / 5000000 : ℝ) * (((-(cut0 w))) * ((-(cut48 w))))))) + (((102853 / 10000000 : ℝ) * (((-(cut0 w))) * ((-(cut50 w)))) + ((1416807 / 10000000 : ℝ) * (((-(cut0 w))) * (cut59 w)) + (1247 / 250000 : ℝ) * ((cut45 w) * (cut49 w)))) + ((39753 / 2500000 : ℝ) * ((cut46 w) * (cut46 w)) + ((303223 / 10000000 : ℝ) * ((cut46 w) * ((-(cut48 w)))) + (1248291 / 5000000 : ℝ) * ((cut46 w) * (cut59 w)))))) + ((((935903 / 10000000 : ℝ) * (((-(cut48 w))) * ((-(cut50 w)))) + (1262341 / 10000000 : ℝ) * (((-(cut50 w))) * (cut59 w))) + ((977931 / 10000000 : ℝ) * ((cut59 w) * (cut59 w)) + ((699 / 625000 : ℝ) * (((((4 * (w 0) + ((-6) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + (-3) * (w 5)))) + ((5 * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-2) * (w 9) + (-3) * (w 10)) + (4 * (w 11) + 3 * (w 12)))))) ^ 2) + (579 / 2000000 : ℝ) * (((((6 * (w 0) + (w 1 + (-2) * (w 2))) + ((-5) * (w 3) + (3 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + 8 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + (-3) * (w 12)))))) ^ 2)))) + (((8577 / 5000000 : ℝ) * (((((5 * (w 0) + (w 1 + (-(w 2)))) + ((-4) * (w 3) + (3 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + 6 * (w 9))) + (w 10 + ((-4) * (w 11) + (-3) * (w 12)))))) ^ 2) + ((3951 / 2000000 : ℝ) * (((((3 * (w 0) + (w 1 + (-(w 2)))) + ((-3) * (w 3) + (2 * (w 5) + w 6))) + ((w 7 + ((-(w 8)) + 4 * (w 9))) + (w 10 + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + (2619 / 80000000 : ℝ) * (w 0 * w 0))) + ((527 / 8000000 : ℝ) * (w 0 * w 1) + ((2717 / 40000000 : ℝ) * (w 0 * w 2) + (273 / 4000000 : ℝ) * (w 0 * w 3)))))))) + (((((((5389 / 80000000 : ℝ) * (w 0 * w 4) + (5227 / 80000000 : ℝ) * (w 0 * w 5)) + ((5367 / 80000000 : ℝ) * (w 0 * w 6) + ((83 / 1250000 : ℝ) * (w 0 * w 7) + (5371 / 80000000 : ℝ) * (w 0 * w 8)))) + (((637 / 10000000 : ℝ) * (w 0 * w 9) + (657 / 10000000 : ℝ) * (w 0 * w 10)) + ((2779 / 40000000 : ℝ) * (w 0 * w 11) + ((1369 / 20000000 : ℝ) * (w 0 * w 12) + (2731 / 80000000 : ℝ) * (w 1 * w 1))))) + ((((533 / 8000000 : ℝ) * (w 1 * w 2) + (1353 / 20000000 : ℝ) * (w 1 * w 3)) + ((1057 / 16000000 : ℝ) * (w 1 * w 4) + ((5379 / 80000000 : ℝ) * (w 1 * w 5) + (1051 / 16000000 : ℝ) * (w 1 * w 6)))) + (((671 / 10000000 : ℝ) * (w 1 * w 7) + ((5459 / 80000000 : ℝ) * (w 1 * w 8) + (669 / 10000000 : ℝ) * (w 1 * w 9))) + ((337 / 5000000 : ℝ) * (w 1 * w 10) + ((2659 / 40000000 : ℝ) * (w 1 * w 11) + (1331 / 20000000 : ℝ) * (w 1 * w 12)))))) + (((((2679 / 80000000 : ℝ) * (w 2 * w 2) + (661 / 10000000 : ℝ) * (w 2 * w 3)) + ((1077 / 16000000 : ℝ) * (w 2 * w 4) + ((43 / 640000 : ℝ) * (w 2 * w 5) + (1079 / 16000000 : ℝ) * (w 2 * w 6)))) + (((1341 / 20000000 : ℝ) * (w 2 * w 7) + ((1059 / 16000000 : ℝ) * (w 2 * w 8) + (1357 / 20000000 : ℝ) * (w 2 * w 9))) + ((1341 / 20000000 : ℝ) * (w 2 * w 10) + ((2657 / 40000000 : ℝ) * (w 2 * w 11) + (667 / 10000000 : ℝ) * (w 2 * w 12))))) + ((((2633 / 80000000 : ℝ) * (w 3 * w 3) + (5339 / 80000000 : ℝ) * (w 3 * w 4)) + ((1093 / 16000000 : ℝ) * (w 3 * w 5) + ((5357 / 80000000 : ℝ) * (w 3 * w 6) + (2699 / 40000000 : ℝ) * (w 3 * w 7)))) + (((5337 / 80000000 : ℝ) * (w 3 * w 8) + ((2787 / 40000000 : ℝ) * (w 3 * w 9) + (2723 / 40000000 : ℝ) * (w 3 * w 10))) + ((1297 / 20000000 : ℝ) * (w 3 * w 11) + ((2621 / 40000000 : ℝ) * (w 3 * w 12) + (1353 / 40000000 : ℝ) * (w 4 * w 4))))))) + ((((((533 / 8000000 : ℝ) * (w 4 * w 5) + (2699 / 40000000 : ℝ) * (w 4 * w 6)) + ((5359 / 80000000 : ℝ) * (w 4 * w 7) + ((2641 / 40000000 : ℝ) * (w 4 * w 8) + (5343 / 80000000 : ℝ) * (w 4 * w 9)))) + (((5327 / 80000000 : ℝ) * (w 4 * w 10) + ((5389 / 80000000 : ℝ) * (w 4 * w 11) + (5379 / 80000000 : ℝ) * (w 4 * w 12))) + ((167 / 5000000 : ℝ) * (w 5 * w 5) + ((1321 / 20000000 : ℝ) * (w 5 * w 6) + (5357 / 80000000 : ℝ) * (w 5 * w 7))))) + ((((339 / 5000000 : ℝ) * (w 5 * w 8) + (5253 / 80000000 : ℝ) * (w 5 * w 9)) + ((5349 / 80000000 : ℝ) * (w 5 * w 10) + ((1079 / 16000000 : ℝ) * (w 5 * w 11) + (5369 / 80000000 : ℝ) * (w 5 * w 12)))) + (((677 / 20000000 : ℝ) * (w 6 * w 6) + ((5329 / 80000000 : ℝ) * (w 6 * w 7) + (1329 / 20000000 : ℝ) * (w 6 * w 8))) + ((5241 / 80000000 : ℝ) * (w 6 * w 9) + ((5289 / 80000000 : ℝ) * (w 6 * w 10) + (5479 / 80000000 : ℝ) * (w 6 * w 11)))))) + (((((5429 / 80000000 : ℝ) * (w 6 * w 12) + (2677 / 80000000 : ℝ) * (w 7 * w 7)) + ((5373 / 80000000 : ℝ) * (w 7 * w 8) + ((2657 / 40000000 : ℝ) * (w 7 * w 9) + (2677 / 40000000 : ℝ) * (w 7 * w 10)))) + (((669 / 10000000 : ℝ) * (w 7 * w 11) + ((2687 / 40000000 : ℝ) * (w 7 * w 12) + (339 / 10000000 : ℝ) * (w 8 * w 8))) + ((1089 / 16000000 : ℝ) * (w 8 * w 9) + ((5413 / 80000000 : ℝ) * (w 8 * w 10) + (211 / 3200000 : ℝ) * (w 8 * w 11))))) + ((((5289 / 80000000 : ℝ) * (w 8 * w 12) + (101 / 3200000 : ℝ) * (w 9 * w 9)) + ((529 / 8000000 : ℝ) * (w 9 * w 10) + ((691 / 10000000 : ℝ) * (w 9 * w 11) + (2731 / 40000000 : ℝ) * (w 9 * w 12)))) + (((2677 / 80000000 : ℝ) * (w 10 * w 10) + ((671 / 10000000 : ℝ) * (w 10 * w 11) + (2683 / 40000000 : ℝ) * (w 10 * w 12))) + ((2643 / 80000000 : ℝ) * (w 11 * w 11) + ((1329 / 20000000 : ℝ) * (w 11 * w 12) + (533 / 16000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h17))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h36)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h25)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h31)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h22)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (mul_nonneg (by norm_num) (mul_nonneg h25 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h40)) (mul_nonneg (by norm_num) (mul_nonneg h26 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h40)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (mul_nonneg (by norm_num) (mul_nonneg h31 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h41)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (mul_nonneg (by norm_num) (mul_nonneg h36 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (add_nonneg square0 square1))) (add_nonneg (add_nonneg square2 (add_nonneg square3 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut60, cut61, take057_0, take057_1, take057_2, take057_3, take057_4, take057_5, take057_6, take057_7, take057_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take057_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take057_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take057_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take057_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take057_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take057_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take057_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take057_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take057_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell057
end E128Session82f0.QFull
