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

def take069_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))

def take069_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take069_2 (w : W) : W := fun i => match i.val with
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

def take069_3 (w : W) : W := fun i => match i.val with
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

def take069_4 (w : W) : W := fun i => match i.val with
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

def take069_5 (w : W) : W := fun i => match i.val with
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

def take069_6 (w : W) : W := fun i => match i.val with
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

def take069_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take069_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take069_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take069_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take069_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take069_12 (w : W) : W := fun i => match i.val with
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

theorem cell069 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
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
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ (-(cut46 w)))
    (h37 : 0 ≤ (-(cut63 w)))
    (h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ (-(cut66 w)))
    (h40 : 0 ≤ cut71 w)
    (h41 : 0 ≤ cut72 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut46 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap0 : ∀ i, 0 ≤ take069_0 w i ∧ take069_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take069_0 w) = mass w / 2 := by
    norm_num [mass, take069_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap1 : ∀ i, 0 ≤ take069_1 w i ∧ take069_1 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take069_1 w) = mass w / 2 := by
    norm_num [mass, take069_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap2 : ∀ i, 0 ≤ take069_2 w i ∧ take069_2 w i ≤ w i := by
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
  have mass2 : mass (take069_2 w) = mass w / 2 := by
    norm_num [mass, take069_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap3 : ∀ i, 0 ≤ take069_3 w i ∧ take069_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take069_3 w) = mass w / 2 := by
    norm_num [mass, take069_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap4 : ∀ i, 0 ≤ take069_4 w i ∧ take069_4 w i ≤ w i := by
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
  have mass4 : mass (take069_4 w) = mass w / 2 := by
    norm_num [mass, take069_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f14 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap5 : ∀ i, 0 ≤ take069_5 w i ∧ take069_5 w i ≤ w i := by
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
  have mass5 : mass (take069_5 w) = mass w / 2 := by
    norm_num [mass, take069_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap6 : ∀ i, 0 ≤ take069_6 w i ∧ take069_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take069_6 w) = mass w / 2 := by
    norm_num [mass, take069_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f17 w)) + (f18 w + (cut45 w + (-(cut66 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut72 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap7 : ∀ i, 0 ≤ take069_7 w i ∧ take069_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take069_7 w) = mass w / 2 := by
    norm_num [mass, take069_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f16 w)) + (f18 w + ((-(cut66 w)) + cut72 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap8 : ∀ i, 0 ≤ take069_8 w i ∧ take069_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take069_8 w) = mass w / 2 := by
    norm_num [mass, take069_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (2 * (f18 w) + ((-(cut66 w)) + cut72 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi9 : 0 ≤ w 8 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut46 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap9 : ∀ i, 0 ≤ take069_9 w i ∧ take069_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take069_9 w) = mass w / 2 := by
    norm_num [mass, take069_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f18 w)) + (f19 w + ((-(cut46 w)) + cut72 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap10 : ∀ i, 0 ≤ take069_10 w i ∧ take069_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take069_10 w) = mass w / 2 := by
    norm_num [mass, take069_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut66 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi11 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap11 : ∀ i, 0 ≤ take069_11 w i ∧ take069_11 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take069_11 w) = mass w / 2 := by
    norm_num [mass, take069_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut46 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72] ; ring
  have cap12 : ∀ i, 0 ≤ take069_12 w i ∧ take069_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take069_12 w) = mass w / 2 := by
    norm_num [mass, take069_12] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((43 / 5000 : ℝ) * (energy (take069_0 w)) + ((39 / 2000 : ℝ) * (energy (take069_1 w)) + (21 / 2500 : ℝ) * (energy (take069_2 w)))) + ((309 / 2500 : ℝ) * (energy (take069_3 w)) + ((629 / 5000 : ℝ) * (energy (take069_4 w)) + (109 / 1000 : ℝ) * (energy (take069_5 w))))) + (((2173 / 10000 : ℝ) * (energy (take069_6 w)) + ((19 / 500 : ℝ) * (energy (take069_7 w)) + (3 / 625 : ℝ) * (energy (take069_8 w)))) + (((359 / 2500 : ℝ) * (energy (take069_9 w)) + (227 / 2500 : ℝ) * (energy (take069_10 w))) + ((13 / 1000 : ℝ) * (energy (take069_11 w)) + (61 / 625 : ℝ) * (energy (take069_12 w)))))) := by
    calc
      0 ≤ ((((((((1199 / 10000 : ℝ) * ((w 0) * (f2 w)) + (291 / 2500 : ℝ) * ((w 0) * ((-(cut66 w))))) + ((291 / 2500 : ℝ) * ((w 1) * (cut45 w)) + ((427 / 5000 : ℝ) * ((w 2) * ((-(cut46 w)))) + (1373 / 10000 : ℝ) * ((w 3) * (f2 w))))) + (((147 / 1250 : ℝ) * ((w 3) * (f6 w)) + (97 / 10000 : ℝ) * ((w 3) * (f8 w))) + ((271 / 1250 : ℝ) * ((w 3) * (f15 w)) + ((307 / 5000 : ℝ) * ((w 3) * (f20 w)) + (671 / 5000 : ℝ) * ((w 3) * ((-(cut66 w)))))))) + ((((797 / 10000 : ℝ) * ((w 4) * (cut72 w)) + (53 / 2000 : ℝ) * ((w 5) * ((-(cut46 w))))) + ((761 / 10000 : ℝ) * ((w 8) * (f2 w)) + ((229 / 2000 : ℝ) * ((w 10) * (f13 w)) + (2429 / 10000 : ℝ) * ((w 10) * (f17 w))))) + (((39 / 625 : ℝ) * ((w 10) * ((-(cut46 w)))) + (1421 / 10000 : ℝ) * ((w 10) * (cut72 w))) + ((547 / 2500 : ℝ) * ((f0 w) * (f2 w)) + ((27 / 250 : ℝ) * ((f0 w) * ((-(cut46 w)))) + (1563 / 5000 : ℝ) * ((f0 w) * (cut72 w))))))) + (((((291 / 2500 : ℝ) * ((f1 w) * ((-(cut46 w)))) + (1183 / 10000 : ℝ) * ((f1 w) * (cut72 w))) + ((2893 / 10000 : ℝ) * ((f2 w) * (f3 w)) + ((59 / 500 : ℝ) * ((f2 w) * (f15 w)) + (41 / 500 : ℝ) * ((f2 w) * (f16 w))))) + (((1803 / 10000 : ℝ) * ((f2 w) * (f17 w)) + (1863 / 10000 : ℝ) * ((f2 w) * (f18 w))) + ((317 / 2500 : ℝ) * ((f2 w) * (f20 w)) + ((863 / 2500 : ℝ) * ((f2 w) * (cut45 w)) + (243 / 2500 : ℝ) * ((f2 w) * (cut65 w)))))) + ((((167 / 2500 : ℝ) * ((f2 w) * (cut71 w)) + (1337 / 5000 : ℝ) * ((f3 w) * (f6 w))) + ((909 / 10000 : ℝ) * ((f5 w) * ((-(cut0 w)))) + ((2191 / 5000 : ℝ) * ((f5 w) * (cut72 w)) + (2213 / 10000 : ℝ) * ((f6 w) * (f6 w))))) + (((91 / 2500 : ℝ) * ((f6 w) * (f7 w)) + (381 / 10000 : ℝ) * ((f6 w) * (f9 w))) + ((1701 / 10000 : ℝ) * ((f6 w) * ((-(cut0 w)))) + ((1901 / 10000 : ℝ) * ((f6 w) * (cut45 w)) + (1063 / 5000 : ℝ) * ((f7 w) * (f20 w)))))))) + ((((((443 / 2500 : ℝ) * ((f7 w) * (cut72 w)) + (763 / 10000 : ℝ) * ((f8 w) * (f12 w))) + ((19 / 10000 : ℝ) * ((f9 w) * (f13 w)) + ((1881 / 10000 : ℝ) * ((f9 w) * (f16 w)) + (139 / 5000 : ℝ) * ((f9 w) * (f17 w))))) + (((3559 / 10000 : ℝ) * ((f9 w) * (cut45 w)) + (661 / 2500 : ℝ) * ((f9 w) * (cut72 w))) + ((257 / 5000 : ℝ) * ((f10 w) * (f18 w)) + ((383 / 10000 : ℝ) * ((f12 w) * (f15 w)) + (563 / 10000 : ℝ) * ((f12 w) * (f16 w)))))) + ((((231 / 1250 : ℝ) * ((f12 w) * (f18 w)) + (543 / 10000 : ℝ) * ((f12 w) * (cut45 w))) + ((39 / 1250 : ℝ) * ((f12 w) * ((-(cut46 w)))) + ((1061 / 10000 : ℝ) * ((f12 w) * ((-(cut63 w)))) + (1183 / 10000 : ℝ) * ((f13 w) * (f17 w))))) + (((2717 / 10000 : ℝ) * ((f17 w) * (f19 w)) + (1151 / 10000 : ℝ) * ((f17 w) * (cut71 w))) + ((1443 / 10000 : ℝ) * ((f17 w) * (cut72 w)) + ((1357 / 10000 : ℝ) * ((f18 w) * (f18 w)) + (1397 / 10000 : ℝ) * ((f19 w) * (cut45 w))))))) + (((((39 / 500 : ℝ) * ((f19 w) * ((-(cut63 w)))) + (91 / 2000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((61 / 5000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + ((1151 / 10000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + (463 / 5000 : ℝ) * (((-(cut0 w))) * ((-(cut66 w))))))) + (((1 / 1000 : ℝ) * ((cut45 w) * ((-(cut46 w)))) + (1281 / 10000 : ℝ) * ((cut45 w) * ((-(cut66 w))))) + ((547 / 10000 : ℝ) * ((cut45 w) * (cut72 w)) + ((139 / 5000 : ℝ) * (((-(cut46 w))) * ((-(cut46 w)))) + (451 / 10000 : ℝ) * (((-(cut63 w))) * (cut72 w)))))) + ((((177 / 1250 : ℝ) * (((-(cut66 w))) * ((-(cut66 w)))) + (1217 / 10000 : ℝ) * (((-(cut66 w))) * (cut72 w))) + ((203 / 640000 : ℝ) * (w 0 * w 0) + ((223 / 320000 : ℝ) * (w 0 * w 1) + (303 / 320000 : ℝ) * (w 0 * w 2)))) + (((3 / 2560 : ℝ) * (w 0 * w 3) + ((399 / 320000 : ℝ) * (w 0 * w 4) + (407 / 320000 : ℝ) * (w 0 * w 5))) + ((343 / 320000 : ℝ) * (w 0 * w 6) + ((399 / 320000 : ℝ) * (w 0 * w 7) + (227 / 320000 : ℝ) * (w 0 * w 8)))))))) + (((((((59 / 64000 : ℝ) * (w 0 * w 9) + (423 / 320000 : ℝ) * (w 0 * w 10)) + ((303 / 320000 : ℝ) * (w 0 * w 11) + ((327 / 320000 : ℝ) * (w 0 * w 12) + (243 / 640000 : ℝ) * (w 1 * w 1)))) + (((323 / 320000 : ℝ) * (w 1 * w 2) + (331 / 320000 : ℝ) * (w 1 * w 3)) + ((387 / 320000 : ℝ) * (w 1 * w 4) + ((79 / 64000 : ℝ) * (w 1 * w 5) + (299 / 320000 : ℝ) * (w 1 * w 6))))) + ((((387 / 320000 : ℝ) * (w 1 * w 7) + (43 / 64000 : ℝ) * (w 1 * w 8)) + ((283 / 320000 : ℝ) * (w 1 * w 9) + ((411 / 320000 : ℝ) * (w 1 * w 10) + (291 / 320000 : ℝ) * (w 1 * w 11)))) + (((347 / 320000 : ℝ) * (w 1 * w 12) + (339 / 640000 : ℝ) * (w 2 * w 2)) + ((63 / 64000 : ℝ) * (w 2 * w 3) + ((339 / 320000 : ℝ) * (w 2 * w 4) + (63 / 64000 : ℝ) * (w 2 * w 5)))))) + (((((63 / 64000 : ℝ) * (w 2 * w 6) + (307 / 320000 : ℝ) * (w 2 * w 7)) + ((59 / 64000 : ℝ) * (w 2 * w 8) + ((299 / 320000 : ℝ) * (w 2 * w 9) + (299 / 320000 : ℝ) * (w 2 * w 10)))) + (((339 / 320000 : ℝ) * (w 2 * w 11) + (331 / 320000 : ℝ) * (w 2 * w 12)) + ((291 / 640000 : ℝ) * (w 3 * w 3) + ((63 / 64000 : ℝ) * (w 3 * w 4) + (323 / 320000 : ℝ) * (w 3 * w 5))))) + ((((291 / 320000 : ℝ) * (w 3 * w 6) + (63 / 64000 : ℝ) * (w 3 * w 7)) + ((303 / 320000 : ℝ) * (w 3 * w 8) + ((339 / 320000 : ℝ) * (w 3 * w 9) + (11 / 12800 : ℝ) * (w 3 * w 10)))) + (((379 / 320000 : ℝ) * (w 3 * w 11) + ((307 / 320000 : ℝ) * (w 3 * w 12) + (11 / 25600 : ℝ) * (w 4 * w 4))) + ((283 / 320000 : ℝ) * (w 4 * w 5) + ((63 / 64000 : ℝ) * (w 4 * w 6) + (307 / 320000 : ℝ) * (w 4 * w 7))))))) + ((((((359 / 320000 : ℝ) * (w 4 * w 8) + (363 / 320000 : ℝ) * (w 4 * w 9)) + ((267 / 320000 : ℝ) * (w 4 * w 10) + ((371 / 320000 : ℝ) * (w 4 * w 11) + (299 / 320000 : ℝ) * (w 4 * w 12)))) + (((291 / 640000 : ℝ) * (w 5 * w 5) + (323 / 320000 : ℝ) * (w 5 * w 6)) + ((283 / 320000 : ℝ) * (w 5 * w 7) + ((399 / 320000 : ℝ) * (w 5 * w 8) + (339 / 320000 : ℝ) * (w 5 * w 9))))) + ((((307 / 320000 : ℝ) * (w 5 * w 10) + (63 / 64000 : ℝ) * (w 5 * w 11)) + ((307 / 320000 : ℝ) * (w 5 * w 12) + ((71 / 128000 : ℝ) * (w 6 * w 6) + (63 / 64000 : ℝ) * (w 6 * w 7)))) + (((431 / 320000 : ℝ) * (w 6 * w 8) + (339 / 320000 : ℝ) * (w 6 * w 9)) + ((371 / 320000 : ℝ) * (w 6 * w 10) + ((283 / 320000 : ℝ) * (w 6 * w 11) + (339 / 320000 : ℝ) * (w 6 * w 12)))))) + (((((11 / 25600 : ℝ) * (w 7 * w 7) + (359 / 320000 : ℝ) * (w 7 * w 8)) + ((363 / 320000 : ℝ) * (w 7 * w 9) + ((331 / 320000 : ℝ) * (w 7 * w 10) + (339 / 320000 : ℝ) * (w 7 * w 11)))) + (((299 / 320000 : ℝ) * (w 7 * w 12) + (63 / 128000 : ℝ) * (w 8 * w 8)) + ((319 / 320000 : ℝ) * (w 8 * w 9) + ((351 / 320000 : ℝ) * (w 8 * w 10) + (327 / 320000 : ℝ) * (w 8 * w 11))))) + ((((319 / 320000 : ℝ) * (w 8 * w 12) + (323 / 640000 : ℝ) * (w 9 * w 9)) + ((71 / 64000 : ℝ) * (w 9 * w 10) + ((331 / 320000 : ℝ) * (w 9 * w 11) + (323 / 320000 : ℝ) * (w 9 * w 12)))) + (((76803 / 640000 : ℝ) * (w 10 * w 10) + ((79 / 64000 : ℝ) * (w 10 * w 11) + (227 / 320000 : ℝ) * (w 10 * w 12))) + ((11 / 25600 : ℝ) * (w 11 * w 11) + ((331 / 320000 : ℝ) * (w 11 * w 12) + (323 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h19)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h33)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h41)) (mul_nonneg (by norm_num) (mul_nonneg h5 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h26)) (mul_nonneg (by norm_num) (mul_nonneg h10 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h36)) (mul_nonneg (by norm_num) (mul_nonneg h10 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h36)) (mul_nonneg (by norm_num) (mul_nonneg h13 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h36)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h16 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h41)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h41)) (mul_nonneg (by norm_num) (mul_nonneg h21 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h29)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (mul_nonneg (by norm_num) (mul_nonneg h26 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h36)) (mul_nonneg (by norm_num) (mul_nonneg h37 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) (mul_nonneg (by norm_num) (mul_nonneg h39 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut71, cut72, take069_0, take069_1, take069_2, take069_3, take069_4, take069_5, take069_6, take069_7, take069_8, take069_9, take069_10, take069_11, take069_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take069_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take069_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take069_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take069_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take069_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take069_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take069_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take069_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take069_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take069_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take069_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take069_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take069_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell069
end E128Session82f0.QFull
