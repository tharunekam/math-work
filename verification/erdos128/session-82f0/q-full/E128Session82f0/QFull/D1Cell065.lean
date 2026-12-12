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

def take065_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take065_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take065_2 (w : W) : W := fun i => match i.val with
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

def take065_3 (w : W) : W := fun i => match i.val with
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

def take065_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))
  | 11 => 0
  | _ => w 12

def take065_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 11 => 0
  | _ => w 12

def take065_6 (w : W) : W := fun i => match i.val with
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

def take065_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take065_8 (w : W) : W := fun i => match i.val with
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

def take065_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 10 + w 12)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell065 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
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
    (_h37 : 0 ≤ (-(cut63 w)))
    (h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ cut66 w)
    (h40 : 0 ≤ (-(cut67 w)))
    (h41 : 0 ≤ cut68 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ cut68 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f3 w + f10 w) + (f14 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap0 : ∀ i, 0 ≤ take065_0 w i ∧ take065_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take065_0 w) = mass w / 2 := by
    norm_num [mass, take065_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ cut68 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi1 : 0 ≤ w 8 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f3 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap1 : ∀ i, 0 ≤ take065_1 w i ∧ take065_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take065_1 w) = mass w / 2 := by
    norm_num [mass, take065_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut63 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap2 : ∀ i, 0 ≤ take065_2 w i ∧ take065_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take065_2 w) = mass w / 2 := by
    norm_num [mass, take065_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap3 : ∀ i, 0 ≤ take065_3 w i ∧ take065_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take065_3 w) = mass w / 2 := by
    norm_num [mass, take065_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut67 w)) + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi4 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut68 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap4 : ∀ i, 0 ≤ take065_4 w i ∧ take065_4 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take065_4 w) = mass w / 2 := by
    norm_num [mass, take065_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut67 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut68 w + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap5 : ∀ i, 0 ≤ take065_5 w i ∧ take065_5 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take065_5 w) = mass w / 2 := by
    norm_num [mass, take065_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f5 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * (cut45 w) + (1 / 2 : ℝ) * ((-(cut67 w)))) + ((1 / 2 : ℝ) * (cut68 w) + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap6 : ∀ i, 0 ≤ take065_6 w i ∧ take065_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take065_6 w) = mass w / 2 := by
    norm_num [mass, take065_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f3 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi7 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut68 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap7 : ∀ i, 0 ≤ take065_7 w i ∧ take065_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take065_7 w) = mass w / 2 := by
    norm_num [mass, take065_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f7 w + (f12 w + f16 w)) + (f19 w + ((-(cut0 w)) + cut68 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap8 : ∀ i, 0 ≤ take065_8 w i ∧ take065_8 w i ≤ w i := by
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
  have mass8 : mass (take065_8 w) = mass w / 2 := by
    norm_num [mass, take065_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f3 w + f10 w) + (f14 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut68 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68] ; ring
  have cap9 : ∀ i, 0 ≤ take065_9 w i ∧ take065_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take065_9 w) = mass w / 2 := by
    norm_num [mass, take065_9] ; ring
  have square0 : 0 ≤ (933 / 500000 : ℝ) * (((((2 * (w 0) + ((-3) * (w 1) + 5 * (w 2))) + ((-4) * (w 3) + ((-3) * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + (3 * (w 7) + (-4) * (w 8))) + ((-(w 9)) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (99 / 500000 : ℝ) * (((((3 * (w 0) + ((-4) * (w 1) + 7 * (w 2))) + ((-5) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + (((-(w 9)) + w 10) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (97 / 250000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + (-4) * (w 2))) + ((-6) * (w 3) + ((-3) * (w 4) + 8 * (w 5)))) + (((-(w 6)) + (7 * (w 7) + 3 * (w 8))) + ((3 * (w 9) + (-(w 10))) + ((-8) * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (2533 / 1000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (2 * (w 2) + ((-(w 3)) + 2 * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + (-2) * (w 7))) + ((-(w 8)) + (w 9 + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((701 / 20000 : ℝ) * (energy (take065_0 w)) + (15793 / 500000 : ℝ) * (energy (take065_1 w))) + ((10757 / 125000 : ℝ) * (energy (take065_2 w)) + ((53691 / 500000 : ℝ) * (energy (take065_3 w)) + (3891 / 200000 : ℝ) * (energy (take065_4 w))))) + (((128649 / 1000000 : ℝ) * (energy (take065_5 w)) + (684 / 3125 : ℝ) * (energy (take065_6 w))) + ((70329 / 1000000 : ℝ) * (energy (take065_7 w)) + ((64229 / 250000 : ℝ) * (energy (take065_8 w)) + (45697 / 1000000 : ℝ) * (energy (take065_9 w)))))) := by
    calc
      0 ≤ ((((((((1193 / 25000 : ℝ) * ((w 0) * (f8 w)) + (17001 / 1000000 : ℝ) * ((w 0) * (f20 w))) + ((10889 / 100000 : ℝ) * ((w 0) * ((-(cut46 w)))) + ((923 / 100000 : ℝ) * ((w 1) * (cut45 w)) + (102129 / 1000000 : ℝ) * ((w 3) * (f4 w))))) + (((84563 / 500000 : ℝ) * ((w 3) * (f15 w)) + (263 / 25000 : ℝ) * ((w 3) * (f17 w))) + ((13177 / 200000 : ℝ) * ((w 3) * (f20 w)) + ((84247 / 1000000 : ℝ) * ((w 3) * (cut45 w)) + (8879 / 200000 : ℝ) * ((w 3) * ((-(cut46 w)))))))) + ((((80701 / 1000000 : ℝ) * ((w 6) * (f5 w)) + (987 / 20000 : ℝ) * ((w 6) * (f18 w))) + ((120981 / 1000000 : ℝ) * ((w 6) * (cut68 w)) + ((74607 / 1000000 : ℝ) * ((f1 w) * (f20 w)) + (78389 / 1000000 : ℝ) * ((f1 w) * ((-(cut0 w))))))) + (((337223 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + ((118207 / 500000 : ℝ) * ((f2 w) * (f10 w)) + (22081 / 1000000 : ℝ) * ((f2 w) * (f15 w)))) + ((393 / 10000 : ℝ) * ((f2 w) * (f16 w)) + ((46413 / 500000 : ℝ) * ((f2 w) * (f17 w)) + (53169 / 200000 : ℝ) * ((f2 w) * (f18 w))))))) + (((((13403 / 1000000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (359623 / 1000000 : ℝ) * ((f2 w) * (cut45 w))) + ((191321 / 1000000 : ℝ) * ((f3 w) * (f9 w)) + ((39867 / 1000000 : ℝ) * ((f3 w) * (f20 w)) + (103241 / 500000 : ℝ) * ((f3 w) * ((-(cut0 w))))))) + (((6647 / 1000000 : ℝ) * ((f3 w) * (cut65 w)) + ((10877 / 1000000 : ℝ) * ((f4 w) * (f9 w)) + (46681 / 200000 : ℝ) * ((f5 w) * (f9 w)))) + ((137731 / 1000000 : ℝ) * ((f5 w) * (f20 w)) + ((7921 / 62500 : ℝ) * ((f5 w) * ((-(cut46 w)))) + (29297 / 1000000 : ℝ) * ((f7 w) * (f13 w)))))) + ((((1613 / 15625 : ℝ) * ((f7 w) * (f20 w)) + (124663 / 500000 : ℝ) * ((f7 w) * (cut45 w))) + ((16483 / 500000 : ℝ) * ((f8 w) * (f13 w)) + ((148761 / 1000000 : ℝ) * ((f8 w) * (cut45 w)) + (99959 / 500000 : ℝ) * ((f9 w) * (f10 w))))) + (((17383 / 250000 : ℝ) * ((f9 w) * (f20 w)) + ((66183 / 500000 : ℝ) * ((f9 w) * (cut45 w)) + (23047 / 250000 : ℝ) * ((f10 w) * (f12 w)))) + ((13673 / 100000 : ℝ) * ((f10 w) * (f19 w)) + ((29079 / 200000 : ℝ) * ((f10 w) * ((-(cut46 w)))) + (82483 / 500000 : ℝ) * ((f10 w) * ((-(cut67 w)))))))))) + ((((((41857 / 200000 : ℝ) * ((f12 w) * (f14 w)) + (23519 / 1000000 : ℝ) * ((f12 w) * (f15 w))) + ((260141 / 1000000 : ℝ) * ((f12 w) * (f16 w)) + ((16291 / 1000000 : ℝ) * ((f12 w) * (f17 w)) + (115707 / 1000000 : ℝ) * ((f12 w) * (cut68 w))))) + (((43091 / 1000000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (1581 / 10000 : ℝ) * ((f13 w) * ((-(cut67 w))))) + ((5913 / 200000 : ℝ) * ((f13 w) * (cut68 w)) + ((215153 / 1000000 : ℝ) * ((f14 w) * (f19 w)) + (3323 / 50000 : ℝ) * ((f14 w) * ((-(cut0 w)))))))) + ((((5323 / 1000000 : ℝ) * ((f14 w) * ((-(cut46 w)))) + (3883 / 100000 : ℝ) * ((f15 w) * (f19 w))) + ((11901 / 31250 : ℝ) * ((f16 w) * (f19 w)) + ((35951 / 500000 : ℝ) * ((f16 w) * (f20 w)) + (49117 / 1000000 : ℝ) * ((f16 w) * (cut68 w))))) + (((94743 / 1000000 : ℝ) * ((f17 w) * (f19 w)) + ((3491 / 62500 : ℝ) * ((f17 w) * (cut66 w)) + (15969 / 250000 : ℝ) * ((f18 w) * (f19 w)))) + ((143 / 31250 : ℝ) * ((f18 w) * ((-(cut67 w)))) + ((29657 / 1000000 : ℝ) * ((f19 w) * (f19 w)) + (198789 / 1000000 : ℝ) * ((f19 w) * (cut45 w))))))) + (((((6021 / 20000 : ℝ) * ((f19 w) * (cut68 w)) + (6841 / 62500 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((75479 / 1000000 : ℝ) * ((f20 w) * (cut45 w)) + ((52107 / 1000000 : ℝ) * ((f20 w) * ((-(cut46 w)))) + (27021 / 1000000 : ℝ) * ((f20 w) * (cut68 w))))) + (((382721 / 1000000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((1473 / 25000 : ℝ) * (((-(cut0 w))) * (cut65 w)) + (6571 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut67 w)))))) + ((303 / 200000 : ℝ) * ((cut45 w) * ((-(cut46 w)))) + ((2637 / 250000 : ℝ) * (((-(cut46 w))) * (cut66 w)) + (16297 / 200000 : ℝ) * ((cut65 w) * (cut65 w)))))) + ((((24873 / 250000 : ℝ) * (((-(cut67 w))) * (cut68 w)) + (244509 / 1000000 : ℝ) * ((cut68 w) * (cut68 w))) + ((933 / 500000 : ℝ) * (((((2 * (w 0) + ((-3) * (w 1) + 5 * (w 2))) + ((-4) * (w 3) + ((-3) * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + (3 * (w 7) + (-4) * (w 8))) + ((-(w 9)) + (w 11 + (-(w 12))))))) ^ 2) + ((99 / 500000 : ℝ) * (((((3 * (w 0) + ((-4) * (w 1) + 7 * (w 2))) + ((-5) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + (((-(w 9)) + w 10) + (w 11 + (-(w 12))))))) ^ 2) + (97 / 250000 : ℝ) * (((((6 * (w 0) + (4 * (w 1) + (-4) * (w 2))) + ((-6) * (w 3) + ((-3) * (w 4) + 8 * (w 5)))) + (((-(w 6)) + (7 * (w 7) + 3 * (w 8))) + ((3 * (w 9) + (-(w 10))) + ((-8) * (w 11) + (-8) * (w 12)))))) ^ 2)))) + (((2533 / 1000000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (2 * (w 2) + ((-(w 3)) + 2 * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + (-2) * (w 7))) + ((-(w 8)) + (w 9 + w 12))))) ^ 2) + ((563 / 6400000 : ℝ) * (w 0 * w 0) + (2961 / 16000000 : ℝ) * (w 0 * w 1))) + ((2391 / 16000000 : ℝ) * (w 0 * w 2) + ((2677 / 16000000 : ℝ) * (w 0 * w 3) + (2753 / 16000000 : ℝ) * (w 0 * w 4)))))))) + (((((((2969 / 16000000 : ℝ) * (w 0 * w 5) + (2433 / 16000000 : ℝ) * (w 0 * w 6)) + ((557 / 3200000 : ℝ) * (w 0 * w 7) + ((599 / 3200000 : ℝ) * (w 0 * w 8) + (2793 / 16000000 : ℝ) * (w 0 * w 9)))) + (((21 / 128000 : ℝ) * (w 0 * w 10) + (2463 / 16000000 : ℝ) * (w 0 * w 11)) + ((503 / 3200000 : ℝ) * (w 0 * w 12) + ((2627 / 32000000 : ℝ) * (w 1 * w 1) + (2937 / 16000000 : ℝ) * (w 1 * w 2))))) + ((((2423 / 16000000 : ℝ) * (w 1 * w 3) + (2467 / 16000000 : ℝ) * (w 1 * w 4)) + ((2763 / 16000000 : ℝ) * (w 1 * w 5) + ((2979 / 16000000 : ℝ) * (w 1 * w 6) + (2947 / 16000000 : ℝ) * (w 1 * w 7)))) + (((2517 / 16000000 : ℝ) * (w 1 * w 8) + ((2747 / 16000000 : ℝ) * (w 1 * w 9) + (551 / 3200000 : ℝ) * (w 1 * w 10))) + ((2577 / 16000000 : ℝ) * (w 1 * w 11) + ((513 / 3200000 : ℝ) * (w 1 * w 12) + (2351 / 32000000 : ℝ) * (w 2 * w 2)))))) + (((((3149 / 16000000 : ℝ) * (w 2 * w 3) + (3113 / 16000000 : ℝ) * (w 2 * w 4)) + ((2673 / 16000000 : ℝ) * (w 2 * w 5) + ((2153 / 16000000 : ℝ) * (w 2 * w 6) + (469 / 3200000 : ℝ) * (w 2 * w 7)))) + (((3051 / 16000000 : ℝ) * (w 2 * w 8) + ((2689 / 16000000 : ℝ) * (w 2 * w 9) + (2617 / 16000000 : ℝ) * (w 2 * w 10))) + ((2791 / 16000000 : ℝ) * (w 2 * w 11) + ((23 / 128000 : ℝ) * (w 2 * w 12) + (2699 / 32000000 : ℝ) * (w 3 * w 3))))) + ((((2583 / 16000000 : ℝ) * (w 3 * w 4) + (2399 / 16000000 : ℝ) * (w 3 * w 5)) + ((3079 / 16000000 : ℝ) * (w 3 * w 6) + ((2663 / 16000000 : ℝ) * (w 3 * w 7) + (2329 / 16000000 : ℝ) * (w 3 * w 8)))) + (((2607 / 16000000 : ℝ) * (w 3 * w 9) + ((2823 / 16000000 : ℝ) * (w 3 * w 10) + (2949 / 16000000 : ℝ) * (w 3 * w 11))) + ((2889 / 16000000 : ℝ) * (w 3 * w 12) + ((2467 / 32000000 : ℝ) * (w 4 * w 4) + (2539 / 16000000 : ℝ) * (w 4 * w 5))))))) + ((((((123 / 640000 : ℝ) * (w 4 * w 6) + (567 / 3200000 : ℝ) * (w 4 * w 7)) + ((2357 / 16000000 : ℝ) * (w 4 * w 8) + ((2603 / 16000000 : ℝ) * (w 4 * w 9) + (2803 / 16000000 : ℝ) * (w 4 * w 10)))) + (((2849 / 16000000 : ℝ) * (w 4 * w 11) + (2757 / 16000000 : ℝ) * (w 4 * w 12)) + ((2963 / 32000000 : ℝ) * (w 5 * w 5) + ((559 / 3200000 : ℝ) * (w 5 * w 6) + (3003 / 16000000 : ℝ) * (w 5 * w 7))))) + ((((2717 / 16000000 : ℝ) * (w 5 * w 8) + (567 / 3200000 : ℝ) * (w 5 * w 9)) + ((543 / 3200000 : ℝ) * (w 5 * w 10) + ((2409 / 16000000 : ℝ) * (w 5 * w 11) + (2413 / 16000000 : ℝ) * (w 5 * w 12)))) + (((2083 / 32000000 : ℝ) * (w 6 * w 6) + ((487 / 3200000 : ℝ) * (w 6 * w 7) + (3173 / 16000000 : ℝ) * (w 6 * w 8))) + ((2731 / 16000000 : ℝ) * (w 6 * w 9) + ((519 / 3200000 : ℝ) * (w 6 * w 10) + (541 / 3200000 : ℝ) * (w 6 * w 11)))))) + (((((561 / 3200000 : ℝ) * (w 6 * w 12) + (2787 / 32000000 : ℝ) * (w 7 * w 7)) + ((3013 / 16000000 : ℝ) * (w 7 * w 8) + ((2843 / 16000000 : ℝ) * (w 7 * w 9) + (519 / 3200000 : ℝ) * (w 7 * w 10)))) + (((2417 / 16000000 : ℝ) * (w 7 * w 11) + ((2469 / 16000000 : ℝ) * (w 7 * w 12) + (19 / 256000 : ℝ) * (w 8 * w 8))) + ((2701 / 16000000 : ℝ) * (w 8 * w 9) + ((2789 / 16000000 : ℝ) * (w 8 * w 10) + (2659 / 16000000 : ℝ) * (w 8 * w 11))))) + ((((2583 / 16000000 : ℝ) * (w 8 * w 12) + (2739 / 32000000 : ℝ) * (w 9 * w 9)) + ((2699 / 16000000 : ℝ) * (w 9 * w 10) + ((517 / 3200000 : ℝ) * (w 9 * w 11) + (2589 / 16000000 : ℝ) * (w 9 * w 12)))) + (((2691 / 32000000 : ℝ) * (w 10 * w 10) + ((2721 / 16000000 : ℝ) * (w 10 * w 11) + (2757 / 16000000 : ℝ) * (w 10 * w 12))) + ((3007 / 32000000 : ℝ) * (w 11 * w 11) + ((3011 / 16000000 : ℝ) * (w 11 * w 12) + (2983 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (mul_nonneg (by norm_num) (mul_nonneg h3 h17))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h28)) (mul_nonneg (by norm_num) (mul_nonneg h3 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (mul_nonneg (by norm_num) (mul_nonneg h3 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h18)) (mul_nonneg (by norm_num) (mul_nonneg h6 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (mul_nonneg (by norm_num) (mul_nonneg h16 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h18 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h25)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h30)) (mul_nonneg (by norm_num) (mul_nonneg h25 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (mul_nonneg (by norm_num) (mul_nonneg h27 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h36)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h33)) (mul_nonneg (by norm_num) (mul_nonneg h29 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h39)) (mul_nonneg (by norm_num) (mul_nonneg h38 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h41))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, take065_0, take065_1, take065_2, take065_3, take065_4, take065_5, take065_6, take065_7, take065_8, take065_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take065_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take065_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take065_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take065_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take065_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take065_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take065_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take065_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take065_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take065_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell065
end E128Session82f0.QFull
