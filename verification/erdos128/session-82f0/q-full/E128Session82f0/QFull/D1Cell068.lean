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

def take068_0 (w : W) : W := fun i => match i.val with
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

def take068_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take068_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take068_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 11 => w 11
  | _ => 0

def take068_4 (w : W) : W := fun i => match i.val with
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

def take068_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take068_6 (w : W) : W := fun i => match i.val with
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

def take068_7 (w : W) : W := fun i => match i.val with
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

def take068_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take068_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take068_10 (w : W) : W := fun i => match i.val with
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

def take068_11 (w : W) : W := fun i => match i.val with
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

def take068_12 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell068 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h24 : 0 ≤ f11 w)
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
    (h37 : 0 ≤ (-(cut63 w)))
    (h38 : 0 ≤ cut65 w)
    (h39 : 0 ≤ cut66 w)
    (h40 : 0 ≤ (-(cut67 w)))
    (_h41 : 0 ≤ (-(cut68 w)))
    (h42 : 0 ≤ (-(cut69 w)))
    (h43 : 0 ≤ (-(cut70 w))) : Good w := by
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
      0 ≤ (((1 / 2 : ℝ) * (f4 w) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f8 w))) + (((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (cut45 w)) + ((1 / 2 : ℝ) * (cut66 w) + (1 / 2 : ℝ) * ((-(cut70 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap0 : ∀ i, 0 ≤ take068_0 w i ∧ take068_0 w i ≤ w i := by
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
  have mass0 : mass (take068_0 w) = mass w / 2 := by
    norm_num [mass, take068_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut66 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + w 5) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut70 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap1 : ∀ i, 0 ≤ take068_1 w i ∧ take068_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take068_1 w) = mass w / 2 := by
    norm_num [mass, take068_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut69 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap2 : ∀ i, 0 ≤ take068_2 w i ∧ take068_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take068_2 w) = mass w / 2 := by
    norm_num [mass, take068_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi3 : 0 ≤ w 10 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut67 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap3 : ∀ i, 0 ≤ take068_3 w i ∧ take068_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take068_3 w) = mass w / 2 := by
    norm_num [mass, take068_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap4 : ∀ i, 0 ≤ take068_4 w i ∧ take068_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take068_4 w) = mass w / 2 := by
    norm_num [mass, take068_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap5 : ∀ i, 0 ≤ take068_5 w i ∧ take068_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take068_5 w) = mass w / 2 := by
    norm_num [mass, take068_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut63 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut65 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap6 : ∀ i, 0 ≤ take068_6 w i ∧ take068_6 w i ≤ w i := by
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
  have mass6 : mass (take068_6 w) = mass w / 2 := by
    norm_num [mass, take068_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut70 w)) + (w 2 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap7 : ∀ i, 0 ≤ take068_7 w i ∧ take068_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take068_7 w) = mass w / 2 := by
    norm_num [mass, take068_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut70 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap8 : ∀ i, 0 ≤ take068_8 w i ∧ take068_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take068_8 w) = mass w / 2 := by
    norm_num [mass, take068_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut69 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi9 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap9 : ∀ i, 0 ≤ take068_9 w i ∧ take068_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take068_9 w) = mass w / 2 := by
    norm_num [mass, take068_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi10 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap10 : ∀ i, 0 ≤ take068_10 w i ∧ take068_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take068_10 w) = mass w / 2 := by
    norm_num [mass, take068_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut68 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi11 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut66 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap11 : ∀ i, 0 ≤ take068_11 w i ∧ take068_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take068_11 w) = mass w / 2 := by
    norm_num [mass, take068_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut70 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have hi12 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f10 w)) + (f19 w + (cut66 w + (-(cut67 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70] ; ring
  have cap12 : ∀ i, 0 ≤ take068_12 w i ∧ take068_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take068_12 w) = mass w / 2 := by
    norm_num [mass, take068_12] ; ring
  have square0 : 0 ≤ (53 / 250000 : ℝ) * (((((8 * (w 0) + 3 * (w 2)) + ((-7) * (w 3) + ((-2) * (w 4) + (-2) * (w 5)))) + ((3 * (w 6) + (8 * (w 7) + 3 * (w 8))) + (w 10 + ((-4) * (w 11) + (-7) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (29 / 50000 : ℝ) * (((((4 * (w 1) + (-2) * (w 3)) + ((-2) * (w 4) + ((-3) * (w 6) + 6 * (w 7)))) + ((4 * (w 8) + (-(w 9))) + (3 * (w 10) + ((-2) * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (11 / 15625 : ℝ) * (((((6 * (w 0) + 6 * (w 1)) + ((-(w 2)) + ((-7) * (w 3) + 8 * (w 4)))) + ((2 * (w 5) + ((-6) * (w 6) + (-6) * (w 8))) + ((-(w 10)) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((167347 / 1000000 : ℝ) * (energy (take068_0 w)) + ((5341 / 50000 : ℝ) * (energy (take068_1 w)) + (1421 / 125000 : ℝ) * (energy (take068_2 w)))) + ((60433 / 1000000 : ℝ) * (energy (take068_3 w)) + ((34847 / 500000 : ℝ) * (energy (take068_4 w)) + (29517 / 500000 : ℝ) * (energy (take068_5 w))))) + (((50601 / 500000 : ℝ) * (energy (take068_6 w)) + ((11851 / 1000000 : ℝ) * (energy (take068_7 w)) + (4327 / 1000000 : ℝ) * (energy (take068_8 w)))) + (((37919 / 500000 : ℝ) * (energy (take068_9 w)) + (114753 / 500000 : ℝ) * (energy (take068_10 w))) + ((44233 / 500000 : ℝ) * (energy (take068_11 w)) + (7057 / 500000 : ℝ) * (energy (take068_12 w)))))) := by
    calc
      0 ≤ ((((((((8471 / 1000000 : ℝ) * ((w 0) * (f2 w)) + (16407 / 1000000 : ℝ) * ((w 0) * (f15 w))) + ((321 / 50000 : ℝ) * ((w 1) * (f13 w)) + ((418993 / 1000000 : ℝ) * ((w 1) * ((-(cut70 w)))) + (15869 / 250000 : ℝ) * ((w 2) * (f9 w))))) + (((23867 / 250000 : ℝ) * ((w 2) * ((-(cut0 w)))) + (8111 / 125000 : ℝ) * ((w 5) * (f19 w))) + ((104027 / 1000000 : ℝ) * ((w 5) * ((-(cut46 w)))) + ((249 / 40000 : ℝ) * ((w 6) * (cut45 w)) + (5967 / 250000 : ℝ) * ((w 7) * (f20 w)))))) + ((((46323 / 200000 : ℝ) * ((w 10) * (f17 w)) + (174143 / 1000000 : ℝ) * ((f2 w) * (f2 w))) + ((140133 / 1000000 : ℝ) * ((f2 w) * (f5 w)) + ((60177 / 500000 : ℝ) * ((f2 w) * (f10 w)) + (128601 / 1000000 : ℝ) * ((f2 w) * (f11 w))))) + (((22399 / 200000 : ℝ) * ((f2 w) * (f14 w)) + ((219971 / 1000000 : ℝ) * ((f2 w) * (f16 w)) + (79977 / 1000000 : ℝ) * ((f2 w) * (f17 w)))) + ((67649 / 500000 : ℝ) * ((f2 w) * (f18 w)) + ((65111 / 500000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (172329 / 1000000 : ℝ) * ((f2 w) * (cut45 w))))))) + (((((56329 / 1000000 : ℝ) * ((f2 w) * ((-(cut63 w)))) + (1396 / 15625 : ℝ) * ((f2 w) * ((-(cut69 w))))) + ((6931 / 250000 : ℝ) * ((f3 w) * ((-(cut46 w)))) + ((184597 / 1000000 : ℝ) * ((f4 w) * (f9 w)) + (24813 / 100000 : ℝ) * ((f4 w) * (f19 w))))) + (((34683 / 200000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + (161 / 20000 : ℝ) * ((f6 w) * (f6 w))) + ((223 / 500000 : ℝ) * ((f6 w) * (f8 w)) + ((13939 / 1000000 : ℝ) * ((f6 w) * (f9 w)) + (9409 / 250000 : ℝ) * ((f6 w) * ((-(cut0 w)))))))) + ((((4011 / 40000 : ℝ) * ((f6 w) * ((-(cut46 w)))) + (1417 / 200000 : ℝ) * ((f6 w) * (cut65 w))) + ((4383 / 125000 : ℝ) * ((f6 w) * (cut66 w)) + ((5261 / 1000000 : ℝ) * ((f7 w) * (f10 w)) + (7393 / 100000 : ℝ) * ((f7 w) * (f20 w))))) + (((431131 / 1000000 : ℝ) * ((f7 w) * (cut45 w)) + ((13821 / 1000000 : ℝ) * ((f8 w) * (cut45 w)) + (24119 / 100000 : ℝ) * ((f8 w) * (cut66 w)))) + ((37633 / 1000000 : ℝ) * ((f9 w) * (f10 w)) + ((10367 / 500000 : ℝ) * ((f9 w) * (f20 w)) + (8273 / 1000000 : ℝ) * ((f9 w) * (cut45 w)))))))) + ((((((125499 / 1000000 : ℝ) * ((f10 w) * ((-(cut67 w)))) + (11051 / 125000 : ℝ) * ((f12 w) * (f17 w))) + ((321 / 200000 : ℝ) * ((f13 w) * (f17 w)) + ((749 / 40000 : ℝ) * ((f13 w) * ((-(cut46 w)))) + (2387 / 250000 : ℝ) * ((f14 w) * (f14 w))))) + (((357 / 1000000 : ℝ) * ((f15 w) * (f19 w)) + (1159 / 1000000 : ℝ) * ((f15 w) * (f20 w))) + ((83643 / 1000000 : ℝ) * ((f15 w) * (cut66 w)) + ((85803 / 1000000 : ℝ) * ((f15 w) * ((-(cut70 w)))) + (112649 / 500000 : ℝ) * ((f16 w) * (f19 w)))))) + ((((15293 / 200000 : ℝ) * ((f17 w) * (f17 w)) + (71733 / 1000000 : ℝ) * ((f17 w) * (f19 w))) + ((463 / 8000 : ℝ) * ((f17 w) * (f20 w)) + ((99323 / 1000000 : ℝ) * ((f17 w) * (cut66 w)) + (2829 / 25000 : ℝ) * ((f18 w) * (f20 w))))) + (((294697 / 1000000 : ℝ) * ((f19 w) * (cut45 w)) + ((3091 / 31250 : ℝ) * ((f19 w) * ((-(cut63 w)))) + (74973 / 1000000 : ℝ) * ((f19 w) * ((-(cut70 w)))))) + ((32001 / 200000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((439 / 25000 : ℝ) * ((f20 w) * (cut45 w)) + (126087 / 1000000 : ℝ) * ((f20 w) * ((-(cut46 w))))))))) + (((((23483 / 200000 : ℝ) * ((f20 w) * (cut66 w)) + (1083 / 62500 : ℝ) * ((f20 w) * ((-(cut67 w))))) + ((447311 / 1000000 : ℝ) * (((-(cut0 w))) * (cut45 w)) + ((11211 / 500000 : ℝ) * (((-(cut0 w))) * ((-(cut70 w)))) + (70911 / 1000000 : ℝ) * ((cut45 w) * (cut45 w))))) + (((42653 / 500000 : ℝ) * ((cut45 w) * (cut66 w)) + (138723 / 1000000 : ℝ) * (((-(cut46 w))) * ((-(cut63 w))))) + ((6487 / 62500 : ℝ) * (((-(cut46 w))) * (cut66 w)) + ((783 / 15625 : ℝ) * (((-(cut46 w))) * ((-(cut70 w)))) + (84739 / 1000000 : ℝ) * (((-(cut63 w))) * ((-(cut67 w)))))))) + ((((95869 / 1000000 : ℝ) * ((cut66 w) * (cut66 w)) + (53 / 250000 : ℝ) * (((((8 * (w 0) + 3 * (w 2)) + ((-7) * (w 3) + ((-2) * (w 4) + (-2) * (w 5)))) + ((3 * (w 6) + (8 * (w 7) + 3 * (w 8))) + (w 10 + ((-4) * (w 11) + (-7) * (w 12)))))) ^ 2)) + ((29 / 50000 : ℝ) * (((((4 * (w 1) + (-2) * (w 3)) + ((-2) * (w 4) + ((-3) * (w 6) + 6 * (w 7)))) + ((4 * (w 8) + (-(w 9))) + (3 * (w 10) + ((-2) * (w 11) + (-5) * (w 12)))))) ^ 2) + ((11 / 15625 : ℝ) * (((((6 * (w 0) + 6 * (w 1)) + ((-(w 2)) + ((-7) * (w 3) + 8 * (w 4)))) + ((2 * (w 5) + ((-6) * (w 6) + (-6) * (w 8))) + ((-(w 10)) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) + (867 / 32000000 : ℝ) * (w 0 * w 0)))) + (((1323 / 16000000 : ℝ) * (w 0 * w 1) + ((1623 / 16000000 : ℝ) * (w 0 * w 2) + (2623 / 16000000 : ℝ) * (w 0 * w 3))) + ((1249 / 16000000 : ℝ) * (w 0 * w 4) + ((1657 / 16000000 : ℝ) * (w 0 * w 5) + (1967 / 16000000 : ℝ) * (w 0 * w 6)))))))) + (((((((1241 / 16000000 : ℝ) * (w 0 * w 7) + (2001 / 16000000 : ℝ) * (w 0 * w 8)) + ((1719 / 16000000 : ℝ) * (w 0 * w 9) + ((69 / 640000 : ℝ) * (w 0 * w 10) + (487 / 3200000 : ℝ) * (w 0 * w 11)))) + (((1713 / 16000000 : ℝ) * (w 0 * w 12) + (1107 / 32000000 : ℝ) * (w 1 * w 1)) + ((1791 / 16000000 : ℝ) * (w 1 * w 2) + ((2327 / 16000000 : ℝ) * (w 1 * w 3) + (1241 / 16000000 : ℝ) * (w 1 * w 4))))) + ((((1553 / 16000000 : ℝ) * (w 1 * w 5) + (2327 / 16000000 : ℝ) * (w 1 * w 6)) + ((1393 / 16000000 : ℝ) * (w 1 * w 7) + ((1961 / 16000000 : ℝ) * (w 1 * w 8) + (71 / 640000 : ℝ) * (w 1 * w 9)))) + (((1621 / 16000000 : ℝ) * (w 1 * w 10) + ((463 / 3200000 : ℝ) * (w 1 * w 11) + (1561 / 16000000 : ℝ) * (w 1 * w 12))) + ((1643 / 32000000 : ℝ) * (w 2 * w 2) + ((1811 / 16000000 : ℝ) * (w 2 * w 3) + (1877 / 16000000 : ℝ) * (w 2 * w 4)))))) + (((((1773 / 16000000 : ℝ) * (w 2 * w 5) + (1850403 / 16000000 : ℝ) * (w 2 * w 6)) + ((313 / 3200000 : ℝ) * (w 2 * w 7) + ((1589 / 16000000 : ℝ) * (w 2 * w 8) + (351 / 3200000 : ℝ) * (w 2 * w 9)))) + (((1697 / 16000000 : ℝ) * (w 2 * w 10) + (347 / 3200000 : ℝ) * (w 2 * w 11)) + ((77 / 640000 : ℝ) * (w 2 * w 12) + ((731 / 32000000 : ℝ) * (w 3 * w 3) + (2237 / 16000000 : ℝ) * (w 3 * w 4))))) + ((((1781 / 16000000 : ℝ) * (w 3 * w 5) + (1291 / 16000000 : ℝ) * (w 3 * w 6)) + ((2293 / 16000000 : ℝ) * (w 3 * w 7) + ((297 / 3200000 : ℝ) * (w 3 * w 8) + (343 / 3200000 : ℝ) * (w 3 * w 9)))) + (((1769 / 16000000 : ℝ) * (w 3 * w 10) + ((879 / 16000000 : ℝ) * (w 3 * w 11) + (1741 / 16000000 : ℝ) * (w 3 * w 12))) + ((863 / 32000000 : ℝ) * (w 4 * w 4) + ((1511 / 16000000 : ℝ) * (w 4 * w 5) + (2269 / 16000000 : ℝ) * (w 4 * w 6))))))) + ((((((1991 / 16000000 : ℝ) * (w 4 * w 7) + (2447 / 16000000 : ℝ) * (w 4 * w 8)) + ((337 / 3200000 : ℝ) * (w 4 * w 9) + ((383 / 3200000 : ℝ) * (w 4 * w 10) + (2289 / 16000000 : ℝ) * (w 4 * w 11)))) + (((927 / 16000000 : ℝ) * (w 4 * w 12) + (1679 / 32000000 : ℝ) * (w 5 * w 5)) + ((77 / 640000 : ℝ) * (w 5 * w 6) + ((1839 / 16000000 : ℝ) * (w 5 * w 7) + (379 / 3200000 : ℝ) * (w 5 * w 8))))) + ((((69 / 640000 : ℝ) * (w 5 * w 9) + (1779 / 16000000 : ℝ) * (w 5 * w 10)) + ((1849 / 16000000 : ℝ) * (w 5 * w 11) + ((1479 / 16000000 : ℝ) * (w 5 * w 12) + (223 / 6400000 : ℝ) * (w 6 * w 6)))) + (((1781 / 16000000 : ℝ) * (w 6 * w 7) + ((1373 / 16000000 : ℝ) * (w 6 * w 8) + (1683 / 16000000 : ℝ) * (w 6 * w 9))) + ((1753 / 16000000 : ℝ) * (w 6 * w 10) + ((1231 / 16000000 : ℝ) * (w 6 * w 11) + (2093 / 16000000 : ℝ) * (w 6 * w 12)))))) + (((((783 / 32000000 : ℝ) * (w 7 * w 7) + (1223 / 16000000 : ℝ) * (w 7 * w 8)) + ((361 / 3200000 : ℝ) * (w 7 * w 9) + ((1443 / 16000000 : ℝ) * (w 7 * w 10) + (2121 / 16000000 : ℝ) * (w 7 * w 11)))) + (((507 / 3200000 : ℝ) * (w 7 * w 12) + (1023 / 32000000 : ℝ) * (w 8 * w 8)) + ((353 / 3200000 : ℝ) * (w 8 * w 9) + ((1467 / 16000000 : ℝ) * (w 8 * w 10) + (1409 / 16000000 : ℝ) * (w 8 * w 11))))) + ((((2559 / 16000000 : ℝ) * (w 8 * w 12) + (1707 / 32000000 : ℝ) * (w 9 * w 9)) + ((1777 / 16000000 : ℝ) * (w 9 * w 10) + ((1703 / 16000000 : ℝ) * (w 9 * w 11) + (1653 / 16000000 : ℝ) * (w 9 * w 12)))) + (((1591 / 32000000 : ℝ) * (w 10 * w 10) + ((1757 / 16000000 : ℝ) * (w 10 * w 11) + (2027 / 16000000 : ℝ) * (w 10 * w 12))) + ((963 / 32000000 : ℝ) * (w 11 * w 11) + ((1889 / 16000000 : ℝ) * (w 11 * w 12) + (607 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h43)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h5 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h7 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h24))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h36)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h35)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h36)) (mul_nonneg (by norm_num) (mul_nonneg h27 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (mul_nonneg (by norm_num) (mul_nonneg h28 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h43)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (mul_nonneg (by norm_num) (mul_nonneg h35 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (mul_nonneg (by norm_num) (mul_nonneg h36 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h43)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h39)) square0) (add_nonneg square1 (add_nonneg square2 (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut63, cut65, cut66, cut67, cut68, cut69, cut70, take068_0, take068_1, take068_2, take068_3, take068_4, take068_5, take068_6, take068_7, take068_8, take068_9, take068_10, take068_11, take068_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take068_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take068_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take068_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take068_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take068_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take068_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take068_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take068_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take068_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take068_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take068_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take068_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take068_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell068
end E128Session82f0.QFull
