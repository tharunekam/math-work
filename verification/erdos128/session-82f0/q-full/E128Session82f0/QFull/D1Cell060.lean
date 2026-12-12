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

def take060_0 (w : W) : W := fun i => match i.val with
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

def take060_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take060_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take060_3 (w : W) : W := fun i => match i.val with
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

def take060_4 (w : W) : W := fun i => match i.val with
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

def take060_5 (w : W) : W := fun i => match i.val with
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

def take060_6 (w : W) : W := fun i => match i.val with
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

def take060_7 (w : W) : W := fun i => match i.val with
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

def take060_8 (w : W) : W := fun i => match i.val with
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

def take060_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell060 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ cut45 w)
    (h36 : 0 ≤ cut46 w)
    (h37 : 0 ≤ (-(cut47 w)))
    (h38 : 0 ≤ (-(cut48 w)))
    (h39 : 0 ≤ cut49 w)
    (h40 : 0 ≤ (-(cut50 w)))
    (h41 : 0 ≤ (-(cut59 w)))
    (h42 : 0 ≤ (-(cut62 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut62 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap0 : ∀ i, 0 ≤ take060_0 w i ∧ take060_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take060_0 w) = mass w / 2 := by
    norm_num [mass, take060_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f17 w + (cut46 w + (-(cut62 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap1 : ∀ i, 0 ≤ take060_1 w i ∧ take060_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take060_1 w) = mass w / 2 := by
    norm_num [mass, take060_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi2 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f16 w + (cut46 w + (-(cut62 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap2 : ∀ i, 0 ≤ take060_2 w i ∧ take060_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take060_2 w) = mass w / 2 := by
    norm_num [mass, take060_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap3 : ∀ i, 0 ≤ take060_3 w i ∧ take060_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take060_3 w) = mass w / 2 := by
    norm_num [mass, take060_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut0 w)) + (cut45 w + (-(cut48 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap4 : ∀ i, 0 ≤ take060_4 w i ∧ take060_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take060_4 w) = mass w / 2 := by
    norm_num [mass, take060_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ (-(cut48 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap5 : ∀ i, 0 ≤ take060_5 w i ∧ take060_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take060_5 w) = mass w / 2 := by
    norm_num [mass, take060_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut49 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap6 : ∀ i, 0 ≤ take060_6 w i ∧ take060_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take060_6 w) = mass w / 2 := by
    norm_num [mass, take060_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut50 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f2 w) + (1 / 3 : ℝ) * (f4 w)) + ((1 / 3 : ℝ) * (f5 w) + ((1 / 3 : ℝ) * (f7 w) + (1 / 3 : ℝ) * (f9 w)))) + (((1 / 3 : ℝ) * ((-(cut0 w))) + (1 / 3 : ℝ) * (cut45 w)) + ((2 / 3 : ℝ) * (cut46 w) + ((1 / 3 : ℝ) * ((-(cut59 w))) + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap7 : ∀ i, 0 ≤ take060_7 w i ∧ take060_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take060_7 w) = mass w / 2 := by
    norm_num [mass, take060_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f12 w)) + ((1 / 2 : ℝ) * (f16 w) + ((1 / 2 : ℝ) * (f17 w) + (1 / 2 : ℝ) * ((-(cut0 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap8 : ∀ i, 0 ≤ take060_8 w i ∧ take060_8 w i ≤ w i := by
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
  have mass8 : mass (take060_8 w) = mass w / 2 := by
    norm_num [mass, take060_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f17 w + (cut46 w + (-(cut62 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut45 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62] ; ring
  have cap9 : ∀ i, 0 ≤ take060_9 w i ∧ take060_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take060_9 w) = mass w / 2 := by
    norm_num [mass, take060_9] ; ring
  have square0 : 0 ≤ (443 / 1000000 : ℝ) * (((((2 * (w 1) + (-(w 2))) + (w 3 + (-2) * (w 4))) + ((2 * (w 7) + 2 * (w 8)) + (w 9 + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (61 / 250000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + ((-7) * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + (8 * (w 7) + (-6) * (w 8))) + (4 * (w 10) + ((-2) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (2313 / 1000000 : ℝ) * (((((2 * (w 0) + (w 1 + 2 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + w 5))) + ((w 6 + (4 * (w 7) + 2 * (w 8))) + ((w 9 + w 10) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1161 / 500000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + ((-(w 3)) + 2 * (w 4)))) + ((4 * (w 6) + ((-4) * (w 7) + 3 * (w 9))) + (w 10 + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((42053 / 1000000 : ℝ) * (energy (take060_0 w)) + (34581 / 1000000 : ℝ) * (energy (take060_1 w))) + ((9647 / 40000 : ℝ) * (energy (take060_2 w)) + ((43309 / 250000 : ℝ) * (energy (take060_3 w)) + (36669 / 500000 : ℝ) * (energy (take060_4 w))))) + (((102803 / 500000 : ℝ) * (energy (take060_5 w)) + (971 / 200000 : ℝ) * (energy (take060_6 w))) + ((4867 / 1000000 : ℝ) * (energy (take060_7 w)) + ((1929 / 20000 : ℝ) * (energy (take060_8 w)) + (123839 / 1000000 : ℝ) * (energy (take060_9 w)))))) := by
    calc
      0 ≤ ((((((((2499 / 250000 : ℝ) * ((w 0) * (f8 w)) + (78739 / 1000000 : ℝ) * ((w 0) * ((-(cut62 w))))) + ((30581 / 1000000 : ℝ) * ((w 1) * (f13 w)) + ((4783 / 1000000 : ℝ) * ((w 1) * (f18 w)) + (31997 / 250000 : ℝ) * ((w 1) * ((-(cut59 w))))))) + (((28503 / 500000 : ℝ) * ((w 2) * ((-(cut0 w)))) + (69279 / 500000 : ℝ) * ((w 3) * (f8 w))) + ((37079 / 500000 : ℝ) * ((w 5) * (cut46 w)) + ((39251 / 200000 : ℝ) * ((w 6) * (f13 w)) + (8827 / 200000 : ℝ) * ((w 6) * (f18 w)))))) + ((((13903 / 250000 : ℝ) * ((w 7) * (f2 w)) + (132969 / 1000000 : ℝ) * ((w 8) * (f2 w))) + ((22501 / 1000000 : ℝ) * ((w 10) * (f6 w)) + ((88197 / 1000000 : ℝ) * ((w 10) * (f16 w)) + (41853 / 1000000 : ℝ) * ((w 10) * (f17 w))))) + (((34917 / 1000000 : ℝ) * ((w 10) * (f18 w)) + ((69639 / 1000000 : ℝ) * ((w 10) * (f20 w)) + (19321 / 62500 : ℝ) * ((w 12) * (f2 w)))) + ((541 / 2500 : ℝ) * ((w 12) * (cut46 w)) + ((14687 / 125000 : ℝ) * ((f0 w) * (f2 w)) + (31669 / 250000 : ℝ) * ((f0 w) * (cut46 w))))))) + (((((6619 / 200000 : ℝ) * ((f1 w) * ((-(cut50 w)))) + (1962 / 15625 : ℝ) * ((f1 w) * ((-(cut62 w))))) + ((63329 / 1000000 : ℝ) * ((f2 w) * (f2 w)) + ((24627 / 1000000 : ℝ) * ((f2 w) * (f6 w)) + (11209 / 1000000 : ℝ) * ((f2 w) * (f8 w))))) + (((59413 / 1000000 : ℝ) * ((f2 w) * (f11 w)) + ((29193 / 200000 : ℝ) * ((f2 w) * (f16 w)) + (49953 / 200000 : ℝ) * ((f2 w) * (f19 w)))) + ((34697 / 200000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + ((6091 / 1000000 : ℝ) * ((f2 w) * (cut46 w)) + (174769 / 1000000 : ℝ) * ((f2 w) * ((-(cut47 w)))))))) + ((((12357 / 1000000 : ℝ) * ((f4 w) * (f9 w)) + (52243 / 250000 : ℝ) * ((f4 w) * (f19 w))) + ((4287 / 125000 : ℝ) * ((f4 w) * ((-(cut0 w)))) + ((32561 / 1000000 : ℝ) * ((f5 w) * ((-(cut0 w)))) + (39251 / 1000000 : ℝ) * ((f6 w) * (f6 w))))) + (((191953 / 1000000 : ℝ) * ((f6 w) * (f10 w)) + ((24817 / 1000000 : ℝ) * ((f6 w) * (cut46 w)) + (60827 / 1000000 : ℝ) * ((f7 w) * (cut45 w)))) + ((424627 / 1000000 : ℝ) * ((f7 w) * (cut46 w)) + ((3621 / 200000 : ℝ) * ((f8 w) * (cut46 w)) + (9493 / 125000 : ℝ) * ((f8 w) * ((-(cut59 w)))))))))) + ((((((175827 / 1000000 : ℝ) * ((f9 w) * (f17 w)) + (300547 / 1000000 : ℝ) * ((f10 w) * (f10 w))) + ((3053 / 1000000 : ℝ) * ((f10 w) * (f13 w)) + ((25853 / 125000 : ℝ) * ((f10 w) * (f14 w)) + (496311 / 500000 : ℝ) * ((f10 w) * ((-(cut0 w))))))) + (((498511 / 1000000 : ℝ) * ((f10 w) * (cut45 w)) + (109037 / 500000 : ℝ) * ((f10 w) * (cut46 w))) + ((103919 / 1000000 : ℝ) * ((f10 w) * (cut49 w)) + ((475707 / 1000000 : ℝ) * ((f10 w) * ((-(cut50 w)))) + (138739 / 1000000 : ℝ) * ((f10 w) * ((-(cut59 w)))))))) + ((((333973 / 1000000 : ℝ) * ((f10 w) * ((-(cut62 w)))) + (61357 / 1000000 : ℝ) * ((f12 w) * (f17 w))) + ((33623 / 500000 : ℝ) * ((f12 w) * (f18 w)) + ((33303 / 500000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + (18473 / 500000 : ℝ) * ((f13 w) * ((-(cut62 w))))))) + (((76671 / 500000 : ℝ) * ((f16 w) * (cut46 w)) + ((5269 / 50000 : ℝ) * ((f17 w) * ((-(cut0 w)))) + (38651 / 500000 : ℝ) * ((f18 w) * (f20 w)))) + ((482453 / 1000000 : ℝ) * ((f18 w) * (cut46 w)) + ((187231 / 500000 : ℝ) * ((f18 w) * ((-(cut50 w)))) + (9827 / 200000 : ℝ) * ((f19 w) * ((-(cut48 w))))))))) + (((((153541 / 1000000 : ℝ) * ((f19 w) * ((-(cut62 w)))) + (111119 / 1000000 : ℝ) * ((f20 w) * ((-(cut0 w))))) + ((108829 / 1000000 : ℝ) * ((f20 w) * ((-(cut48 w)))) + ((429821 / 1000000 : ℝ) * (((-(cut0 w))) * (cut46 w)) + (25409 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut50 w))))))) + (((164093 / 1000000 : ℝ) * (((-(cut0 w))) * ((-(cut62 w)))) + ((397 / 10000 : ℝ) * ((cut45 w) * (cut45 w)) + (23957 / 500000 : ℝ) * ((cut45 w) * ((-(cut50 w)))))) + ((3541 / 250000 : ℝ) * ((cut46 w) * ((-(cut48 w)))) + ((340547 / 1000000 : ℝ) * ((cut46 w) * ((-(cut50 w)))) + (39327 / 100000 : ℝ) * (((-(cut48 w))) * ((-(cut50 w)))))))) + ((((5651 / 1000000 : ℝ) * (((-(cut50 w))) * ((-(cut59 w)))) + (169097 / 1000000 : ℝ) * (((-(cut59 w))) * ((-(cut62 w))))) + ((443 / 1000000 : ℝ) * (((((2 * (w 1) + (-(w 2))) + (w 3 + (-2) * (w 4))) + ((2 * (w 7) + 2 * (w 8)) + (w 9 + ((-(w 11)) + (-(w 12))))))) ^ 2) + ((61 / 250000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + ((-7) * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + (8 * (w 7) + (-6) * (w 8))) + (4 * (w 10) + ((-2) * (w 11) + (-(w 12))))))) ^ 2) + (2313 / 1000000 : ℝ) * (((((2 * (w 0) + (w 1 + 2 * (w 2))) + ((-(w 3)) + ((-4) * (w 4) + w 5))) + ((w 6 + (4 * (w 7) + 2 * (w 8))) + ((w 9 + w 10) + ((-3) * (w 11) + (-3) * (w 12)))))) ^ 2)))) + (((1161 / 500000 : ℝ) * (((((w 0 + (-2) * (w 1)) + (w 2 + ((-(w 3)) + 2 * (w 4)))) + ((4 * (w 6) + ((-4) * (w 7) + 3 * (w 9))) + (w 10 + ((-(w 11)) + (-(w 12))))))) ^ 2) + ((11533 / 64000000 : ℝ) * (w 0 * w 0) + (12621 / 32000000 : ℝ) * (w 0 * w 1))) + ((11509 / 32000000 : ℝ) * (w 0 * w 2) + ((13009 / 32000000 : ℝ) * (w 0 * w 3) + (13269 / 32000000 : ℝ) * (w 0 * w 4)))))))) + (((((((101 / 256000 : ℝ) * (w 0 * w 5) + (11213 / 32000000 : ℝ) * (w 0 * w 6)) + ((11117 / 32000000 : ℝ) * (w 0 * w 7) + ((13321 / 32000000 : ℝ) * (w 0 * w 8) + (12433 / 32000000 : ℝ) * (w 0 * w 9)))) + (((11777 / 32000000 : ℝ) * (w 0 * w 10) + (12469 / 32000000 : ℝ) * (w 0 * w 11)) + ((12361 / 32000000 : ℝ) * (w 0 * w 12) + ((12301 / 64000000 : ℝ) * (w 1 * w 1) + (12629 / 32000000 : ℝ) * (w 1 * w 2))))) + ((((12081 / 32000000 : ℝ) * (w 1 * w 3) + (11797 / 32000000 : ℝ) * (w 1 * w 4)) + ((12209 / 32000000 : ℝ) * (w 1 * w 5) + ((12493 / 32000000 : ℝ) * (w 1 * w 6) + (2601 / 6400000 : ℝ) * (w 1 * w 7)))) + (((12009 / 32000000 : ℝ) * (w 1 * w 8) + ((12177 / 32000000 : ℝ) * (w 1 * w 9) + (12481 / 32000000 : ℝ) * (w 1 * w 10))) + ((12213 / 32000000 : ℝ) * (w 1 * w 11) + ((12297 / 32000000 : ℝ) * (w 1 * w 12) + (11421 / 64000000 : ℝ) * (w 2 * w 2)))))) + (((((12953 / 32000000 : ℝ) * (w 2 * w 3) + (2649 / 6400000 : ℝ) * (w 2 * w 4)) + ((12729 / 32000000 : ℝ) * (w 2 * w 5) + ((11253 / 32000000 : ℝ) * (w 2 * w 6) + (11157 / 32000000 : ℝ) * (w 2 * w 7)))) + (((13329 / 32000000 : ℝ) * (w 2 * w 8) + ((12441 / 32000000 : ℝ) * (w 2 * w 9) + (2357 / 6400000 : ℝ) * (w 2 * w 10))) + ((12477 / 32000000 : ℝ) * (w 2 * w 11) + ((12273 / 32000000 : ℝ) * (w 2 * w 12) + (11669 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((11449 / 32000000 : ℝ) * (w 3 * w 4) + (2417 / 6400000 : ℝ) * (w 3 * w 5)) + ((13201 / 32000000 : ℝ) * (w 3 * w 6) + ((13361 / 32000000 : ℝ) * (w 3 * w 7) + (11469 / 32000000 : ℝ) * (w 3 * w 8)))) + (((12213 / 32000000 : ℝ) * (w 3 * w 9) + ((2561 / 6400000 : ℝ) * (w 3 * w 10) + (12153 / 32000000 : ℝ) * (w 3 * w 11))) + ((12237 / 32000000 : ℝ) * (w 3 * w 12) + ((11421 / 64000000 : ℝ) * (w 4 * w 4) + (11929 / 32000000 : ℝ) * (w 4 * w 5))))))) + ((((((13909 / 32000000 : ℝ) * (w 4 * w 6) + (2641 / 6400000 : ℝ) * (w 4 * w 7)) + ((11121 / 32000000 : ℝ) * (w 4 * w 8) + ((12409 / 32000000 : ℝ) * (w 4 * w 9) + (13033 / 32000000 : ℝ) * (w 4 * w 10)))) + (((12093 / 32000000 : ℝ) * (w 4 * w 11) + (2461 / 6400000 : ℝ) * (w 4 * w 12)) + ((2449 / 12800000 : ℝ) * (w 5 * w 5) + ((12753 / 32000000 : ℝ) * (w 5 * w 6) + (12817 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((2409 / 6400000 : ℝ) * (w 5 * w 8) + (12341 / 32000000 : ℝ) * (w 5 * w 9)) + ((12517 / 32000000 : ℝ) * (w 5 * w 10) + ((12153 / 32000000 : ℝ) * (w 5 * w 11) + (12173 / 32000000 : ℝ) * (w 5 * w 12)))) + (((11213 / 64000000 : ℝ) * (w 6 * w 6) + ((10317 / 32000000 : ℝ) * (w 6 * w 7) + (13609 / 32000000 : ℝ) * (w 6 * w 8))) + ((101 / 256000 : ℝ) * (w 6 * w 9) + ((11617 / 32000000 : ℝ) * (w 6 * w 10) + (12597 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((12361 / 32000000 : ℝ) * (w 6 * w 12) + (2281 / 12800000 : ℝ) * (w 7 * w 7)) + ((13641 / 32000000 : ℝ) * (w 7 * w 8) + ((12017 / 32000000 : ℝ) * (w 7 * w 9) + (11457 / 32000000 : ℝ) * (w 7 * w 10)))) + (((12629 / 32000000 : ℝ) * (w 7 * w 11) + ((12457 / 32000000 : ℝ) * (w 7 * w 12) + (11461 / 64000000 : ℝ) * (w 8 * w 8))) + ((12301 / 32000000 : ℝ) * (w 8 * w 9) + ((12989 / 32000000 : ℝ) * (w 8 * w 10) + (11953 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((12101 / 32000000 : ℝ) * (w 8 * w 12) + (2513 / 12800000 : ℝ) * (w 9 * w 9)) + ((12421 / 32000000 : ℝ) * (w 9 * w 10) + ((12153 / 32000000 : ℝ) * (w 9 * w 11) + (12237 / 32000000 : ℝ) * (w 9 * w 12)))) + (((11957 / 64000000 : ℝ) * (w 10 * w 10) + ((497 / 1280000 : ℝ) * (w 10 * w 11) + (12317 / 32000000 : ℝ) * (w 10 * w 12))) + ((2489 / 12800000 : ℝ) * (w 11 * w 11) + ((12497 / 32000000 : ℝ) * (w 11 * w 12) + (12357 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h31)) (mul_nonneg (by norm_num) (mul_nonneg h1 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h26)) (mul_nonneg (by norm_num) (mul_nonneg h6 h31)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h29)) (mul_nonneg (by norm_num) (mul_nonneg h10 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h12 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h36))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h36)) (mul_nonneg (by norm_num) (mul_nonneg h20 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h36)) (mul_nonneg (by norm_num) (mul_nonneg h21 h41)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h30)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (mul_nonneg (by norm_num) (mul_nonneg h25 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (mul_nonneg (by norm_num) (mul_nonneg h26 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h33 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (mul_nonneg (by norm_num) (mul_nonneg h34 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h38 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h42))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg square3 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut46, cut47, cut48, cut49, cut50, cut59, cut62, take060_0, take060_1, take060_2, take060_3, take060_4, take060_5, take060_6, take060_7, take060_8, take060_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take060_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take060_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take060_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take060_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take060_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take060_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take060_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take060_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take060_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take060_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell060
end E128Session82f0.QFull
