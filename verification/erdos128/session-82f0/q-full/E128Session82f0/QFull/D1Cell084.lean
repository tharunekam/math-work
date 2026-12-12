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

def take084_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10)))

def take084_1 (w : W) : W := fun i => match i.val with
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

def take084_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | _ => 0

def take084_3 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 10)))
  | _ => 0

def take084_4 (w : W) : W := fun i => match i.val with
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

def take084_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take084_6 (w : W) : W := fun i => match i.val with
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

def take084_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take084_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take084_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | _ => w 12

def take084_10 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell084 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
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
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ cut85 w)
    (h39 : 0 ≤ cut86 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (f5 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut86 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap0 : ∀ i, 0 ≤ take084_0 w i ∧ take084_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take084_0 w) = mass w / 2 := by
    norm_num [mass, take084_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ ((2 * (f5 w) + f15 w) + (f17 w + (cut85 w + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ (cut86 w + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap1 : ∀ i, 0 ≤ take084_1 w i ∧ take084_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take084_1 w) = mass w / 2 := by
    norm_num [mass, take084_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + (f19 w + ((-(cut45 w)) + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi2 : 0 ≤ w 11 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ ((f5 w + (f14 w + f15 w)) + (f18 w + (cut85 w + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap2 : ∀ i, 0 ≤ take084_2 w i ∧ take084_2 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take084_2 w) = mass w / 2 := by
    norm_num [mass, take084_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f14 w))) + ((1 / 2 : ℝ) * (f15 w) + ((1 / 2 : ℝ) * ((-(cut45 w))) + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap3 : ∀ i, 0 ≤ take084_3 w i ∧ take084_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take084_3 w) = mass w / 2 := by
    norm_num [mass, take084_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f5 w + (f7 w + f15 w)) + (f18 w + (cut85 w + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + (f19 w + ((-(cut45 w)) + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap4 : ∀ i, 0 ≤ take084_4 w i ∧ take084_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take084_4 w) = mass w / 2 := by
    norm_num [mass, take084_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut86 w + w 3) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut45 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap5 : ∀ i, 0 ≤ take084_5 w i ∧ take084_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take084_5 w) = mass w / 2 := by
    norm_num [mass, take084_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f5 w + (f14 w + f15 w)) + (f18 w + (cut85 w + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap6 : ∀ i, 0 ≤ take084_6 w i ∧ take084_6 w i ≤ w i := by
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
  have mass6 : mass (take084_6 w) = mass w / 2 := by
    norm_num [mass, take084_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ (f18 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut86 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap7 : ∀ i, 0 ≤ take084_7 w i ∧ take084_7 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take084_7 w) = mass w / 2 := by
    norm_num [mass, take084_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + ((1 / 2 : ℝ) * (f8 w) + ((1 / 2 : ℝ) * (f12 w) + (3 / 2 : ℝ) * (f18 w)))) + (((1 / 2 : ℝ) * (f19 w) + (1 / 2 : ℝ) * ((-(cut45 w)))) + ((1 / 2 : ℝ) * (cut85 w) + (cut86 w + (1 / 2 : ℝ) * (w 3))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut86 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap8 : ∀ i, 0 ≤ take084_8 w i ∧ take084_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take084_8 w) = mass w / 2 := by
    norm_num [mass, take084_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f5 w + (f14 w + f18 w)) + (f19 w + (cut85 w + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + (f15 w + ((-(cut45 w)) + cut86 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap9 : ∀ i, 0 ≤ take084_9 w i ∧ take084_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take084_9 w) = mass w / 2 := by
    norm_num [mass, take084_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have hi10 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut85 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86] ; ring
  have cap10 : ∀ i, 0 ≤ take084_10 w i ∧ take084_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take084_10 w) = mass w / 2 := by
    norm_num [mass, take084_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((13 / 100 : ℝ) * (energy (take084_0 w)) + (18 / 125 : ℝ) * (energy (take084_1 w))) + ((47 / 1000 : ℝ) * (energy (take084_2 w)) + ((97 / 1000 : ℝ) * (energy (take084_3 w)) + (16 / 125 : ℝ) * (energy (take084_4 w))))) + (((3 / 250 : ℝ) * (energy (take084_5 w)) + ((13 / 50 : ℝ) * (energy (take084_6 w)) + (7 / 500 : ℝ) * (energy (take084_7 w)))) + ((3 / 1000 : ℝ) * (energy (take084_8 w)) + ((9 / 1000 : ℝ) * (energy (take084_9 w)) + (39 / 250 : ℝ) * (energy (take084_10 w)))))) := by
    calc
      0 ≤ ((((((((3 / 125 : ℝ) * ((w 0) * (f10 w)) + (123 / 1000 : ℝ) * ((w 2) * ((-(cut45 w))))) + ((19 / 250 : ℝ) * ((w 3) * (f3 w)) + ((201 / 1000 : ℝ) * ((w 3) * (f5 w)) + (31 / 100 : ℝ) * ((w 3) * (f18 w))))) + (((3 / 125 : ℝ) * ((w 3) * (f19 w)) + (3 / 125 : ℝ) * ((w 3) * (cut85 w))) + ((57 / 1000 : ℝ) * ((w 3) * (cut86 w)) + ((53 / 250 : ℝ) * ((w 5) * (f2 w)) + (1 / 100 : ℝ) * ((w 5) * (f6 w)))))) + ((((41 / 500 : ℝ) * ((w 5) * (f20 w)) + (7 / 200 : ℝ) * ((w 10) * (f10 w))) + ((353 / 1000 : ℝ) * ((w 10) * (f18 w)) + ((171 / 1000 : ℝ) * ((f0 w) * (f2 w)) + (1 / 4 : ℝ) * ((f0 w) * (f18 w))))) + (((54 / 125 : ℝ) * ((f0 w) * (cut86 w)) + (43 / 1000 : ℝ) * ((f1 w) * ((-(cut45 w))))) + ((3 / 125 : ℝ) * ((f1 w) * (cut86 w)) + ((31 / 250 : ℝ) * ((f2 w) * (f4 w)) + (231 / 1000 : ℝ) * ((f2 w) * (f10 w))))))) + (((((47 / 1000 : ℝ) * ((f2 w) * (f14 w)) + (59 / 500 : ℝ) * ((f2 w) * (f15 w))) + ((13 / 100 : ℝ) * ((f2 w) * (f19 w)) + ((23 / 1000 : ℝ) * ((f2 w) * ((-(cut76 w)))) + (39 / 1000 : ℝ) * ((f2 w) * (cut84 w))))) + (((9 / 125 : ℝ) * ((f3 w) * (f6 w)) + (187 / 1000 : ℝ) * ((f3 w) * (f18 w))) + ((609 / 1000 : ℝ) * ((f3 w) * (cut86 w)) + ((451 / 1000 : ℝ) * ((f5 w) * (f5 w)) + (121 / 500 : ℝ) * ((f5 w) * (f6 w)))))) + ((((619 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (379 / 500 : ℝ) * ((f5 w) * ((-(cut45 w))))) + ((1 / 250 : ℝ) * ((f6 w) * (f7 w)) + ((21 / 500 : ℝ) * ((f6 w) * (f8 w)) + (417 / 1000 : ℝ) * ((f6 w) * (f15 w))))) + (((237 / 1000 : ℝ) * ((f6 w) * (f18 w)) + ((13 / 125 : ℝ) * ((f6 w) * (cut85 w)) + (601 / 1000 : ℝ) * ((f6 w) * (cut86 w)))) + ((76 / 125 : ℝ) * ((f7 w) * (f10 w)) + ((319 / 1000 : ℝ) * ((f7 w) * (f19 w)) + (7 / 250 : ℝ) * ((f7 w) * (f20 w)))))))) + ((((((71 / 500 : ℝ) * ((f7 w) * ((-(cut45 w)))) + (219 / 1000 : ℝ) * ((f7 w) * (cut85 w))) + ((1 / 40 : ℝ) * ((f8 w) * (f20 w)) + ((219 / 1000 : ℝ) * ((f9 w) * (cut85 w)) + (259 / 1000 : ℝ) * ((f10 w) * (f14 w))))) + (((249 / 1000 : ℝ) * ((f10 w) * (f18 w)) + (29 / 250 : ℝ) * ((f10 w) * ((-(cut45 w))))) + ((49 / 250 : ℝ) * ((f10 w) * (cut85 w)) + ((237 / 500 : ℝ) * ((f11 w) * (cut85 w)) + (101 / 500 : ℝ) * ((f11 w) * (cut86 w)))))) + ((((3 / 125 : ℝ) * ((f12 w) * (f12 w)) + (259 / 1000 : ℝ) * ((f12 w) * (f15 w))) + ((11 / 1000 : ℝ) * ((f12 w) * (f18 w)) + ((259 / 1000 : ℝ) * ((f12 w) * (cut85 w)) + (27 / 125 : ℝ) * ((f13 w) * ((-(cut45 w))))))) + (((3 / 40 : ℝ) * ((f14 w) * (f14 w)) + ((36 / 125 : ℝ) * ((f14 w) * (f19 w)) + (189 / 1000 : ℝ) * ((f14 w) * ((-(cut45 w)))))) + ((219 / 1000 : ℝ) * ((f14 w) * (cut85 w)) + ((67 / 250 : ℝ) * ((f15 w) * (f20 w)) + (43 / 200 : ℝ) * ((f18 w) * (f18 w))))))) + (((((32 / 125 : ℝ) * ((f18 w) * (f19 w)) + (419 / 1000 : ℝ) * ((f18 w) * (f20 w))) + ((39 / 500 : ℝ) * ((f18 w) * ((-(cut45 w)))) + ((613 / 1000 : ℝ) * ((f18 w) * (cut86 w)) + (37 / 250 : ℝ) * ((f19 w) * (f20 w))))) + (((169 / 1000 : ℝ) * ((f19 w) * ((-(cut45 w)))) + (219 / 500 : ℝ) * ((f19 w) * (cut86 w))) + ((33 / 200 : ℝ) * ((f20 w) * (cut84 w)) + ((7 / 40 : ℝ) * ((f20 w) * (cut85 w)) + (249 / 1000 : ℝ) * ((f20 w) * (cut86 w)))))) + ((((101 / 500 : ℝ) * (((-(cut0 w))) * (cut85 w)) + (79 / 250 : ℝ) * (((-(cut45 w))) * (cut85 w))) + ((37 / 1000 : ℝ) * (((-(cut45 w))) * (cut86 w)) + ((103 / 32000 : ℝ) * (w 0 * w 0) + (23 / 3200 : ℝ) * (w 0 * w 1)))) + (((137 / 16000 : ℝ) * (w 0 * w 2) + ((133 / 16000 : ℝ) * (w 0 * w 3) + (141 / 16000 : ℝ) * (w 0 * w 4))) + ((147 / 16000 : ℝ) * (w 0 * w 5) + ((141 / 16000 : ℝ) * (w 0 * w 6) + (191 / 16000 : ℝ) * (w 0 * w 7)))))))) + (((((((111 / 16000 : ℝ) * (w 0 * w 8) + (171 / 16000 : ℝ) * (w 0 * w 9)) + ((143 / 16000 : ℝ) * (w 0 * w 10) + ((151 / 16000 : ℝ) * (w 0 * w 11) + (113 / 16000 : ℝ) * (w 0 * w 12)))) + (((127 / 32000 : ℝ) * (w 1 * w 1) + (133 / 16000 : ℝ) * (w 1 * w 2)) + ((129 / 16000 : ℝ) * (w 1 * w 3) + ((137 / 16000 : ℝ) * (w 1 * w 4) + (143 / 16000 : ℝ) * (w 1 * w 5))))) + ((((153 / 16000 : ℝ) * (w 1 * w 6) + (171 / 16000 : ℝ) * (w 1 * w 7)) + ((139 / 16000 : ℝ) * (w 1 * w 8) + ((151 / 16000 : ℝ) * (w 1 * w 9) + (139 / 16000 : ℝ) * (w 1 * w 10)))) + (((147 / 16000 : ℝ) * (w 1 * w 11) + (1 / 128 : ℝ) * (w 1 * w 12)) + ((139 / 32000 : ℝ) * (w 2 * w 2) + ((27 / 3200 : ℝ) * (w 2 * w 3) + (159 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((133 / 16000 : ℝ) * (w 2 * w 5) + (143 / 16000 : ℝ) * (w 2 * w 6)) + ((161 / 16000 : ℝ) * (w 2 * w 7) + ((129 / 16000 : ℝ) * (w 2 * w 8) + (157 / 16000 : ℝ) * (w 2 * w 9)))) + (((529 / 16000 : ℝ) * (w 2 * w 10) + (137 / 16000 : ℝ) * (w 2 * w 11)) + ((99 / 16000 : ℝ) * (w 2 * w 12) + ((131 / 32000 : ℝ) * (w 3 * w 3) + (31 / 3200 : ℝ) * (w 3 * w 4))))) + ((((29 / 3200 : ℝ) * (w 3 * w 5) + (31 / 3200 : ℝ) * (w 3 * w 6)) + ((157 / 16000 : ℝ) * (w 3 * w 7) + ((1 / 128 : ℝ) * (w 3 * w 8) + (137 / 16000 : ℝ) * (w 3 * w 9)))) + (((157 / 16000 : ℝ) * (w 3 * w 10) + ((133 / 16000 : ℝ) * (w 3 * w 11) + (111 / 16000 : ℝ) * (w 3 * w 12))) + ((147 / 32000 : ℝ) * (w 4 * w 4) + ((153 / 16000 : ℝ) * (w 4 * w 5) + (131 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((117 / 16000 : ℝ) * (w 4 * w 7) + (133 / 16000 : ℝ) * (w 4 * w 8)) + ((129 / 16000 : ℝ) * (w 4 * w 9) + ((149 / 16000 : ℝ) * (w 4 * w 10) + (1 / 128 : ℝ) * (w 4 * w 11)))) + (((151 / 16000 : ℝ) * (w 4 * w 12) + (159 / 32000 : ℝ) * (w 5 * w 5)) + ((137 / 16000 : ℝ) * (w 5 * w 6) + ((107 / 16000 : ℝ) * (w 5 * w 7) + (31 / 3200 : ℝ) * (w 5 * w 8))))) + ((((119 / 16000 : ℝ) * (w 5 * w 9) + (31 / 3200 : ℝ) * (w 5 * w 10)) + ((131 / 16000 : ℝ) * (w 5 * w 11) + ((157 / 16000 : ℝ) * (w 5 * w 12) + (23 / 6400 : ℝ) * (w 6 * w 6)))) + (((117 / 16000 : ℝ) * (w 6 * w 7) + ((149 / 16000 : ℝ) * (w 6 * w 8) + (29 / 3200 : ℝ) * (w 6 * w 9))) + ((133 / 16000 : ℝ) * (w 6 * w 10) + ((1 / 128 : ℝ) * (w 6 * w 11) + (167 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((87 / 32000 : ℝ) * (w 7 * w 7) + (167 / 16000 : ℝ) * (w 7 * w 8)) + ((131 / 16000 : ℝ) * (w 7 * w 9) + ((103 / 16000 : ℝ) * (w 7 * w 10) + (143 / 16000 : ℝ) * (w 7 * w 11)))) + (((137 / 16000 : ℝ) * (w 7 * w 12) + (119 / 32000 : ℝ) * (w 8 * w 8)) + ((131 / 16000 : ℝ) * (w 8 * w 9) + ((151 / 16000 : ℝ) * (w 8 * w 10) + (143 / 16000 : ℝ) * (w 8 * w 11))))) + ((((137 / 16000 : ℝ) * (w 8 * w 12) + (143 / 32000 : ℝ) * (w 9 * w 9)) + ((23 / 3200 : ℝ) * (w 9 * w 10) + ((139 / 16000 : ℝ) * (w 9 * w 11) + (133 / 16000 : ℝ) * (w 9 * w 12)))) + (((151 / 32000 : ℝ) * (w 10 * w 10) + ((127 / 16000 : ℝ) * (w 10 * w 11) + (169 / 16000 : ℝ) * (w 10 * w 12))) + ((27 / 6400 : ℝ) * (w 11 * w 11) + ((29 / 3200 : ℝ) * (w 11 * w 12) + (31 / 6400 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h18)) (mul_nonneg (by norm_num) (mul_nonneg h3 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h33)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h18)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h38)) (mul_nonneg (by norm_num) (mul_nonneg h24 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (mul_nonneg (by norm_num) (mul_nonneg h27 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h33)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h38)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut86, take084_0, take084_1, take084_2, take084_3, take084_4, take084_5, take084_6, take084_7, take084_8, take084_9, take084_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take084_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take084_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take084_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take084_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take084_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take084_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take084_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take084_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take084_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take084_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take084_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell084
end E128Session82f0.QFull
