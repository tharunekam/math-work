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

def take087_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10)))
  | _ => 0

def take087_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 8 + w 11))

def take087_2 (w : W) : W := fun i => match i.val with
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

def take087_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))

def take087_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take087_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take087_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12)))
  | _ => w 12

def take087_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 11 => 0
  | _ => w 12

def take087_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell087 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (_h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ cut89 w)
    (h41 : 0 ≤ cut90 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (cut90 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 6 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (((f6 w + 3 * (f7 w)) + (f11 w + f14 w)) + ((2 * (f19 w) + (-(cut45 w))) + (2 * (cut89 w) + 2 * (cut90 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap0 : ∀ i, 0 ≤ take087_0 w i ∧ take087_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take087_0 w) = mass w / 2 := by
    norm_num [mass, take087_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + w 11)) := by
    calc
      0 ≤ (f7 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + w 11))) := by
    calc
      0 ≤ cut90 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap1 : ∀ i, 0 ≤ take087_1 w i ∧ take087_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take087_1 w) = mass w / 2 := by
    norm_num [mass, take087_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f6 w + (2 * (f7 w) + f19 w)) + (cut89 w + (cut90 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((2 * (f7 w) + (f11 w + f19 w)) + ((-(cut45 w)) + (cut89 w + 2 * (cut90 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap2 : ∀ i, 0 ≤ take087_2 w i ∧ take087_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take087_2 w) = mass w / 2 := by
    norm_num [mass, take087_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f6 w + 2 * (f7 w)) + (f19 w + (cut89 w + cut90 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 5)) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f3 w)) + (f7 w + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * (f20 w) + (1 / 2 : ℝ) * (cut89 w)) + (cut90 w + (1 / 16 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap3 : ∀ i, 0 ≤ take087_3 w i ∧ take087_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take087_3 w) = mass w / 2 := by
    norm_num [mass, take087_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + (2 * (f6 w) + 3 * (f7 w))) + ((2 * (f19 w) + f20 w) + (2 * (cut89 w) + 2 * (cut90 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap4 : ∀ i, 0 ≤ take087_4 w i ∧ take087_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take087_4 w) = mass w / 2 := by
    norm_num [mass, take087_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f6 w) + 2 * (f7 w)) + ((1 / 2 : ℝ) * (f9 w) + (1 / 2 : ℝ) * (f16 w))) + ((f19 w + (1 / 2 : ℝ) * (f20 w)) + ((1 / 2 : ℝ) * (cut89 w) + ((3 / 2 : ℝ) * (cut90 w) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap5 : ∀ i, 0 ≤ take087_5 w i ∧ take087_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take087_5 w) = mass w / 2 := by
    norm_num [mass, take087_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12))) := by
    calc
      0 ≤ (((f6 w + 3 * (f7 w)) + (f9 w + 2 * (f14 w))) + ((f19 w + f20 w) + ((-(cut45 w)) + (2 * (cut89 w) + 3 * (cut90 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut90 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap6 : ∀ i, 0 ≤ take087_6 w i ∧ take087_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take087_6 w) = mass w / 2 := by
    norm_num [mass, take087_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi7 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap7 : ∀ i, 0 ≤ take087_7 w i ∧ take087_7 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take087_7 w) = mass w / 2 := by
    norm_num [mass, take087_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f6 w + (f7 w + f16 w)) + (f19 w + (cut89 w + cut90 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((2 * (f7 w) + (f9 w + f14 w)) + (f20 w + (cut89 w + 2 * (cut90 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap8 : ∀ i, 0 ≤ take087_8 w i ∧ take087_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take087_8 w) = mass w / 2 := by
    norm_num [mass, take087_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((9 / 1000 : ℝ) * (energy (take087_0 w)) + (47 / 250 : ℝ) * (energy (take087_1 w))) + ((27 / 250 : ℝ) * (energy (take087_2 w)) + (217 / 1000 : ℝ) * (energy (take087_3 w)))) + (((31 / 125 : ℝ) * (energy (take087_4 w)) + (3 / 125 : ℝ) * (energy (take087_5 w))) + ((4 / 125 : ℝ) * (energy (take087_6 w)) + ((39 / 1000 : ℝ) * (energy (take087_7 w)) + (27 / 200 : ℝ) * (energy (take087_8 w)))))) := by
    calc
      0 ≤ ((((((((647 / 1000 : ℝ) * ((w 0) * (f7 w)) + (349 / 1000 : ℝ) * ((w 0) * (f9 w))) + ((79 / 1000 : ℝ) * ((w 0) * (f17 w)) + (7 / 500 : ℝ) * ((w 0) * (f19 w)))) + (((251 / 1000 : ℝ) * ((w 0) * (f20 w)) + (223 / 1000 : ℝ) * ((w 0) * ((-(cut45 w))))) + ((13 / 200 : ℝ) * ((w 0) * ((-(cut76 w)))) + ((143 / 250 : ℝ) * ((w 0) * (cut89 w)) + (49 / 200 : ℝ) * ((w 0) * (cut90 w)))))) + ((((223 / 1000 : ℝ) * ((w 1) * (cut89 w)) + (4 / 25 : ℝ) * ((w 2) * (f20 w))) + ((213 / 1000 : ℝ) * ((w 5) * (f12 w)) + ((97 / 1000 : ℝ) * ((w 5) * (f14 w)) + (29 / 500 : ℝ) * ((w 5) * (f15 w))))) + (((17 / 1000 : ℝ) * ((w 5) * (f19 w)) + (29 / 500 : ℝ) * ((w 5) * ((-(cut45 w))))) + ((79 / 1000 : ℝ) * ((w 5) * ((-(cut85 w)))) + ((29 / 500 : ℝ) * ((w 5) * (cut88 w)) + (87 / 500 : ℝ) * ((w 6) * (cut90 w))))))) + (((((3 / 500 : ℝ) * ((w 10) * (f20 w)) + (3 / 200 : ℝ) * ((w 10) * (cut89 w))) + ((43 / 250 : ℝ) * ((w 11) * (f20 w)) + ((53 / 250 : ℝ) * ((f2 w) * (f6 w)) + (589 / 1000 : ℝ) * ((f2 w) * (f7 w))))) + (((23 / 250 : ℝ) * ((f2 w) * (f13 w)) + (23 / 250 : ℝ) * ((f2 w) * (f18 w))) + ((391 / 1000 : ℝ) * ((f2 w) * (f19 w)) + ((47 / 1000 : ℝ) * ((f2 w) * (cut89 w)) + (114 / 125 : ℝ) * ((f2 w) * (cut90 w)))))) + ((((479 / 1000 : ℝ) * ((f3 w) * (cut90 w)) + (13 / 125 : ℝ) * ((f4 w) * (cut90 w))) + ((221 / 1000 : ℝ) * ((f5 w) * (f20 w)) + ((3 / 500 : ℝ) * ((f5 w) * ((-(cut45 w)))) + (27 / 100 : ℝ) * ((f5 w) * (cut90 w))))) + (((219 / 1000 : ℝ) * ((f6 w) * (f6 w)) + (91 / 1000 : ℝ) * ((f6 w) * (f9 w))) + ((91 / 500 : ℝ) * ((f6 w) * (f16 w)) + ((127 / 1000 : ℝ) * ((f6 w) * (f19 w)) + (21 / 200 : ℝ) * ((f6 w) * (f20 w)))))))) + ((((((17 / 500 : ℝ) * ((f6 w) * ((-(cut45 w)))) + (123 / 1000 : ℝ) * ((f7 w) * (f7 w))) + ((59 / 250 : ℝ) * ((f7 w) * (f13 w)) + ((92 / 125 : ℝ) * ((f7 w) * (f14 w)) + (1 / 10 : ℝ) * ((f7 w) * (f20 w))))) + (((1 / 100 : ℝ) * ((f7 w) * ((-(cut45 w)))) + (67 / 250 : ℝ) * ((f10 w) * (cut90 w))) + ((121 / 1000 : ℝ) * ((f11 w) * (cut89 w)) + ((349 / 1000 : ℝ) * ((f13 w) * (f14 w)) + (13 / 100 : ℝ) * ((f13 w) * ((-(cut0 w)))))))) + ((((7 / 50 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (7 / 500 : ℝ) * ((f13 w) * (cut89 w))) + ((297 / 1000 : ℝ) * ((f13 w) * (cut90 w)) + ((271 / 1000 : ℝ) * ((f14 w) * (f18 w)) + (263 / 1000 : ℝ) * ((f14 w) * (f20 w))))) + (((461 / 1000 : ℝ) * ((f14 w) * ((-(cut45 w)))) + (903 / 1000 : ℝ) * ((f14 w) * (cut90 w))) + ((17 / 1000 : ℝ) * ((f17 w) * (f20 w)) + ((11 / 200 : ℝ) * ((f18 w) * ((-(cut45 w)))) + (181 / 500 : ℝ) * ((f19 w) * (f19 w))))))) + (((((341 / 1000 : ℝ) * ((f19 w) * (cut89 w)) + (151 / 250 : ℝ) * ((f19 w) * (cut90 w))) + ((3 / 10 : ℝ) * ((f20 w) * ((-(cut76 w)))) + ((177 / 1000 : ℝ) * ((f20 w) * (cut88 w)) + (319 / 1000 : ℝ) * ((f20 w) * (cut90 w))))) + (((13 / 200 : ℝ) * (((-(cut76 w))) * (cut89 w)) + (13 / 125 : ℝ) * ((cut88 w) * (cut90 w))) + ((63 / 200 : ℝ) * ((cut89 w) * (cut89 w)) + ((1 / 5 : ℝ) * ((cut89 w) * (cut90 w)) + (1 / 320 : ℝ) * (w 0 * w 0))))) + ((((3 / 500 : ℝ) * (w 0 * w 1) + (3 / 500 : ℝ) * (w 0 * w 2)) + ((7 / 1000 : ℝ) * (w 0 * w 3) + ((81 / 4000 : ℝ) * (w 0 * w 4) + (49 / 8000 : ℝ) * (w 0 * w 5)))) + (((7 / 1000 : ℝ) * (w 0 * w 6) + (1 / 160 : ℝ) * (w 0 * w 7)) + ((59 / 8000 : ℝ) * (w 0 * w 8) + ((47 / 8000 : ℝ) * (w 0 * w 9) + (53 / 8000 : ℝ) * (w 0 * w 10)))))))) + (((((((53 / 8000 : ℝ) * (w 0 * w 11) + (3 / 400 : ℝ) * (w 0 * w 12)) + ((23 / 8000 : ℝ) * (w 1 * w 1) + ((27 / 4000 : ℝ) * (w 1 * w 2) + (27 / 4000 : ℝ) * (w 1 * w 3)))) + (((7 / 1000 : ℝ) * (w 1 * w 4) + (47 / 8000 : ℝ) * (w 1 * w 5)) + ((31 / 4000 : ℝ) * (w 1 * w 6) + ((7 / 1000 : ℝ) * (w 1 * w 7) + (57 / 8000 : ℝ) * (w 1 * w 8))))) + ((((53 / 8000 : ℝ) * (w 1 * w 9) + (51 / 8000 : ℝ) * (w 1 * w 10)) + ((51 / 8000 : ℝ) * (w 1 * w 11) + ((1 / 160 : ℝ) * (w 1 * w 12) + (23 / 8000 : ℝ) * (w 2 * w 2)))) + (((23 / 4000 : ℝ) * (w 2 * w 3) + (3 / 500 : ℝ) * (w 2 * w 4)) + ((11 / 1600 : ℝ) * (w 2 * w 5) + ((27 / 4000 : ℝ) * (w 2 * w 6) + (3 / 500 : ℝ) * (w 2 * w 7)))))) + (((((57 / 8000 : ℝ) * (w 2 * w 8) + (9 / 1600 : ℝ) * (w 2 * w 9)) + ((59 / 8000 : ℝ) * (w 2 * w 10) + ((59 / 8000 : ℝ) * (w 2 * w 11) + (1 / 160 : ℝ) * (w 2 * w 12)))) + (((23 / 8000 : ℝ) * (w 3 * w 3) + (3 / 500 : ℝ) * (w 3 * w 4)) + ((47 / 8000 : ℝ) * (w 3 * w 5) + ((27 / 4000 : ℝ) * (w 3 * w 6) + (3 / 500 : ℝ) * (w 3 * w 7))))) + ((((57 / 8000 : ℝ) * (w 3 * w 8) + (9 / 1600 : ℝ) * (w 3 * w 9)) + ((59 / 8000 : ℝ) * (w 3 * w 10) + ((59 / 8000 : ℝ) * (w 3 * w 11) + (1 / 160 : ℝ) * (w 3 * w 12)))) + (((1 / 320 : ℝ) * (w 4 * w 4) + (49 / 8000 : ℝ) * (w 4 * w 5)) + ((7 / 1000 : ℝ) * (w 4 * w 6) + ((1 / 160 : ℝ) * (w 4 * w 7) + (51 / 8000 : ℝ) * (w 4 * w 8))))))) + ((((((47 / 8000 : ℝ) * (w 4 * w 9) + (61 / 8000 : ℝ) * (w 4 * w 10)) + ((61 / 8000 : ℝ) * (w 4 * w 11) + ((13 / 2000 : ℝ) * (w 4 * w 12) + (3 / 1000 : ℝ) * (w 5 * w 5)))) + (((47 / 8000 : ℝ) * (w 5 * w 6) + (57 / 8000 : ℝ) * (w 5 * w 7)) + ((21 / 4000 : ℝ) * (w 5 * w 8) + ((27 / 4000 : ℝ) * (w 5 * w 9) + (11 / 2000 : ℝ) * (w 5 * w 10))))) + ((((3 / 400 : ℝ) * (w 5 * w 11) + (59 / 8000 : ℝ) * (w 5 * w 12)) + ((23 / 8000 : ℝ) * (w 6 * w 6) + ((7 / 1000 : ℝ) * (w 6 * w 7) + (49 / 8000 : ℝ) * (w 6 * w 8)))) + (((53 / 8000 : ℝ) * (w 6 * w 9) + (51 / 8000 : ℝ) * (w 6 * w 10)) + ((59 / 8000 : ℝ) * (w 6 * w 11) + ((21 / 4000 : ℝ) * (w 6 * w 12) + (1 / 320 : ℝ) * (w 7 * w 7)))))) + (((((51 / 8000 : ℝ) * (w 7 * w 8) + (47 / 8000 : ℝ) * (w 7 * w 9)) + ((61 / 8000 : ℝ) * (w 7 * w 10) + ((53 / 8000 : ℝ) * (w 7 * w 11) + (3 / 400 : ℝ) * (w 7 * w 12)))) + (((13 / 4000 : ℝ) * (w 8 * w 8) + (1 / 125 : ℝ) * (w 8 * w 9)) + ((19 / 4000 : ℝ) * (w 8 * w 10) + ((27 / 4000 : ℝ) * (w 8 * w 11) + (53 / 8000 : ℝ) * (w 8 * w 12))))) + ((((11 / 4000 : ℝ) * (w 9 * w 9) + (29 / 4000 : ℝ) * (w 9 * w 10)) + ((29 / 4000 : ℝ) * (w 9 * w 11) + ((57 / 8000 : ℝ) * (w 9 * w 12) + (7 / 2000 : ℝ) * (w 10 * w 10)))) + (((3 / 500 : ℝ) * (w 10 * w 11) + (47 / 8000 : ℝ) * (w 10 * w 12)) + ((1 / 400 : ℝ) * (w 11 * w 11) + ((47 / 8000 : ℝ) * (w 11 * w 12) + (27 / 8000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h30)) (mul_nonneg (by norm_num) (mul_nonneg h0 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h33)) (mul_nonneg (by norm_num) (mul_nonneg h0 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h40)) (mul_nonneg (by norm_num) (mul_nonneg h0 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h40)) (mul_nonneg (by norm_num) (mul_nonneg h2 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h39)) (mul_nonneg (by norm_num) (mul_nonneg h6 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h10 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h26)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h27 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h40)) (mul_nonneg (by norm_num) (mul_nonneg h39 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90, take087_0, take087_1, take087_2, take087_3, take087_4, take087_5, take087_6, take087_7, take087_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take087_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take087_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take087_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take087_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take087_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take087_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take087_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take087_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take087_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell087
end E128Session82f0.QFull
