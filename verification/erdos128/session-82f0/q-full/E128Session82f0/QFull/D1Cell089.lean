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

def take089_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))

def take089_1 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 11)))

def take089_2 (w : W) : W := fun i => match i.val with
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

def take089_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 9 + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take089_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + w 1) + (w 3 + (w 8 + w 12)))
  | _ => w 12

def take089_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take089_6 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | _ => w 12

def take089_7 (w : W) : W := fun i => match i.val with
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

def take089_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take089_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | _ => w 12

theorem cell089 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (_h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ cut91 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ ((f6 w + f7 w) + (f14 w + (f16 w + 2 * (cut91 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap0 : ∀ i, 0 ≤ take089_0 w i ∧ take089_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take089_0 w) = mass w / 2 := by
    norm_num [mass, take089_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 11))) := by
    calc
      0 ≤ ((2 * (f7 w) + (f10 w + f19 w)) + ((-(cut45 w)) + (cut91 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 11)))) := by
    calc
      0 ≤ (cut91 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap1 : ∀ i, 0 ≤ take089_1 w i ∧ take089_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take089_1 w) = mass w / 2 := by
    norm_num [mass, take089_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap2 : ∀ i, 0 ≤ take089_2 w i ∧ take089_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take089_2 w) = mass w / 2 := by
    norm_num [mass, take089_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 9 + (w 10 + w 11))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f6 w) + ((2 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * (f19 w))) + ((1 / 3 : ℝ) * (f20 w) + ((1 / 3 : ℝ) * ((-(cut89 w))) + (2 / 3 : ℝ) * (cut91 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 9 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap3 : ∀ i, 0 ≤ take089_3 w i ∧ take089_3 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take089_3 w) = mass w / 2 := by
    norm_num [mass, take089_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut76 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((-(cut85 w)) + (cut88 w + cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap4 : ∀ i, 0 ≤ take089_4 w i ∧ take089_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take089_4 w) = mass w / 2 := by
    norm_num [mass, take089_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f6 w) + ((2 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * (f19 w))) + ((1 / 3 : ℝ) * (f20 w) + ((1 / 3 : ℝ) * ((-(cut89 w))) + (2 / 3 : ℝ) * (cut91 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap5 : ∀ i, 0 ≤ take089_5 w i ∧ take089_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take089_5 w) = mass w / 2 := by
    norm_num [mass, take089_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f5 w)) + ((3 / 4 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f14 w) + (1 / 4 : ℝ) * (f20 w)))) + (((1 / 2 : ℝ) * ((-(cut85 w))) + (1 / 4 : ℝ) * ((-(cut89 w)))) + (cut91 w + ((1 / 2 : ℝ) * (w 0) + (1 / 4 : ℝ) * (w 10))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap6 : ∀ i, 0 ≤ take089_6 w i ∧ take089_6 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take089_6 w) = mass w / 2 := by
    norm_num [mass, take089_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap7 : ∀ i, 0 ≤ take089_7 w i ∧ take089_7 w i ≤ w i := by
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
  have mass7 : mass (take089_7 w) = mass w / 2 := by
    norm_num [mass, take089_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap8 : ∀ i, 0 ≤ take089_8 w i ∧ take089_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take089_8 w) = mass w / 2 := by
    norm_num [mass, take089_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((-(cut76 w)) + cut88 w) + (cut91 w + w 2)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91] ; ring
  have cap9 : ∀ i, 0 ≤ take089_9 w i ∧ take089_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take089_9 w) = mass w / 2 := by
    norm_num [mass, take089_9] ; ring
  have square0 : 0 ≤ (73 / 200000 : ℝ) * (((((3 * (w 0) + ((-8) * (w 1) + (-2) * (w 2))) + (w 3 + (5 * (w 4) + 2 * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + (((-7) * (w 9) + (-4) * (w 10)) + (3 * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1267 / 1000000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + (-(w 2)))) + ((-(w 3)) + (w 4 + (-2) * (w 5)))) + ((w 6 + (w 8 + 2 * (w 9))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (3 / 5000 : ℝ) * (((((w 0 + ((-5) * (w 1) + w 2)) + (2 * (w 3) + ((-(w 4)) + w 5))) + (((-2) * (w 6) + (6 * (w 7) + 3 * (w 8))) + ((-8) * (w 9) + (w 10 + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (3653 / 500000 : ℝ) * (((((w 0 + 3 * (w 1)) + ((-2) * (w 4) + (-2) * (w 7))) + (((-(w 8)) + 4 * (w 9)) + ((-(w 11)) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (2563 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-(w 4)) + (-(w 7)))) + (((-(w 8)) + 3 * (w 9)) + ((-(w 11)) + (-(w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (10379 / 1000000 : ℝ) * (((((4 * (w 1) + (-2) * (w 4)) + ((-(w 6)) + (-(w 8)))) + ((2 * (w 9) + w 10) + (w 11 + (-3) * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (27 / 25000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 5) + w 6))) + ((2 * (w 7) + ((-(w 8)) + (-(w 9)))) + (w 10 + ((-(w 11)) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (353 / 125000 : ℝ) * (((((2 * (w 0) + ((-(w 2)) + (-2) * (w 3))) + (w 4 + (w 5 + 2 * (w 6)))) + (((-(w 7)) + ((-3) * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (3 / 125000 : ℝ) * (((((5 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-4) * (w 5) + w 6))) + ((3 * (w 7) + (6 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-8) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (121 / 125000 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-3) * (w 5) + w 6))) + ((3 * (w 7) + (5 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (2207 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-(w 5)) + w 7))) + ((2 * (w 8) + (-(w 9))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (139 / 200000 : ℝ) * (((((5 * (w 0) + (5 * (w 1) + (-3) * (w 2))) + ((-2) * (w 3) + (w 4 + (-2) * (w 5)))) + ((2 * (w 6) + ((-2) * (w 7) + (-(w 8)))) + ((8 * (w 9) + w 10) + ((-3) * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (7141 / 1000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-(w 2)) + ((-(w 3)) + (-(w 5))))) + ((w 6 + (-(w 7))) + (3 * (w 9) + ((-(w 11)) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((2229 / 125000 : ℝ) * (energy (take089_0 w)) + (9939 / 125000 : ℝ) * (energy (take089_1 w))) + ((361697 / 1000000 : ℝ) * (energy (take089_2 w)) + ((8619 / 100000 : ℝ) * (energy (take089_3 w)) + (1447 / 1000000 : ℝ) * (energy (take089_4 w))))) + (((21537 / 250000 : ℝ) * (energy (take089_5 w)) + (15507 / 500000 : ℝ) * (energy (take089_6 w))) + ((1521 / 15625 : ℝ) * (energy (take089_7 w)) + ((206527 / 1000000 : ℝ) * (energy (take089_8 w)) + (32289 / 1000000 : ℝ) * (energy (take089_9 w)))))) := by
    calc
      0 ≤ ((((((((355233 / 500000 : ℝ) * ((w 0) * (f7 w)) + (67091 / 1000000 : ℝ) * ((w 0) * (f9 w))) + ((21159 / 200000 : ℝ) * ((w 0) * (f10 w)) + ((174427 / 500000 : ℝ) * ((w 0) * (f17 w)) + (243769 / 1000000 : ℝ) * ((w 0) * (f20 w))))) + (((4897 / 125000 : ℝ) * ((w 0) * (cut91 w)) + (145179 / 1000000 : ℝ) * ((w 2) * (f2 w))) + ((35357 / 500000 : ℝ) * ((w 2) * (f19 w)) + ((16509 / 1000000 : ℝ) * ((w 2) * (cut88 w)) + (10583 / 1000000 : ℝ) * ((w 3) * (cut91 w)))))) + ((((21763 / 250000 : ℝ) * ((w 4) * (f2 w)) + (4769 / 125000 : ℝ) * ((w 5) * (f16 w))) + ((1231 / 200000 : ℝ) * ((w 5) * (f17 w)) + ((53607 / 500000 : ℝ) * ((w 5) * (f19 w)) + (93737 / 1000000 : ℝ) * ((w 5) * ((-(cut45 w))))))) + (((49381 / 1000000 : ℝ) * ((w 5) * ((-(cut76 w)))) + ((56999 / 1000000 : ℝ) * ((w 5) * (cut84 w)) + (105631 / 500000 : ℝ) * ((w 5) * ((-(cut85 w)))))) + ((156361 / 500000 : ℝ) * ((w 10) * (f7 w)) + ((4337 / 200000 : ℝ) * ((w 10) * (f20 w)) + (47009 / 1000000 : ℝ) * ((f2 w) * (f3 w))))))) + (((((216083 / 1000000 : ℝ) * ((f2 w) * (f5 w)) + (53369 / 500000 : ℝ) * ((f2 w) * (f6 w))) + ((423037 / 1000000 : ℝ) * ((f2 w) * (f10 w)) + ((15853 / 1000000 : ℝ) * ((f2 w) * (f11 w)) + (299397 / 1000000 : ℝ) * ((f2 w) * (f13 w))))) + (((62533 / 250000 : ℝ) * ((f2 w) * (f14 w)) + ((24659 / 125000 : ℝ) * ((f2 w) * (f17 w)) + (54017 / 500000 : ℝ) * ((f2 w) * (f20 w)))) + ((153351 / 500000 : ℝ) * ((f2 w) * (cut88 w)) + ((122621 / 125000 : ℝ) * ((f2 w) * (cut91 w)) + (106177 / 1000000 : ℝ) * ((f5 w) * (f8 w)))))) + ((((19509 / 1000000 : ℝ) * ((f5 w) * (f9 w)) + (593 / 10000 : ℝ) * ((f5 w) * (f19 w))) + ((14211 / 500000 : ℝ) * ((f5 w) * (f20 w)) + ((89 / 10000 : ℝ) * ((f6 w) * (f7 w)) + (67867 / 1000000 : ℝ) * ((f6 w) * (f9 w))))) + (((55813 / 500000 : ℝ) * ((f6 w) * (f16 w)) + ((4529 / 500000 : ℝ) * ((f6 w) * (f17 w)) + (68999 / 500000 : ℝ) * ((f6 w) * (f19 w)))) + ((125373 / 1000000 : ℝ) * ((f6 w) * (f20 w)) + ((334393 / 1000000 : ℝ) * ((f6 w) * (cut91 w)) + (1242 / 15625 : ℝ) * ((f7 w) * (f13 w)))))))) + ((((((224829 / 1000000 : ℝ) * ((f7 w) * (f20 w)) + (144077 / 1000000 : ℝ) * ((f7 w) * (cut91 w))) + ((71613 / 500000 : ℝ) * ((f8 w) * (f14 w)) + ((40853 / 1000000 : ℝ) * ((f8 w) * (cut91 w)) + (39931 / 1000000 : ℝ) * ((f9 w) * (f20 w))))) + (((432 / 15625 : ℝ) * ((f9 w) * (cut88 w)) + (33563 / 62500 : ℝ) * ((f9 w) * (cut91 w))) + ((2593 / 10000 : ℝ) * ((f10 w) * (f20 w)) + ((86039 / 500000 : ℝ) * ((f11 w) * (cut91 w)) + (50741 / 500000 : ℝ) * ((f13 w) * ((-(cut45 w)))))))) + ((((5993 / 100000 : ℝ) * ((f14 w) * (f16 w)) + (24523 / 200000 : ℝ) * ((f14 w) * (f19 w))) + ((901 / 1000000 : ℝ) * ((f14 w) * (cut84 w)) + ((118351 / 250000 : ℝ) * ((f14 w) * (cut91 w)) + (17859 / 500000 : ℝ) * ((f16 w) * (f20 w))))) + (((3003 / 4000 : ℝ) * ((f16 w) * (cut91 w)) + ((6103 / 1000000 : ℝ) * ((f17 w) * (cut88 w)) + (14569 / 500000 : ℝ) * ((f18 w) * (f20 w)))) + ((3853 / 12500 : ℝ) * ((f18 w) * (cut91 w)) + ((194457 / 1000000 : ℝ) * ((f19 w) * ((-(cut45 w)))) + (57207 / 1000000 : ℝ) * ((f20 w) * ((-(cut45 w))))))))) + (((((13041 / 1000000 : ℝ) * ((f20 w) * (cut88 w)) + (104531 / 1000000 : ℝ) * ((f20 w) * (cut91 w))) + ((8309 / 1000000 : ℝ) * ((cut84 w) * (cut88 w)) + ((286729 / 1000000 : ℝ) * (((-(cut89 w))) * (cut91 w)) + (73 / 200000 : ℝ) * (((((3 * (w 0) + ((-8) * (w 1) + (-2) * (w 2))) + (w 3 + (5 * (w 4) + 2 * (w 5)))) + ((2 * (w 6) + (2 * (w 7) + (-3) * (w 8))) + (((-7) * (w 9) + (-4) * (w 10)) + (3 * (w 11) + 4 * (w 12)))))) ^ 2)))) + (((1267 / 1000000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + (-(w 2)))) + ((-(w 3)) + (w 4 + (-2) * (w 5)))) + ((w 6 + (w 8 + 2 * (w 9))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) + ((3 / 5000 : ℝ) * (((((w 0 + ((-5) * (w 1) + w 2)) + (2 * (w 3) + ((-(w 4)) + w 5))) + (((-2) * (w 6) + (6 * (w 7) + 3 * (w 8))) + ((-8) * (w 9) + (w 10 + 2 * (w 12)))))) ^ 2) + (3653 / 500000 : ℝ) * (((((w 0 + 3 * (w 1)) + ((-2) * (w 4) + (-2) * (w 7))) + (((-(w 8)) + 4 * (w 9)) + ((-(w 11)) + (-(w 12)))))) ^ 2))) + ((2563 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-(w 4)) + (-(w 7)))) + (((-(w 8)) + 3 * (w 9)) + ((-(w 11)) + (-(w 12)))))) ^ 2) + ((10379 / 1000000 : ℝ) * (((((4 * (w 1) + (-2) * (w 4)) + ((-(w 6)) + (-(w 8)))) + ((2 * (w 9) + w 10) + (w 11 + (-3) * (w 12))))) ^ 2) + (27 / 25000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 5) + w 6))) + ((2 * (w 7) + ((-(w 8)) + (-(w 9)))) + (w 10 + ((-(w 11)) + 2 * (w 12)))))) ^ 2))))) + ((((353 / 125000 : ℝ) * (((((2 * (w 0) + ((-(w 2)) + (-2) * (w 3))) + (w 4 + (w 5 + 2 * (w 6)))) + (((-(w 7)) + ((-3) * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + (3 * (w 11) + (-2) * (w 12)))))) ^ 2) + (3 / 125000 : ℝ) * (((((5 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-4) * (w 5) + w 6))) + ((3 * (w 7) + (6 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-8) * (w 11) + 3 * (w 12)))))) ^ 2)) + ((121 / 125000 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (2 * (w 2) + ((-3) * (w 5) + w 6))) + ((3 * (w 7) + (5 * (w 8) + (-2) * (w 9))) + (3 * (w 10) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) + ((2207 / 500000 : ℝ) * (((((w 0 + (-(w 1))) + (w 2 + ((-(w 5)) + w 7))) + ((2 * (w 8) + (-(w 9))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) + (139 / 200000 : ℝ) * (((((5 * (w 0) + (5 * (w 1) + (-3) * (w 2))) + ((-2) * (w 3) + (w 4 + (-2) * (w 5)))) + ((2 * (w 6) + ((-2) * (w 7) + (-(w 8)))) + ((8 * (w 9) + w 10) + ((-3) * (w 11) + (-4) * (w 12)))))) ^ 2)))) + (((7141 / 1000000 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + ((-(w 2)) + ((-(w 3)) + (-(w 5))))) + ((w 6 + (-(w 7))) + (3 * (w 9) + ((-(w 11)) + (-2) * (w 12)))))) ^ 2) + ((569 / 12800000 : ℝ) * (w 0 * w 0) + (161 / 1280000 : ℝ) * (w 0 * w 1))) + ((4253 / 32000000 : ℝ) * (w 0 * w 2) + ((4229 / 32000000 : ℝ) * (w 0 * w 3) + (3993 / 32000000 : ℝ) * (w 0 * w 4)))))))) + (((((((41 / 256000 : ℝ) * (w 0 * w 5) + (3897 / 32000000 : ℝ) * (w 0 * w 6)) + ((3801 / 32000000 : ℝ) * (w 0 * w 7) + ((2761 / 32000000 : ℝ) * (w 0 * w 8) + (3633 / 32000000 : ℝ) * (w 0 * w 9)))) + (((3293 / 32000000 : ℝ) * (w 0 * w 10) + (6109 / 32000000 : ℝ) * (w 0 * w 11)) + ((4053 / 32000000 : ℝ) * (w 0 * w 12) + ((657 / 12800000 : ℝ) * (w 1 * w 1) + (4601 / 32000000 : ℝ) * (w 1 * w 2))))) + ((((877 / 6400000 : ℝ) * (w 1 * w 3) + (3957 / 32000000 : ℝ) * (w 1 * w 4)) + ((813 / 6400000 : ℝ) * (w 1 * w 5) + ((3957 / 32000000 : ℝ) * (w 1 * w 6) + (4693 / 32000000 : ℝ) * (w 1 * w 7)))) + (((4997 / 32000000 : ℝ) * (w 1 * w 8) + ((3149 / 32000000 : ℝ) * (w 1 * w 9) + (4441 / 32000000 : ℝ) * (w 1 * w 10))) + ((3641 / 32000000 : ℝ) * (w 1 * w 11) + ((4849 / 32000000 : ℝ) * (w 1 * w 12) + (3869 / 64000000 : ℝ) * (w 2 * w 2)))))) + (((((801 / 6400000 : ℝ) * (w 2 * w 3) + (4217 / 32000000 : ℝ) * (w 2 * w 4)) + ((4101 / 32000000 : ℝ) * (w 2 * w 5) + ((837 / 6400000 : ℝ) * (w 2 * w 6) + (3833 / 32000000 : ℝ) * (w 2 * w 7)))) + (((29 / 256000 : ℝ) * (w 2 * w 8) + ((4913 / 32000000 : ℝ) * (w 2 * w 9) + (4093 / 32000000 : ℝ) * (w 2 * w 10))) + ((4413 / 32000000 : ℝ) * (w 2 * w 11) + ((3797 / 32000000 : ℝ) * (w 2 * w 12) + (4141 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((4257 / 32000000 : ℝ) * (w 3 * w 4) + (4013 / 32000000 : ℝ) * (w 3 * w 5)) + ((4161 / 32000000 : ℝ) * (w 3 * w 6) + ((4001 / 32000000 : ℝ) * (w 3 * w 7) + (4209 / 32000000 : ℝ) * (w 3 * w 8)))) + (((4601 / 32000000 : ℝ) * (w 3 * w 9) + ((173 / 1280000 : ℝ) * (w 3 * w 10) + (3877 / 32000000 : ℝ) * (w 3 * w 11))) + ((4029 / 32000000 : ℝ) * (w 3 * w 12) + ((4181 / 64000000 : ℝ) * (w 4 * w 4) + (4289 / 32000000 : ℝ) * (w 4 * w 5))))))) + ((((((817 / 6400000 : ℝ) * (w 4 * w 6) + (4341 / 32000000 : ℝ) * (w 4 * w 7)) + ((4069 / 32000000 : ℝ) * (w 4 * w 8) + ((149 / 1280000 : ℝ) * (w 4 * w 9) + (3993 / 32000000 : ℝ) * (w 4 * w 10)))) + (((4441 / 32000000 : ℝ) * (w 4 * w 11) + (4209 / 32000000 : ℝ) * (w 4 * w 12)) + ((713 / 12800000 : ℝ) * (w 5 * w 5) + ((4481 / 32000000 : ℝ) * (w 5 * w 6) + (4417 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((989 / 6400000 : ℝ) * (w 5 * w 8) + (4441 / 32000000 : ℝ) * (w 5 * w 9)) + ((4517 / 32000000 : ℝ) * (w 5 * w 10) + ((2981 / 32000000 : ℝ) * (w 5 * w 11) + (4253 / 32000000 : ℝ) * (w 5 * w 12)))) + (((4117 / 64000000 : ℝ) * (w 6 * w 6) + ((849 / 6400000 : ℝ) * (w 6 * w 7) + (769 / 6400000 : ℝ) * (w 6 * w 8))) + ((3789 / 32000000 : ℝ) * (w 6 * w 9) + ((3801 / 32000000 : ℝ) * (w 6 * w 10) + (4761 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((4113 / 32000000 : ℝ) * (w 6 * w 12) + (3541 / 64000000 : ℝ) * (w 7 * w 7)) + ((3237 / 32000000 : ℝ) * (w 7 * w 8) + ((4941 / 32000000 : ℝ) * (w 7 * w 9) + (3833 / 32000000 : ℝ) * (w 7 * w 10)))) + (((4857 / 32000000 : ℝ) * (w 7 * w 11) + ((3697 / 32000000 : ℝ) * (w 7 * w 12) + (2933 / 64000000 : ℝ) * (w 8 * w 8))) + ((197 / 1280000 : ℝ) * (w 8 * w 9) + ((3657 / 32000000 : ℝ) * (w 8 * w 10) + (5673 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((3393 / 32000000 : ℝ) * (w 8 * w 12) + (2309 / 64000000 : ℝ) * (w 9 * w 9)) + ((4177 / 32000000 : ℝ) * (w 9 * w 10) + ((829 / 6400000 : ℝ) * (w 9 * w 11) + (981 / 6400000 : ℝ) * (w 9 * w 12)))) + (((3933 / 64000000 : ℝ) * (w 10 * w 10) + ((197 / 1280000 : ℝ) * (w 10 * w 11) + (4053 / 32000000 : ℝ) * (w 10 * w 12))) + ((1949 / 64000000 : ℝ) * (w 11 * w 11) + ((4661 / 32000000 : ℝ) * (w 11 * w 12) + (3661 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h20)) (mul_nonneg (by norm_num) (mul_nonneg h0 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h30)) (mul_nonneg (by norm_num) (mul_nonneg h0 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h41)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (mul_nonneg (by norm_num) (mul_nonneg h3 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h5 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h37)) (mul_nonneg (by norm_num) (mul_nonneg h5 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h18 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h22)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h41)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h41)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h41)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h41)) (mul_nonneg (by norm_num) (mul_nonneg h29 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) square0))) (add_nonneg (add_nonneg square1 (add_nonneg square2 square3)) (add_nonneg square4 (add_nonneg square5 square6)))) (add_nonneg (add_nonneg (add_nonneg square7 square8) (add_nonneg square9 (add_nonneg square10 square11))) (add_nonneg (add_nonneg square12 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, take089_0, take089_1, take089_2, take089_3, take089_4, take089_5, take089_6, take089_7, take089_8, take089_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take089_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take089_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take089_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take089_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take089_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take089_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take089_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take089_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take089_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take089_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell089
end E128Session82f0.QFull
