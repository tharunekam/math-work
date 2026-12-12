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

def take013_0 (w : W) : W := fun i => match i.val with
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

def take013_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))

def take013_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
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
  | _ => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))

def take013_3 (w : W) : W := fun i => match i.val with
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
  | 11 => w 11
  | _ => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take013_4 (w : W) : W := fun i => match i.val with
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

def take013_5 (w : W) : W := fun i => match i.val with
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

def take013_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take013_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take013_8 (w : W) : W := fun i => match i.val with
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

def take013_9 (w : W) : W := fun i => match i.val with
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

def take013_10 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
  | 1 => 0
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
  | _ => w 12

theorem cell013 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ cut14 w)
    (h39 : 0 ≤ cut15 w)
    (_h40 : 0 ≤ cut16 w)
    (h41 : 0 ≤ cut17 w)
    (h42 : 0 ≤ (-(cut18 w)))
    (h43 : 0 ≤ cut19 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ (((f2 w + (1 / 3 : ℝ) * (f8 w)) + ((1 / 3 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f19 w) + (1 / 6 : ℝ) * (f20 w)))) + (((1 / 2 : ℝ) * ((-(cut1 w))) + (1 / 3 : ℝ) * (cut13 w)) + ((1 / 3 : ℝ) * (cut17 w) + ((1 / 3 : ℝ) * (cut19 w) + (1 / 48 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap0 : ∀ i, 0 ≤ take013_0 w i ∧ take013_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take013_0 w) = mass w / 2 := by
    norm_num [mass, take013_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ cut19 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap1 : ∀ i, 0 ≤ take013_1 w i ∧ take013_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take013_1 w) = mass w / 2 := by
    norm_num [mass, take013_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut19 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap2 : ∀ i, 0 ≤ take013_2 w i ∧ take013_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take013_2 w) = mass w / 2 := by
    norm_num [mass, take013_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap3 : ∀ i, 0 ≤ take013_3 w i ∧ take013_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take013_3 w) = mass w / 2 := by
    norm_num [mass, take013_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + 2 * (f19 w))) + ((cut0 w + (-(cut1 w))) + (cut14 w + cut15 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap4 : ∀ i, 0 ≤ take013_4 w i ∧ take013_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take013_4 w) = mass w / 2 := by
    norm_num [mass, take013_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap5 : ∀ i, 0 ≤ take013_5 w i ∧ take013_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take013_5 w) = mass w / 2 := by
    norm_num [mass, take013_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi6 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap6 : ∀ i, 0 ≤ take013_6 w i ∧ take013_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take013_6 w) = mass w / 2 := by
    norm_num [mass, take013_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * (f18 w))) + ((1 / 2 : ℝ) * (f19 w) + ((1 / 2 : ℝ) * (cut13 w) + (1 / 2 : ℝ) * (w 7)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi7 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap7 : ∀ i, 0 ≤ take013_7 w i ∧ take013_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take013_7 w) = mass w / 2 := by
    norm_num [mass, take013_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap8 : ∀ i, 0 ≤ take013_8 w i ∧ take013_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take013_8 w) = mass w / 2 := by
    norm_num [mass, take013_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi9 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((f2 w + (1 / 3 : ℝ) * (f8 w)) + ((1 / 3 : ℝ) * (f10 w) + ((1 / 2 : ℝ) * (f19 w) + (1 / 6 : ℝ) * (f20 w)))) + (((1 / 2 : ℝ) * ((-(cut1 w))) + (1 / 3 : ℝ) * (cut13 w)) + ((1 / 3 : ℝ) * (cut17 w) + ((1 / 3 : ℝ) * (cut19 w) + (1 / 48 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap9 : ∀ i, 0 ≤ take013_9 w i ∧ take013_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take013_9 w) = mass w / 2 := by
    norm_num [mass, take013_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f17 w)) + (f19 w + (cut0 w + cut14 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi10 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut19 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap10 : ∀ i, 0 ≤ take013_10 w i ∧ take013_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take013_10 w) = mass w / 2 := by
    norm_num [mass, take013_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((663 / 5000 : ℝ) * (energy (take013_0 w)) + (32 / 625 : ℝ) * (energy (take013_1 w))) + ((1477 / 10000 : ℝ) * (energy (take013_2 w)) + ((113 / 2500 : ℝ) * (energy (take013_3 w)) + (887 / 10000 : ℝ) * (energy (take013_4 w))))) + (((589 / 10000 : ℝ) * (energy (take013_5 w)) + ((157 / 1000 : ℝ) * (energy (take013_6 w)) + (101 / 1250 : ℝ) * (energy (take013_7 w)))) + ((341 / 5000 : ℝ) * (energy (take013_8 w)) + ((11 / 200 : ℝ) * (energy (take013_9 w)) + (1147 / 10000 : ℝ) * (energy (take013_10 w)))))) := by
    calc
      0 ≤ ((((((((209 / 10000 : ℝ) * ((w 1) * (f10 w)) + (161 / 500 : ℝ) * ((w 2) * (f2 w))) + ((109 / 10000 : ℝ) * ((w 2) * (f10 w)) + ((377 / 10000 : ℝ) * ((w 4) * (f19 w)) + (477 / 10000 : ℝ) * ((w 10) * (f10 w))))) + (((63 / 5000 : ℝ) * ((w 11) * (f10 w)) + (4097 / 10000 : ℝ) * ((f0 w) * (f2 w))) + ((123 / 2000 : ℝ) * ((f0 w) * (f17 w)) + ((2117 / 10000 : ℝ) * ((f0 w) * (f19 w)) + (289 / 10000 : ℝ) * ((f0 w) * (f20 w)))))) + ((((3583 / 10000 : ℝ) * ((f0 w) * (cut14 w)) + (717 / 10000 : ℝ) * ((f1 w) * (f7 w))) + ((187 / 10000 : ℝ) * ((f1 w) * (f14 w)) + ((191 / 625 : ℝ) * ((f1 w) * (f17 w)) + (39 / 500 : ℝ) * ((f1 w) * (cut17 w))))) + (((281 / 2000 : ℝ) * ((f2 w) * (f2 w)) + (1817 / 10000 : ℝ) * ((f2 w) * (f4 w))) + ((421 / 2500 : ℝ) * ((f2 w) * (f5 w)) + ((783 / 10000 : ℝ) * ((f2 w) * (f8 w)) + (131 / 10000 : ℝ) * ((f2 w) * (f15 w))))))) + (((((119 / 1250 : ℝ) * ((f2 w) * ((-(cut12 w)))) + (789 / 5000 : ℝ) * ((f2 w) * (cut14 w))) + ((509 / 1250 : ℝ) * ((f2 w) * (cut17 w)) + ((83 / 1000 : ℝ) * ((f2 w) * (cut19 w)) + (299 / 10000 : ℝ) * ((f4 w) * (f16 w))))) + (((5751 / 10000 : ℝ) * ((f4 w) * (f17 w)) + (2221 / 5000 : ℝ) * ((f4 w) * (f19 w))) + ((247 / 10000 : ℝ) * ((f4 w) * (f20 w)) + ((3571 / 10000 : ℝ) * ((f4 w) * (cut0 w)) + (997 / 10000 : ℝ) * ((f4 w) * (cut13 w)))))) + ((((2287 / 5000 : ℝ) * ((f4 w) * (cut14 w)) + (159 / 1250 : ℝ) * ((f5 w) * (f10 w))) + ((39 / 500 : ℝ) * ((f5 w) * (f16 w)) + ((123 / 2000 : ℝ) * ((f5 w) * (f19 w)) + (39 / 500 : ℝ) * ((f6 w) * (cut13 w))))) + (((493 / 10000 : ℝ) * ((f7 w) * (f10 w)) + ((1047 / 10000 : ℝ) * ((f7 w) * (cut0 w)) + (113 / 5000 : ℝ) * ((f7 w) * (cut14 w)))) + ((3977 / 10000 : ℝ) * ((f7 w) * (cut17 w)) + ((82 / 625 : ℝ) * ((f8 w) * (f16 w)) + (121 / 1000 : ℝ) * ((f8 w) * ((-(cut1 w)))))))))) + ((((((643 / 10000 : ℝ) * ((f8 w) * (cut13 w)) + (1941 / 10000 : ℝ) * ((f9 w) * (f9 w))) + ((407 / 5000 : ℝ) * ((f9 w) * (cut15 w)) + ((493 / 10000 : ℝ) * ((f9 w) * (cut17 w)) + (198 / 625 : ℝ) * ((f10 w) * (cut0 w))))) + (((427 / 10000 : ℝ) * ((f10 w) * ((-(cut1 w)))) + (1997 / 5000 : ℝ) * ((f10 w) * ((-(cut18 w))))) + ((2809 / 10000 : ℝ) * ((f10 w) * (cut19 w)) + ((29 / 1250 : ℝ) * ((f13 w) * (cut14 w)) + (123 / 2000 : ℝ) * ((f14 w) * (f19 w)))))) + ((((3709 / 10000 : ℝ) * ((f14 w) * (cut0 w)) + (39 / 500 : ℝ) * ((f14 w) * (cut19 w))) + ((169 / 2500 : ℝ) * ((f15 w) * (f16 w)) + ((39 / 500 : ℝ) * ((f15 w) * (f18 w)) + (139 / 1000 : ℝ) * ((f15 w) * (f19 w))))) + (((63 / 625 : ℝ) * ((f15 w) * (cut14 w)) + ((1251 / 10000 : ℝ) * ((f17 w) * ((-(cut12 w)))) + (1749 / 10000 : ℝ) * ((f17 w) * (cut14 w)))) + ((2031 / 10000 : ℝ) * ((f17 w) * (cut15 w)) + ((113 / 5000 : ℝ) * ((f18 w) * (cut14 w)) + (1 / 250 : ℝ) * ((f19 w) * (cut15 w))))))) + (((((577 / 2500 : ℝ) * ((f19 w) * (cut17 w)) + (261 / 2000 : ℝ) * ((f19 w) * (cut19 w))) + ((47 / 1000 : ℝ) * ((f20 w) * ((-(cut12 w)))) + ((11 / 5000 : ℝ) * ((f20 w) * (cut17 w)) + (39 / 500 : ℝ) * ((f20 w) * ((-(cut18 w))))))) + (((2091 / 10000 : ℝ) * ((cut0 w) * (cut15 w)) + (151 / 2000 : ℝ) * ((cut0 w) * (cut17 w))) + ((791 / 5000 : ℝ) * ((cut0 w) * ((-(cut18 w)))) + ((159 / 5000 : ℝ) * (((-(cut1 w))) * ((-(cut1 w)))) + (399 / 10000 : ℝ) * ((cut13 w) * (cut13 w)))))) + ((((381 / 2000 : ℝ) * ((cut13 w) * (cut14 w)) + (149 / 2000 : ℝ) * ((cut14 w) * (cut14 w))) + ((89 / 1000 : ℝ) * ((cut14 w) * (cut17 w)) + ((439 / 5000 : ℝ) * ((cut14 w) * (cut19 w)) + (513 / 640000 : ℝ) * (w 0 * w 0)))) + (((509 / 320000 : ℝ) * (w 0 * w 1) + ((493 / 320000 : ℝ) * (w 0 * w 2) + (561 / 320000 : ℝ) * (w 0 * w 3))) + ((21 / 12800 : ℝ) * (w 0 * w 4) + ((573 / 320000 : ℝ) * (w 0 * w 5) + (569 / 320000 : ℝ) * (w 0 * w 6)))))))) + (((((((101 / 64000 : ℝ) * (w 0 * w 7) + (113 / 64000 : ℝ) * (w 0 * w 8)) + ((469 / 320000 : ℝ) * (w 0 * w 9) + ((517 / 320000 : ℝ) * (w 0 * w 10) + (529 / 320000 : ℝ) * (w 0 * w 11)))) + (((513 / 320000 : ℝ) * (w 0 * w 12) + (101 / 128000 : ℝ) * (w 1 * w 1)) + ((489 / 320000 : ℝ) * (w 1 * w 2) + ((493 / 320000 : ℝ) * (w 1 * w 3) + (489 / 320000 : ℝ) * (w 1 * w 4))))) + ((((569 / 320000 : ℝ) * (w 1 * w 5) + (113 / 64000 : ℝ) * (w 1 * w 6)) + ((469 / 320000 : ℝ) * (w 1 * w 7) + ((561 / 320000 : ℝ) * (w 1 * w 8) + (93 / 64000 : ℝ) * (w 1 * w 9)))) + (((513 / 320000 : ℝ) * (w 1 * w 10) + ((21 / 12800 : ℝ) * (w 1 * w 11) + (573 / 320000 : ℝ) * (w 1 * w 12))) + ((537 / 640000 : ℝ) * (w 2 * w 2) + ((541 / 320000 : ℝ) * (w 2 * w 3) + (537 / 320000 : ℝ) * (w 2 * w 4)))))) + (((((489 / 320000 : ℝ) * (w 2 * w 5) + (517 / 320000 : ℝ) * (w 2 * w 6)) + ((517 / 320000 : ℝ) * (w 2 * w 7) + ((513 / 320000 : ℝ) * (w 2 * w 8) + (109 / 64000 : ℝ) * (w 2 * w 9)))) + (((529 / 320000 : ℝ) * (w 2 * w 10) + (541 / 320000 : ℝ) * (w 2 * w 11)) + ((557 / 320000 : ℝ) * (w 2 * w 12) + ((481 / 640000 : ℝ) * (w 3 * w 3) + (509 / 320000 : ℝ) * (w 3 * w 4))))) + ((((461 / 320000 : ℝ) * (w 3 * w 5) + (553 / 320000 : ℝ) * (w 3 * w 6)) + ((553 / 320000 : ℝ) * (w 3 * w 7) + ((549 / 320000 : ℝ) * (w 3 * w 8) + (549 / 320000 : ℝ) * (w 3 * w 9)))) + (((501 / 320000 : ℝ) * (w 3 * w 10) + ((577 / 320000 : ℝ) * (w 3 * w 11) + (529 / 320000 : ℝ) * (w 3 * w 12))) + ((473 / 640000 : ℝ) * (w 4 * w 4) + ((521 / 320000 : ℝ) * (w 4 * w 5) + (549 / 320000 : ℝ) * (w 4 * w 6))))))) + ((((((517 / 320000 : ℝ) * (w 4 * w 7) + (577 / 320000 : ℝ) * (w 4 * w 8)) + ((109 / 64000 : ℝ) * (w 4 * w 9) + ((529 / 320000 : ℝ) * (w 4 * w 10) + (541 / 320000 : ℝ) * (w 4 * w 11)))) + (((21 / 12800 : ℝ) * (w 4 * w 12) + (101 / 128000 : ℝ) * (w 5 * w 5)) + ((533 / 320000 : ℝ) * (w 5 * w 6) + ((501 / 320000 : ℝ) * (w 5 * w 7) + (529 / 320000 : ℝ) * (w 5 * w 8))))) + ((((497 / 320000 : ℝ) * (w 5 * w 9) + (513 / 320000 : ℝ) * (w 5 * w 10)) + ((557 / 320000 : ℝ) * (w 5 * w 11) + ((509 / 320000 : ℝ) * (w 5 * w 12) + (497 / 640000 : ℝ) * (w 6 * w 6)))) + (((529 / 320000 : ℝ) * (w 6 * w 7) + ((21 / 12800 : ℝ) * (w 6 * w 8) + (21 / 12800 : ℝ) * (w 6 * w 9))) + ((509 / 320000 : ℝ) * (w 6 * w 10) + ((521 / 320000 : ℝ) * (w 6 * w 11) + (473 / 320000 : ℝ) * (w 6 * w 12)))))) + (((((561 / 640000 : ℝ) * (w 7 * w 7) + (21 / 12800 : ℝ) * (w 7 * w 8)) + ((557 / 320000 : ℝ) * (w 7 * w 9) + ((573 / 320000 : ℝ) * (w 7 * w 10) + (521 / 320000 : ℝ) * (w 7 * w 11)))) + (((537 / 320000 : ℝ) * (w 7 * w 12) + (553 / 640000 : ℝ) * (w 8 * w 8)) + ((489 / 320000 : ℝ) * (w 8 * w 9) + ((101 / 64000 : ℝ) * (w 8 * w 10) + (517 / 320000 : ℝ) * (w 8 * w 11))))) + ((((501 / 320000 : ℝ) * (w 8 * w 12) + (553 / 640000 : ℝ) * (w 9 * w 9)) + ((101 / 64000 : ℝ) * (w 9 * w 10) + ((517 / 320000 : ℝ) * (w 9 * w 11) + (597 / 320000 : ℝ) * (w 9 * w 12)))) + (((117 / 128000 : ℝ) * (w 10 * w 10) + ((533 / 320000 : ℝ) * (w 10 * w 11) + (517 / 320000 : ℝ) * (w 10 * w 12))) + ((481 / 640000 : ℝ) * (w 11 * w 11) + ((93 / 64000 : ℝ) * (w 11 * w 12) + (513 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h23)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h17 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (mul_nonneg (by norm_num) (mul_nonneg h18 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (mul_nonneg (by norm_num) (mul_nonneg h20 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h29)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (mul_nonneg (by norm_num) (mul_nonneg h22 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h38)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h39)) (mul_nonneg (by norm_num) (mul_nonneg h34 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h37 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h38 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h43)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, take013_0, take013_1, take013_2, take013_3, take013_4, take013_5, take013_6, take013_7, take013_8, take013_9, take013_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take013_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take013_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take013_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take013_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take013_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take013_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take013_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take013_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take013_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take013_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take013_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell013
end E128Session82f0.QFull
