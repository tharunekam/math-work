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

def take014_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take014_1 (w : W) : W := fun i => match i.val with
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
  | 10 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 9)))
  | 11 => 0
  | _ => 0

def take014_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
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
  | _ => 0

def take014_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take014_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take014_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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
  | _ => 0

def take014_6 (w : W) : W := fun i => match i.val with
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

def take014_7 (w : W) : W := fun i => match i.val with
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

def take014_8 (w : W) : W := fun i => match i.val with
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

def take014_9 (w : W) : W := fun i => match i.val with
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

def take014_10 (w : W) : W := fun i => match i.val with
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

def take014_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take014_12 (w : W) : W := fun i => match i.val with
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
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 11 => w 11
  | _ => w 12

def take014_13 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell014 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h40 : 0 ≤ cut16 w)
    (h41 : 0 ≤ cut17 w)
    (h42 : 0 ≤ (-(cut18 w)))
    (h43 : 0 ≤ (-(cut19 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap0 : ∀ i, 0 ≤ take014_0 w i ∧ take014_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take014_0 w) = mass w / 2 := by
    norm_num [mass, take014_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 9))) := by
    calc
      0 ≤ cut15 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi1 : 0 ≤ w 10 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 9)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap1 : ∀ i, 0 ≤ take014_1 w i ∧ take014_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take014_1 w) = mass w / 2 := by
    norm_num [mass, take014_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * ((-(cut1 w))) + (1 / 2 : ℝ) * (cut13 w)) + ((1 / 2 : ℝ) * (cut17 w) + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi2 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap2 : ∀ i, 0 ≤ take014_2 w i ∧ take014_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take014_2 w) = mass w / 2 := by
    norm_num [mass, take014_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap3 : ∀ i, 0 ≤ take014_3 w i ∧ take014_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take014_3 w) = mass w / 2 := by
    norm_num [mass, take014_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap4 : ∀ i, 0 ≤ take014_4 w i ∧ take014_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take014_4 w) = mass w / 2 := by
    norm_num [mass, take014_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi5 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f19 w + ((-(cut1 w)) + (-(cut19 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap5 : ∀ i, 0 ≤ take014_5 w i ∧ take014_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take014_5 w) = mass w / 2 := by
    norm_num [mass, take014_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap6 : ∀ i, 0 ≤ take014_6 w i ∧ take014_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take014_6 w) = mass w / 2 := by
    norm_num [mass, take014_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi7 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap7 : ∀ i, 0 ≤ take014_7 w i ∧ take014_7 w i ≤ w i := by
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
  have mass7 : mass (take014_7 w) = mass w / 2 := by
    norm_num [mass, take014_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap8 : ∀ i, 0 ≤ take014_8 w i ∧ take014_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take014_8 w) = mass w / 2 := by
    norm_num [mass, take014_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f1 w) + f2 w) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f18 w) + f19 w) + ((1 / 2 : ℝ) * ((-(cut1 w))) + (cut13 w + (1 / 2 : ℝ) * ((-(cut19 w))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap9 : ∀ i, 0 ≤ take014_9 w i ∧ take014_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take014_9 w) = mass w / 2 := by
    norm_num [mass, take014_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f19 w))) + (((1 / 2 : ℝ) * ((-(cut1 w))) + (1 / 2 : ℝ) * (cut13 w)) + ((1 / 2 : ℝ) * (cut17 w) + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap10 : ∀ i, 0 ≤ take014_10 w i ∧ take014_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take014_10 w) = mass w / 2 := by
    norm_num [mass, take014_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi11 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((-(cut1 w)) + cut13 w) + (cut15 w + w 4)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap11 : ∀ i, 0 ≤ take014_11 w i ∧ take014_11 w i ≤ w i := by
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
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take014_11 w) = mass w / 2 := by
    norm_num [mass, take014_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi12 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut15 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap12 : ∀ i, 0 ≤ take014_12 w i ∧ take014_12 w i ≤ w i := by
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
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take014_12 w) = mass w / 2 := by
    norm_num [mass, take014_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have hi13 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f10 w)) + (f19 w + ((-(cut1 w)) + cut13 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19] ; ring
  have cap13 : ∀ i, 0 ≤ take014_13 w i ∧ take014_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take014_13 w) = mass w / 2 := by
    norm_num [mass, take014_13] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((101 / 1000 : ℝ) * (energy (take014_0 w)) + ((141 / 1000 : ℝ) * (energy (take014_1 w)) + (2 / 25 : ℝ) * (energy (take014_2 w)))) + (((19 / 200 : ℝ) * (energy (take014_3 w)) + (29 / 500 : ℝ) * (energy (take014_4 w))) + ((7 / 250 : ℝ) * (energy (take014_5 w)) + (7 / 500 : ℝ) * (energy (take014_6 w))))) + (((29 / 200 : ℝ) * (energy (take014_7 w)) + ((3 / 1000 : ℝ) * (energy (take014_8 w)) + (131 / 1000 : ℝ) * (energy (take014_9 w)))) + (((17 / 125 : ℝ) * (energy (take014_10 w)) + (1 / 250 : ℝ) * (energy (take014_11 w))) + ((29 / 1000 : ℝ) * (energy (take014_12 w)) + (7 / 200 : ℝ) * (energy (take014_13 w)))))) := by
    calc
      0 ≤ ((((((((79 / 1000 : ℝ) * ((w 0) * (f4 w)) + (3 / 125 : ℝ) * ((w 1) * (f2 w))) + ((18 / 125 : ℝ) * ((w 2) * (f2 w)) + ((17 / 1000 : ℝ) * ((w 2) * (cut14 w)) + (101 / 1000 : ℝ) * ((w 2) * ((-(cut19 w))))))) + (((53 / 1000 : ℝ) * ((w 5) * (cut13 w)) + (49 / 500 : ℝ) * ((w 6) * (f10 w))) + ((2 / 125 : ℝ) * ((w 10) * (f14 w)) + ((23 / 1000 : ℝ) * ((w 11) * (cut14 w)) + (31 / 250 : ℝ) * ((f0 w) * (f2 w)))))) + ((((629 / 1000 : ℝ) * ((f0 w) * (f19 w)) + (3 / 50 : ℝ) * ((f0 w) * (f20 w))) + ((13 / 250 : ℝ) * ((f0 w) * (cut0 w)) + ((3 / 500 : ℝ) * ((f1 w) * (f1 w)) + (69 / 1000 : ℝ) * ((f1 w) * (f7 w))))) + (((59 / 200 : ℝ) * ((f1 w) * (f17 w)) + (21 / 1000 : ℝ) * ((f1 w) * (f20 w))) + ((187 / 1000 : ℝ) * ((f1 w) * (cut0 w)) + ((113 / 1000 : ℝ) * ((f1 w) * (cut17 w)) + (231 / 1000 : ℝ) * ((f2 w) * (f2 w))))))) + (((((23 / 500 : ℝ) * ((f2 w) * (f5 w)) + (287 / 1000 : ℝ) * ((f2 w) * (f18 w))) + ((31 / 1000 : ℝ) * ((f2 w) * ((-(cut1 w)))) + ((81 / 200 : ℝ) * ((f2 w) * ((-(cut12 w)))) + (18 / 125 : ℝ) * ((f2 w) * (cut13 w))))) + (((19 / 1000 : ℝ) * ((f2 w) * (cut14 w)) + (207 / 500 : ℝ) * ((f2 w) * (cut17 w))) + ((37 / 500 : ℝ) * ((f3 w) * (cut13 w)) + ((3 / 125 : ℝ) * ((f3 w) * (cut14 w)) + (79 / 1000 : ℝ) * ((f4 w) * (f9 w)))))) + ((((531 / 1000 : ℝ) * ((f4 w) * (f17 w)) + (69 / 100 : ℝ) * ((f4 w) * (f19 w))) + ((269 / 500 : ℝ) * ((f4 w) * (cut14 w)) + ((143 / 1000 : ℝ) * ((f5 w) * (f10 w)) + (81 / 1000 : ℝ) * ((f5 w) * (f16 w))))) + (((2 / 125 : ℝ) * ((f5 w) * (f17 w)) + ((19 / 250 : ℝ) * ((f5 w) * ((-(cut1 w)))) + (57 / 250 : ℝ) * ((f5 w) * (cut13 w)))) + ((2 / 125 : ℝ) * ((f5 w) * (cut14 w)) + ((23 / 200 : ℝ) * ((f5 w) * ((-(cut19 w)))) + (113 / 1000 : ℝ) * ((f6 w) * (f10 w)))))))) + ((((((167 / 1000 : ℝ) * ((f6 w) * (f19 w)) + (131 / 1000 : ℝ) * ((f8 w) * (f16 w))) + ((41 / 125 : ℝ) * ((f8 w) * (f19 w)) + ((3 / 200 : ℝ) * ((f8 w) * (cut13 w)) + (11 / 100 : ℝ) * ((f8 w) * (cut14 w))))) + (((8 / 125 : ℝ) * ((f9 w) * (f10 w)) + (23 / 200 : ℝ) * ((f10 w) * ((-(cut1 w))))) + ((507 / 1000 : ℝ) * ((f10 w) * ((-(cut12 w)))) + ((263 / 1000 : ℝ) * ((f10 w) * (cut13 w)) + (77 / 500 : ℝ) * ((f10 w) * (cut14 w)))))) + ((((187 / 1000 : ℝ) * ((f10 w) * (cut15 w)) + (17 / 1000 : ℝ) * ((f10 w) * (cut16 w))) + ((51 / 1000 : ℝ) * ((f10 w) * ((-(cut18 w)))) + ((151 / 1000 : ℝ) * ((f13 w) * (cut17 w)) + (91 / 1000 : ℝ) * ((f14 w) * (f19 w))))) + (((81 / 1000 : ℝ) * ((f14 w) * (cut0 w)) + ((13 / 1000 : ℝ) * ((f14 w) * ((-(cut19 w)))) + (31 / 500 : ℝ) * ((f15 w) * (f17 w)))) + ((97 / 1000 : ℝ) * ((f15 w) * (f18 w)) + ((53 / 1000 : ℝ) * ((f15 w) * (cut14 w)) + (19 / 500 : ℝ) * ((f15 w) * ((-(cut19 w))))))))) + (((((179 / 1000 : ℝ) * ((f16 w) * (f19 w)) + (1 / 5 : ℝ) * ((f17 w) * (cut0 w))) + ((23 / 200 : ℝ) * ((f19 w) * (cut0 w)) + ((119 / 500 : ℝ) * ((f19 w) * (cut17 w)) + (9 / 125 : ℝ) * ((cut0 w) * (cut17 w))))) + (((23 / 200 : ℝ) * (((-(cut1 w))) * ((-(cut1 w)))) + (207 / 1000 : ℝ) * (((-(cut1 w))) * (cut14 w))) + ((27 / 1000 : ℝ) * (((-(cut12 w))) * (cut13 w)) + ((13 / 1000 : ℝ) * (((-(cut12 w))) * ((-(cut19 w)))) + (91 / 500 : ℝ) * ((cut13 w) * (cut17 w)))))) + ((((147 / 1000 : ℝ) * ((cut14 w) * (cut14 w)) + (9 / 500 : ℝ) * ((cut15 w) * ((-(cut19 w))))) + ((13 / 500 : ℝ) * (((-(cut18 w))) * ((-(cut19 w)))) + ((13 / 12800 : ℝ) * (w 0 * w 0) + (13 / 6400 : ℝ) * (w 0 * w 1)))) + (((53 / 32000 : ℝ) * (w 0 * w 2) + ((49 / 32000 : ℝ) * (w 0 * w 3) + (89 / 32000 : ℝ) * (w 0 * w 4))) + ((57 / 32000 : ℝ) * (w 0 * w 5) + ((29 / 32000 : ℝ) * (w 0 * w 6) + (69 / 32000 : ℝ) * (w 0 * w 7)))))))) + (((((((61 / 32000 : ℝ) * (w 0 * w 8) + (37 / 32000 : ℝ) * (w 0 * w 9)) + ((77 / 32000 : ℝ) * (w 0 * w 10) + ((57 / 32000 : ℝ) * (w 0 * w 11) + (61 / 32000 : ℝ) * (w 0 * w 12)))) + (((13 / 12800 : ℝ) * (w 1 * w 1) + (53 / 32000 : ℝ) * (w 1 * w 2)) + ((113 / 32000 : ℝ) * (w 1 * w 3) + ((89 / 32000 : ℝ) * (w 1 * w 4) + (1 / 1280 : ℝ) * (w 1 * w 5))))) + ((((29 / 32000 : ℝ) * (w 1 * w 6) + (37 / 32000 : ℝ) * (w 1 * w 7)) + ((61 / 32000 : ℝ) * (w 1 * w 8) + ((37 / 32000 : ℝ) * (w 1 * w 9) + (109 / 32000 : ℝ) * (w 1 * w 10)))) + (((57 / 32000 : ℝ) * (w 1 * w 11) + (1 / 256 : ℝ) * (w 1 * w 12)) + ((41 / 64000 : ℝ) * (w 2 * w 2) + ((101 / 32000 : ℝ) * (w 2 * w 3) + (77 / 32000 : ℝ) * (w 2 * w 4)))))) + (((((9 / 6400 : ℝ) * (w 2 * w 5) + (49 / 32000 : ℝ) * (w 2 * w 6)) + ((57 / 32000 : ℝ) * (w 2 * w 7) + ((49 / 32000 : ℝ) * (w 2 * w 8) + (57 / 32000 : ℝ) * (w 2 * w 9)))) + (((97 / 32000 : ℝ) * (w 2 * w 10) + (77 / 32000 : ℝ) * (w 2 * w 11)) + ((81 / 32000 : ℝ) * (w 2 * w 12) + ((97 / 64000 : ℝ) * (w 3 * w 3) + (41 / 32000 : ℝ) * (w 3 * w 4))))) + ((((41 / 32000 : ℝ) * (w 3 * w 5) + (13 / 32000 : ℝ) * (w 3 * w 6)) + ((53 / 32000 : ℝ) * (w 3 * w 7) + ((13 / 32000 : ℝ) * (w 3 * w 8) + (117 / 32000 : ℝ) * (w 3 * w 9)))) + (((61 / 32000 : ℝ) * (w 3 * w 10) + ((41 / 32000 : ℝ) * (w 3 * w 11) + (77 / 32000 : ℝ) * (w 3 * w 12))) + ((49 / 64000 : ℝ) * (w 4 * w 4) + ((49 / 32000 : ℝ) * (w 4 * w 5) + (53 / 32000 : ℝ) * (w 4 * w 6))))))) + ((((((29 / 32000 : ℝ) * (w 4 * w 7) + (17 / 6400 : ℝ) * (w 4 * w 8)) + ((93 / 32000 : ℝ) * (w 4 * w 9) + ((37 / 32000 : ℝ) * (w 4 * w 10) + (81 / 32000 : ℝ) * (w 4 * w 11)))) + (((53 / 32000 : ℝ) * (w 4 * w 12) + (113 / 64000 : ℝ) * (w 5 * w 5)) + ((17 / 6400 : ℝ) * (w 5 * w 6) + ((93 / 32000 : ℝ) * (w 5 * w 7) + (53 / 32000 : ℝ) * (w 5 * w 8))))) + ((((29 / 32000 : ℝ) * (w 5 * w 9) + (69 / 32000 : ℝ) * (w 5 * w 10)) + ((49 / 32000 : ℝ) * (w 5 * w 11) + ((21 / 32000 : ℝ) * (w 5 * w 12) + (121 / 64000 : ℝ) * (w 6 * w 6)))) + (((97 / 32000 : ℝ) * (w 6 * w 7) + ((89 / 32000 : ℝ) * (w 6 * w 8) + (33 / 32000 : ℝ) * (w 6 * w 9))) + ((41 / 32000 : ℝ) * (w 6 * w 10) + ((53 / 32000 : ℝ) * (w 6 * w 11) + (1 / 1280 : ℝ) * (w 6 * w 12)))))) + (((((73 / 64000 : ℝ) * (w 7 * w 7) + (97 / 32000 : ℝ) * (w 7 * w 8)) + ((73 / 32000 : ℝ) * (w 7 * w 9) + ((49 / 32000 : ℝ) * (w 7 * w 10) + (61 / 32000 : ℝ) * (w 7 * w 11)))) + (((33 / 32000 : ℝ) * (w 7 * w 12) + (57 / 64000 : ℝ) * (w 8 * w 8)) + ((13 / 6400 : ℝ) * (w 8 * w 9) + ((41 / 32000 : ℝ) * (w 8 * w 10) + (53 / 32000 : ℝ) * (w 8 * w 11))))) + ((((1 / 1280 : ℝ) * (w 8 * w 12) + (73 / 64000 : ℝ) * (w 9 * w 9)) + ((49 / 32000 : ℝ) * (w 9 * w 10) + ((61 / 32000 : ℝ) * (w 9 * w 11) + (33 / 32000 : ℝ) * (w 9 * w 12)))) + (((89 / 64000 : ℝ) * (w 10 * w 10) + ((37 / 32000 : ℝ) * (w 10 * w 11) + (73 / 32000 : ℝ) * (w 10 * w 12))) + ((49 / 64000 : ℝ) * (w 11 * w 11) + ((17 / 6400 : ℝ) * (w 11 * w 12) + (57 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h17)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h38)) (mul_nonneg (by norm_num) (mul_nonneg h2 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h37)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h38)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h14)) (mul_nonneg (by norm_num) (mul_nonneg h14 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h38)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h41)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (mul_nonneg (by norm_num) (mul_nonneg h28 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h38)) (mul_nonneg (by norm_num) (mul_nonneg h28 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h34 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h43)) (mul_nonneg (by norm_num) (mul_nonneg h37 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (mul_nonneg (by norm_num) (mul_nonneg h39 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, cut16, cut17, cut18, cut19, take014_0, take014_1, take014_2, take014_3, take014_4, take014_5, take014_6, take014_7, take014_8, take014_9, take014_10, take014_11, take014_12, take014_13] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take014_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take014_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take014_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take014_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take014_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take014_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take014_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take014_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take014_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take014_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take014_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take014_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take014_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take014_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13]
#print axioms cell014
end E128Session82f0.QFull
