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

def take027_0 (w : W) : W := fun i => match i.val with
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

def take027_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take027_2 (w : W) : W := fun i => match i.val with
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

def take027_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take027_4 (w : W) : W := fun i => match i.val with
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

def take027_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take027_6 (w : W) : W := fun i => match i.val with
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

def take027_7 (w : W) : W := fun i => match i.val with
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

def take027_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take027_9 (w : W) : W := fun i => match i.val with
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

def take027_10 (w : W) : W := fun i => match i.val with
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

def take027_11 (w : W) : W := fun i => match i.val with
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

def take027_12 (w : W) : W := fun i => match i.val with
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

def take027_13 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take027_14 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take027_15 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell027 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ (-(cut23 w)))
    (h43 : 0 ≤ (-(cut25 w)))
    (h44 : 0 ≤ (-(cut26 w)))
    (h45 : 0 ≤ (-(cut27 w)))
    (h46 : 0 ≤ (-(cut28 w)))
    (h47 : 0 ≤ (-(cut29 w))) : Good w := by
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
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f19 w + ((-(cut26 w)) + (-(cut29 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap0 : ∀ i, 0 ≤ take027_0 w i ∧ take027_0 w i ≤ w i := by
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
  have mass0 : mass (take027_0 w) = mass w / 2 := by
    norm_num [mass, take027_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f17 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap1 : ∀ i, 0 ≤ take027_1 w i ∧ take027_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take027_1 w) = mass w / 2 := by
    norm_num [mass, take027_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f6 w)) + ((1 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * (f18 w))) + (((1 / 3 : ℝ) * ((-(cut1 w))) + (2 / 3 : ℝ) * (cut13 w)) + ((2 / 3 : ℝ) * (w 10) + (1 / 24 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi2 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut29 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap2 : ∀ i, 0 ≤ take027_2 w i ∧ take027_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take027_2 w) = mass w / 2 := by
    norm_num [mass, take027_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap3 : ∀ i, 0 ≤ take027_3 w i ∧ take027_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take027_3 w) = mass w / 2 := by
    norm_num [mass, take027_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut25 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi4 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap4 : ∀ i, 0 ≤ take027_4 w i ∧ take027_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
  have mass4 : mass (take027_4 w) = mass w / 2 := by
    norm_num [mass, take027_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((5 / 3 : ℝ) * (f2 w) + (1 / 3 : ℝ) * (f4 w)) + ((1 / 3 : ℝ) * (f6 w) + ((1 / 3 : ℝ) * (f9 w) + (2 / 3 : ℝ) * (f10 w)))) + (((2 / 3 : ℝ) * (f17 w) + ((1 / 3 : ℝ) * (f20 w) + (2 / 3 : ℝ) * (cut0 w))) + ((1 / 3 : ℝ) * (cut13 w) + ((1 / 3 : ℝ) * (cut21 w) + (1 / 3 : ℝ) * ((-(cut29 w))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi5 : 0 ≤ w 5 - (mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap5 : ∀ i, 0 ≤ take027_5 w i ∧ take027_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take027_5 w) = mass w / 2 := by
    norm_num [mass, take027_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f6 w + f10 w)) + (f19 w + (cut13 w + (-(cut29 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut26 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap6 : ∀ i, 0 ≤ take027_6 w i ∧ take027_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take027_6 w) = mass w / 2 := by
    norm_num [mass, take027_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi7 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap7 : ∀ i, 0 ≤ take027_7 w i ∧ take027_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
  have mass7 : mass (take027_7 w) = mass w / 2 := by
    norm_num [mass, take027_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((((1 / 6 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f6 w)) + ((1 / 6 : ℝ) * (f12 w) + (1 / 2 : ℝ) * ((-(cut1 w))))) + (((1 / 6 : ℝ) * ((-(cut27 w))) + (1 / 6 : ℝ) * ((-(cut28 w)))) + ((1 / 2 : ℝ) * ((-(cut29 w))) + ((1 / 2 : ℝ) * (w 10) + (1 / 48 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap8 : ∀ i, 0 ≤ take027_8 w i ∧ take027_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take027_8 w) = mass w / 2 := by
    norm_num [mass, take027_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi9 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap9 : ∀ i, 0 ≤ take027_9 w i ∧ take027_9 w i ≤ w i := by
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
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take027_9 w) = mass w / 2 := by
    norm_num [mass, take027_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut23 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap10 : ∀ i, 0 ≤ take027_10 w i ∧ take027_10 w i ≤ w i := by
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
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take027_10 w) = mass w / 2 := by
    norm_num [mass, take027_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi11 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap11 : ∀ i, 0 ≤ take027_11 w i ∧ take027_11 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take027_11 w) = mass w / 2 := by
    norm_num [mass, take027_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi12 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap12 : ∀ i, 0 ≤ take027_12 w i ∧ take027_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take027_12 w) = mass w / 2 := by
    norm_num [mass, take027_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi13 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((((7 / 4 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f6 w)) + ((1 / 4 : ℝ) * (f9 w) + ((3 / 4 : ℝ) * (f10 w) + (3 / 4 : ℝ) * (f17 w)))) + (((1 / 4 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * (cut0 w) + (3 / 4 : ℝ) * (cut13 w))) + ((1 / 4 : ℝ) * (cut21 w) + ((1 / 4 : ℝ) * ((-(cut28 w))) + (1 / 2 : ℝ) * ((-(cut29 w))))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap13 : ∀ i, 0 ≤ take027_13 w i ∧ take027_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take027_13 w) = mass w / 2 := by
    norm_num [mass, take027_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi14 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut25 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap14 : ∀ i, 0 ≤ take027_14 w i ∧ take027_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take027_14 w) = mass w / 2 := by
    norm_num [mass, take027_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have hi15 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29] ; ring
  have cap15 : ∀ i, 0 ≤ take027_15 w i ∧ take027_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass15 : mass (take027_15 w) = mass w / 2 := by
    norm_num [mass, take027_15] ; ring
  have square0 : 0 ≤ (401 / 500000 : ℝ) * (((((w 1 + (-(w 2))) + (3 * (w 4) + (2 * (w 5) + w 6))) + (((-4) * (w 7) + (3 * (w 8) + 3 * (w 9))) + ((-(w 10)) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (99 / 125000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + (6 * (w 4) + (4 * (w 5) + 3 * (w 6)))) + (((-8) * (w 7) + (5 * (w 8) + 6 * (w 9))) + ((-(w 10)) + ((-5) * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (377 / 250000 : ℝ) * ((((3 * (w 0) + (w 2 + (-4) * (w 3))) + ((3 * (w 4) + 2 * (w 6)) + ((-2) * (w 8) + (-2) * (w 11))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1697 / 125000 : ℝ) * ((((w 0 + (w 2 + (-2) * (w 3))) + ((2 * (w 4) + w 6) + ((-(w 8)) + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (117 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (8 * (w 2) + ((-4) * (w 3) + (-8) * (w 4)))) + (((-7) * (w 5) + (5 * (w 6) + 5 * (w 7))) + (7 * (w 8) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((45597 / 1000000 : ℝ) * (energy (take027_0 w)) + (6149 / 250000 : ℝ) * (energy (take027_1 w))) + ((1953 / 31250 : ℝ) * (energy (take027_2 w)) + (77833 / 1000000 : ℝ) * (energy (take027_3 w)))) + (((48281 / 500000 : ℝ) * (energy (take027_4 w)) + (14901 / 500000 : ℝ) * (energy (take027_5 w))) + ((17759 / 100000 : ℝ) * (energy (take027_6 w)) + (313 / 100000 : ℝ) * (energy (take027_7 w))))) + ((((55163 / 1000000 : ℝ) * (energy (take027_8 w)) + (14521 / 1000000 : ℝ) * (energy (take027_9 w))) + ((53567 / 1000000 : ℝ) * (energy (take027_10 w)) + (56129 / 1000000 : ℝ) * (energy (take027_11 w)))) + (((76507 / 500000 : ℝ) * (energy (take027_12 w)) + (43559 / 1000000 : ℝ) * (energy (take027_13 w))) + ((60649 / 1000000 : ℝ) * (energy (take027_14 w)) + (1431 / 31250 : ℝ) * (energy (take027_15 w)))))) := by
    calc
      0 ≤ ((((((((109703 / 1000000 : ℝ) * ((w 0) * (f2 w)) + (76679 / 1000000 : ℝ) * ((w 0) * ((-(cut29 w))))) + ((135243 / 1000000 : ℝ) * ((w 3) * ((-(cut29 w)))) + ((14327 / 500000 : ℝ) * ((w 4) * (f10 w)) + (120119 / 1000000 : ℝ) * ((w 6) * (f4 w))))) + (((773 / 31250 : ℝ) * ((w 6) * ((-(cut14 w)))) + (4901 / 40000 : ℝ) * ((w 6) * (cut21 w))) + ((30891 / 250000 : ℝ) * ((w 10) * (f6 w)) + ((5991 / 200000 : ℝ) * ((w 10) * (f10 w)) + (201357 / 1000000 : ℝ) * ((w 10) * (f17 w)))))) + ((((3239 / 500000 : ℝ) * ((w 10) * (f20 w)) + (50257 / 1000000 : ℝ) * ((w 10) * (cut0 w))) + ((34947 / 1000000 : ℝ) * ((w 10) * ((-(cut14 w)))) + ((192103 / 1000000 : ℝ) * ((w 12) * (f2 w)) + (74197 / 1000000 : ℝ) * ((f0 w) * (f2 w))))) + (((13811 / 200000 : ℝ) * ((f0 w) * (f10 w)) + (34821 / 200000 : ℝ) * ((f0 w) * (cut0 w))) + ((3909 / 1000000 : ℝ) * ((f1 w) * ((-(cut27 w)))) + ((185637 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + (19861 / 200000 : ℝ) * ((f2 w) * (f7 w))))))) + (((((128967 / 500000 : ℝ) * ((f2 w) * (f8 w)) + (48303 / 125000 : ℝ) * ((f2 w) * (f19 w))) + ((116029 / 1000000 : ℝ) * ((f2 w) * (f20 w)) + ((46051 / 1000000 : ℝ) * ((f2 w) * ((-(cut20 w)))) + (16103 / 125000 : ℝ) * ((f2 w) * ((-(cut26 w))))))) + (((35487 / 1000000 : ℝ) * ((f2 w) * ((-(cut27 w)))) + (111969 / 1000000 : ℝ) * ((f2 w) * ((-(cut28 w))))) + ((94091 / 500000 : ℝ) * ((f4 w) * (f10 w)) + ((3773 / 100000 : ℝ) * ((f4 w) * (f19 w)) + (56427 / 1000000 : ℝ) * ((f4 w) * (f20 w)))))) + ((((58611 / 1000000 : ℝ) * ((f4 w) * (cut13 w)) + (7299 / 100000 : ℝ) * ((f6 w) * (f20 w))) + ((6817 / 200000 : ℝ) * ((f6 w) * (cut0 w)) + ((99239 / 250000 : ℝ) * ((f6 w) * (cut13 w)) + (1411 / 62500 : ℝ) * ((f6 w) * ((-(cut27 w))))))) + (((46481 / 250000 : ℝ) * ((f8 w) * (f19 w)) + ((12223 / 100000 : ℝ) * ((f9 w) * (f14 w)) + (66249 / 500000 : ℝ) * ((f9 w) * (cut0 w)))) + ((3017 / 20000 : ℝ) * ((f9 w) * ((-(cut25 w)))) + ((103249 / 1000000 : ℝ) * ((f10 w) * (f15 w)) + (16059 / 200000 : ℝ) * ((f10 w) * (f19 w)))))))) + ((((((97763 / 500000 : ℝ) * ((f10 w) * (cut21 w)) + (32417 / 1000000 : ℝ) * ((f10 w) * ((-(cut25 w))))) + ((62719 / 1000000 : ℝ) * ((f10 w) * ((-(cut27 w)))) + ((254843 / 1000000 : ℝ) * ((f10 w) * ((-(cut29 w)))) + (19147 / 500000 : ℝ) * ((f12 w) * (f15 w))))) + (((7197 / 200000 : ℝ) * ((f12 w) * ((-(cut1 w)))) + (17447 / 500000 : ℝ) * ((f12 w) * ((-(cut27 w))))) + ((1917 / 31250 : ℝ) * ((f12 w) * ((-(cut29 w)))) + ((531 / 40000 : ℝ) * ((f13 w) * (f17 w)) + (26711 / 1000000 : ℝ) * ((f13 w) * ((-(cut27 w)))))))) + ((((220269 / 1000000 : ℝ) * ((f14 w) * (f16 w)) + (19857 / 500000 : ℝ) * ((f14 w) * ((-(cut29 w))))) + ((50959 / 1000000 : ℝ) * ((f15 w) * (f19 w)) + ((33667 / 1000000 : ℝ) * ((f15 w) * ((-(cut22 w)))) + (138231 / 1000000 : ℝ) * ((f17 w) * (f19 w))))) + (((64229 / 1000000 : ℝ) * ((f19 w) * (cut13 w)) + ((104943 / 1000000 : ℝ) * ((f19 w) * ((-(cut14 w)))) + (31153 / 200000 : ℝ) * ((f19 w) * ((-(cut29 w)))))) + ((78063 / 1000000 : ℝ) * ((f20 w) * (cut13 w)) + ((1033 / 25000 : ℝ) * ((cut0 w) * ((-(cut27 w)))) + (13513 / 500000 : ℝ) * ((cut0 w) * ((-(cut29 w))))))))) + (((((19147 / 62500 : ℝ) * ((cut13 w) * (cut21 w)) + (29369 / 500000 : ℝ) * ((cut13 w) * ((-(cut23 w))))) + ((14449 / 1000000 : ℝ) * ((cut13 w) * ((-(cut28 w)))) + ((209641 / 1000000 : ℝ) * ((cut13 w) * ((-(cut29 w)))) + (208389 / 1000000 : ℝ) * (((-(cut22 w))) * ((-(cut25 w))))))) + (((6749 / 500000 : ℝ) * (((-(cut23 w))) * ((-(cut23 w)))) + (39977 / 500000 : ℝ) * (((-(cut23 w))) * ((-(cut27 w))))) + ((83829 / 1000000 : ℝ) * (((-(cut23 w))) * ((-(cut29 w)))) + ((401 / 500000 : ℝ) * (((((w 1 + (-(w 2))) + (3 * (w 4) + (2 * (w 5) + w 6))) + (((-4) * (w 7) + (3 * (w 8) + 3 * (w 9))) + ((-(w 10)) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + (99 / 125000 : ℝ) * (((((w 0 + (2 * (w 1) + (-2) * (w 2))) + (6 * (w 4) + (4 * (w 5) + 3 * (w 6)))) + (((-8) * (w 7) + (5 * (w 8) + 6 * (w 9))) + ((-(w 10)) + ((-5) * (w 11) + (-4) * (w 12)))))) ^ 2))))) + ((((377 / 250000 : ℝ) * ((((3 * (w 0) + (w 2 + (-4) * (w 3))) + ((3 * (w 4) + 2 * (w 6)) + ((-2) * (w 8) + (-2) * (w 11))))) ^ 2) + (1697 / 125000 : ℝ) * ((((w 0 + (w 2 + (-2) * (w 3))) + ((2 * (w 4) + w 6) + ((-(w 8)) + (-(w 11)))))) ^ 2)) + ((117 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (8 * (w 2) + ((-4) * (w 3) + (-8) * (w 4)))) + (((-7) * (w 5) + (5 * (w 6) + 5 * (w 7))) + (7 * (w 8) + ((-(w 11)) + (-5) * (w 12)))))) ^ 2) + ((3021 / 32000000 : ℝ) * (w 0 * w 0) + (2841 / 16000000 : ℝ) * (w 0 * w 1)))) + (((3187 / 16000000 : ℝ) * (w 0 * w 2) + ((2689 / 16000000 : ℝ) * (w 0 * w 3) + (2601 / 16000000 : ℝ) * (w 0 * w 4))) + ((2603 / 16000000 : ℝ) * (w 0 * w 5) + ((611 / 3200000 : ℝ) * (w 0 * w 6) + (3071 / 16000000 : ℝ) * (w 0 * w 7)))))))) + (((((((3069 / 16000000 : ℝ) * (w 0 * w 8) + (2819 / 16000000 : ℝ) * (w 0 * w 9)) + ((581 / 3200000 : ℝ) * (w 0 * w 10) + ((2821 / 16000000 : ℝ) * (w 0 * w 11) + (2779 / 16000000 : ℝ) * (w 0 * w 12)))) + (((2853 / 32000000 : ℝ) * (w 1 * w 1) + (2847 / 16000000 : ℝ) * (w 1 * w 2)) + ((117 / 640000 : ℝ) * (w 1 * w 3) + ((2853 / 16000000 : ℝ) * (w 1 * w 4) + (2871 / 16000000 : ℝ) * (w 1 * w 5))))) + ((((2763 / 16000000 : ℝ) * (w 1 * w 6) + (2923 / 16000000 : ℝ) * (w 1 * w 7)) + ((2729 / 16000000 : ℝ) * (w 1 * w 8) + ((2767 / 16000000 : ℝ) * (w 1 * w 9) + (2901 / 16000000 : ℝ) * (w 1 * w 10)))) + (((589 / 3200000 : ℝ) * (w 1 * w 11) + (3047 / 16000000 : ℝ) * (w 1 * w 12)) + ((3577 / 32000000 : ℝ) * (w 2 * w 2) + ((2519 / 16000000 : ℝ) * (w 2 * w 3) + (2239 / 16000000 : ℝ) * (w 2 * w 4)))))) + (((((2273 / 16000000 : ℝ) * (w 2 * w 5) + (3333 / 16000000 : ℝ) * (w 2 * w 6)) + ((3157 / 16000000 : ℝ) * (w 2 * w 7) + ((3571 / 16000000 : ℝ) * (w 2 * w 8) + (2953 / 16000000 : ℝ) * (w 2 * w 9)))) + (((2831 / 16000000 : ℝ) * (w 2 * w 10) + (2699 / 16000000 : ℝ) * (w 2 * w 11)) + ((2417 / 16000000 : ℝ) * (w 2 * w 12) + ((1 / 10240 : ℝ) * (w 3 * w 3) + (3181 / 16000000 : ℝ) * (w 3 * w 4))))) + ((((3167 / 16000000 : ℝ) * (w 3 * w 5) + (2611 / 16000000 : ℝ) * (w 3 * w 6)) + ((2643 / 16000000 : ℝ) * (w 3 * w 7) + ((2609 / 16000000 : ℝ) * (w 3 * w 8) + (2871 / 16000000 : ℝ) * (w 3 * w 9)))) + (((2861 / 16000000 : ℝ) * (w 3 * w 10) + ((2953 / 16000000 : ℝ) * (w 3 * w 11) + (3103 / 16000000 : ℝ) * (w 3 * w 12))) + ((3333 / 32000000 : ℝ) * (w 4 * w 4) + ((3319 / 16000000 : ℝ) * (w 4 * w 5) + (2331 / 16000000 : ℝ) * (w 4 * w 6))))))) + ((((((2827 / 16000000 : ℝ) * (w 4 * w 7) + (2009 / 16000000 : ℝ) * (w 4 * w 8)) + ((2591 / 16000000 : ℝ) * (w 4 * w 9) + ((2917 / 16000000 : ℝ) * (w 4 * w 10) + (3217 / 16000000 : ℝ) * (w 4 * w 11)))) + (((3463 / 16000000 : ℝ) * (w 4 * w 12) + (661 / 6400000 : ℝ) * (w 5 * w 5)) + ((2413 / 16000000 : ℝ) * (w 5 * w 6) + ((2749 / 16000000 : ℝ) * (w 5 * w 7) + (2171 / 16000000 : ℝ) * (w 5 * w 8))))) + ((((541 / 3200000 : ℝ) * (w 5 * w 9) + (2919 / 16000000 : ℝ) * (w 5 * w 10)) + ((3123 / 16000000 : ℝ) * (w 5 * w 11) + ((3353 / 16000000 : ℝ) * (w 5 * w 12) + (3121 / 32000000 : ℝ) * (w 6 * w 6)))) + (((3329 / 16000000 : ℝ) * (w 6 * w 7) + ((627 / 3200000 : ℝ) * (w 6 * w 8) + (2757 / 16000000 : ℝ) * (w 6 * w 9))) + ((2907 / 16000000 : ℝ) * (w 6 * w 10) + ((2919 / 16000000 : ℝ) * (w 6 * w 11) + (2653 / 16000000 : ℝ) * (w 6 * w 12)))))) + (((((2673 / 32000000 : ℝ) * (w 7 * w 7) + (3599 / 16000000 : ℝ) * (w 7 * w 8)) + ((3237 / 16000000 : ℝ) * (w 7 * w 9) + ((559 / 3200000 : ℝ) * (w 7 * w 10) + (2519 / 16000000 : ℝ) * (w 7 * w 11)))) + (((2317 / 16000000 : ℝ) * (w 7 * w 12) + (3213 / 32000000 : ℝ) * (w 8 * w 8)) + ((2643 / 16000000 : ℝ) * (w 8 * w 9) + ((2921 / 16000000 : ℝ) * (w 8 * w 10) + (3013 / 16000000 : ℝ) * (w 8 * w 11))))) + ((((2619 / 16000000 : ℝ) * (w 8 * w 12) + (517 / 6400000 : ℝ) * (w 9 * w 9)) + ((2927 / 16000000 : ℝ) * (w 9 * w 10) + ((3131 / 16000000 : ℝ) * (w 9 * w 11) + (3057 / 16000000 : ℝ) * (w 9 * w 12)))) + (((2853 / 32000000 : ℝ) * (w 10 * w 10) + ((2833 / 16000000 : ℝ) * (w 10 * w 11) + (2823 / 16000000 : ℝ) * (w 10 * w 12))) + ((537 / 6400000 : ℝ) * (w 11 * w 11) + ((2739 / 16000000 : ℝ) * (w 11 * w 12) + (3081 / 32000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h17))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (mul_nonneg (by norm_num) (mul_nonneg h10 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h10 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h15 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h45))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h47)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (mul_nonneg (by norm_num) (mul_nonneg h25 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (mul_nonneg (by norm_num) (mul_nonneg h27 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h47)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h45)) (mul_nonneg (by norm_num) (mul_nonneg h34 h47))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h40)) (mul_nonneg (by norm_num) (mul_nonneg h37 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h47)) (mul_nonneg (by norm_num) (mul_nonneg h41 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (mul_nonneg (by norm_num) (mul_nonneg h42 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h47)) (add_nonneg square0 square1)))) (add_nonneg (add_nonneg (add_nonneg square2 square3) (add_nonneg square4 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, cut29, take027_0, take027_1, take027_2, take027_3, take027_4, take027_5, take027_6, take027_7, take027_8, take027_9, take027_10, take027_11, take027_12, take027_13, take027_14, take027_15] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take027_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take027_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take027_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take027_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take027_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take027_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take027_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take027_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take027_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take027_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take027_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take027_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take027_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take027_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take027_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take027_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15]
#print axioms cell027
end E128Session82f0.QFull
