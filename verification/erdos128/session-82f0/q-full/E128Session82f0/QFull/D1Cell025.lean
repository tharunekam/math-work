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

def take025_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9)))
  | _ => 0

def take025_1 (w : W) : W := fun i => match i.val with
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

def take025_2 (w : W) : W := fun i => match i.val with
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

def take025_3 (w : W) : W := fun i => match i.val with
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

def take025_4 (w : W) : W := fun i => match i.val with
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

def take025_5 (w : W) : W := fun i => match i.val with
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

def take025_6 (w : W) : W := fun i => match i.val with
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

def take025_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => 0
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

def take025_8 (w : W) : W := fun i => match i.val with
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

def take025_9 (w : W) : W := fun i => match i.val with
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

def take025_10 (w : W) : W := fun i => match i.val with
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

theorem cell025 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (_h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (_h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ (-(cut23 w)))
    (h43 : 0 ≤ (-(cut25 w)))
    (h44 : 0 ≤ (-(cut26 w)))
    (h45 : 0 ≤ (-(cut27 w)))
    (h46 : 0 ≤ cut28 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + (f19 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap0 : ∀ i, 0 ≤ take025_0 w i ∧ take025_0 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take025_0 w) = mass w / 2 := by
    norm_num [mass, take025_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ (((f2 w + f4 w) + (f10 w + f17 w)) + ((cut0 w + cut28 w) + (w 4 + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap1 : ∀ i, 0 ≤ take025_1 w i ∧ take025_1 w i ≤ w i := by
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
  have mass1 : mass (take025_1 w) = mass w / 2 := by
    norm_num [mass, take025_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f1 w) + (f10 w + (1 / 3 : ℝ) * (f12 w))) + ((1 / 3 : ℝ) * ((-(cut27 w))) + ((2 / 3 : ℝ) * (cut28 w) + (1 / 24 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap2 : ∀ i, 0 ≤ take025_2 w i ∧ take025_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take025_2 w) = mass w / 2 := by
    norm_num [mass, take025_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((5 / 3 : ℝ) * (f2 w) + (1 / 3 : ℝ) * (f4 w)) + ((1 / 3 : ℝ) * (f6 w) + ((1 / 3 : ℝ) * (f7 w) + (1 / 3 : ℝ) * (f10 w)))) + ((f17 w + ((1 / 3 : ℝ) * (f20 w) + (2 / 3 : ℝ) * (cut0 w))) + ((2 / 3 : ℝ) * (cut21 w) + ((1 / 3 : ℝ) * (cut28 w) + (1 / 3 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi3 : 0 ≤ w 5 - (mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap3 : ∀ i, 0 ≤ take025_3 w i ∧ take025_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take025_3 w) = mass w / 2 := by
    norm_num [mass, take025_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((-(cut26 w)) + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap4 : ∀ i, 0 ≤ take025_4 w i ∧ take025_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take025_4 w) = mass w / 2 := by
    norm_num [mass, take025_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + (w 4 + w 10)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 12)))) := by
    calc
      0 ≤ (cut28 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap5 : ∀ i, 0 ≤ take025_5 w i ∧ take025_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take025_5 w) = mass w / 2 := by
    norm_num [mass, take025_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f0 w) + ((1 / 3 : ℝ) * (f13 w) + f17 w)) + ((1 / 3 : ℝ) * ((-(cut27 w))) + ((2 / 3 : ℝ) * (cut28 w) + (1 / 24 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap6 : ∀ i, 0 ≤ take025_6 w i ∧ take025_6 w i ≤ w i := by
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
  have mass6 : mass (take025_6 w) = mass w / 2 := by
    norm_num [mass, take025_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi7 : 0 ≤ w 1 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut25 w)) + ((-(cut27 w)) + cut28 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap7 : ∀ i, 0 ≤ take025_7 w i ∧ take025_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass7 : mass (take025_7 w) = mass w / 2 := by
    norm_num [mass, take025_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f1 w) + (f10 w + (1 / 3 : ℝ) * (f12 w))) + ((1 / 3 : ℝ) * ((-(cut27 w))) + ((2 / 3 : ℝ) * (cut28 w) + (1 / 24 : ℝ) * (mass w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap8 : ∀ i, 0 ≤ take025_8 w i ∧ take025_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take025_8 w) = mass w / 2 := by
    norm_num [mass, take025_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap9 : ∀ i, 0 ≤ take025_9 w i ∧ take025_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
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
  have mass9 : mass (take025_9 w) = mass w / 2 := by
    norm_num [mass, take025_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((((3 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f4 w)) + ((1 / 2 : ℝ) * (f10 w) + ((3 / 4 : ℝ) * (f19 w) + (1 / 4 : ℝ) * (f20 w)))) + (((3 / 4 : ℝ) * ((-(cut1 w))) + (1 / 2 : ℝ) * (cut21 w)) + ((1 / 2 : ℝ) * (cut28 w) + ((1 / 2 : ℝ) * (w 4) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28] ; ring
  have cap10 : ∀ i, 0 ≤ take025_10 w i ∧ take025_10 w i ≤ w i := by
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
  have mass10 : mass (take025_10 w) = mass w / 2 := by
    norm_num [mass, take025_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((53 / 1000 : ℝ) * (energy (take025_0 w)) + (1 / 200 : ℝ) * (energy (take025_1 w))) + ((67 / 500 : ℝ) * (energy (take025_2 w)) + ((11 / 125 : ℝ) * (energy (take025_3 w)) + (27 / 1000 : ℝ) * (energy (take025_4 w))))) + (((109 / 1000 : ℝ) * (energy (take025_5 w)) + ((221 / 1000 : ℝ) * (energy (take025_6 w)) + (27 / 250 : ℝ) * (energy (take025_7 w)))) + ((37 / 500 : ℝ) * (energy (take025_8 w)) + ((57 / 500 : ℝ) * (energy (take025_9 w)) + (67 / 1000 : ℝ) * (energy (take025_10 w)))))) := by
    calc
      0 ≤ ((((((((37 / 250 : ℝ) * ((w 1) * (f6 w)) + (361 / 1000 : ℝ) * ((w 4) * (f1 w))) + ((81 / 1000 : ℝ) * ((w 4) * (f4 w)) + ((179 / 1000 : ℝ) * ((w 4) * (f14 w)) + (3 / 125 : ℝ) * ((w 4) * (f19 w))))) + (((79 / 1000 : ℝ) * ((w 4) * (f20 w)) + (233 / 1000 : ℝ) * ((w 4) * (cut0 w))) + ((153 / 1000 : ℝ) * ((w 4) * (cut21 w)) + ((273 / 500 : ℝ) * ((w 4) * ((-(cut25 w)))) + (43 / 125 : ℝ) * ((w 4) * (cut28 w)))))) + ((((153 / 1000 : ℝ) * ((w 8) * (f2 w)) + (53 / 1000 : ℝ) * ((w 10) * (f4 w))) + ((1 / 40 : ℝ) * ((w 10) * (f6 w)) + ((2 / 125 : ℝ) * ((w 10) * (f20 w)) + (57 / 1000 : ℝ) * ((w 10) * (cut0 w))))) + (((83 / 1000 : ℝ) * ((w 10) * (cut21 w)) + (147 / 1000 : ℝ) * ((w 10) * ((-(cut25 w))))) + ((183 / 1000 : ℝ) * ((f0 w) * (cut0 w)) + ((51 / 250 : ℝ) * ((f1 w) * (f2 w)) + (43 / 500 : ℝ) * ((f1 w) * (f14 w))))))) + (((((91 / 1000 : ℝ) * ((f1 w) * (f17 w)) + (11 / 40 : ℝ) * ((f2 w) * (f2 w))) + ((33 / 250 : ℝ) * ((f2 w) * (f3 w)) + ((14 / 125 : ℝ) * ((f2 w) * (f4 w)) + (43 / 500 : ℝ) * ((f2 w) * (f5 w))))) + (((139 / 500 : ℝ) * ((f2 w) * (f8 w)) + (229 / 1000 : ℝ) * ((f2 w) * (f10 w))) + ((431 / 1000 : ℝ) * ((f2 w) * (f19 w)) + ((17 / 1000 : ℝ) * ((f2 w) * ((-(cut14 w)))) + (7 / 40 : ℝ) * ((f2 w) * ((-(cut22 w)))))))) + ((((123 / 1000 : ℝ) * ((f2 w) * ((-(cut26 w)))) + (101 / 1000 : ℝ) * ((f2 w) * (cut28 w))) + ((13 / 25 : ℝ) * ((f4 w) * (f10 w)) + ((259 / 1000 : ℝ) * ((f4 w) * (f19 w)) + (13 / 250 : ℝ) * ((f4 w) * ((-(cut25 w))))))) + (((321 / 1000 : ℝ) * ((f4 w) * (cut28 w)) + (89 / 500 : ℝ) * ((f6 w) * (f10 w))) + ((29 / 500 : ℝ) * ((f6 w) * (f13 w)) + ((16 / 125 : ℝ) * ((f6 w) * (f15 w)) + (153 / 1000 : ℝ) * ((f6 w) * (f17 w)))))))) + ((((((1 / 10 : ℝ) * ((f6 w) * ((-(cut14 w)))) + (7 / 1000 : ℝ) * ((f6 w) * ((-(cut22 w))))) + ((39 / 200 : ℝ) * ((f6 w) * (cut28 w)) + ((21 / 500 : ℝ) * ((f10 w) * (f10 w)) + (37 / 250 : ℝ) * ((f10 w) * ((-(cut1 w))))))) + (((313 / 500 : ℝ) * ((f10 w) * (cut21 w)) + (19 / 125 : ℝ) * ((f10 w) * ((-(cut23 w))))) + ((37 / 500 : ℝ) * ((f10 w) * ((-(cut27 w)))) + ((51 / 500 : ℝ) * ((f12 w) * ((-(cut1 w)))) + (29 / 500 : ℝ) * ((f13 w) * (f14 w)))))) + ((((13 / 250 : ℝ) * ((f13 w) * (f17 w)) + (18 / 125 : ℝ) * ((f13 w) * (cut28 w))) + ((21 / 500 : ℝ) * ((f14 w) * (cut28 w)) + ((11 / 250 : ℝ) * ((f15 w) * ((-(cut23 w)))) + (7 / 500 : ℝ) * ((f17 w) * ((-(cut23 w))))))) + (((1 / 40 : ℝ) * ((f18 w) * ((-(cut23 w)))) + (87 / 500 : ℝ) * ((f19 w) * ((-(cut1 w))))) + ((32 / 125 : ℝ) * ((f19 w) * ((-(cut14 w)))) + ((81 / 250 : ℝ) * ((f19 w) * (cut21 w)) + (217 / 1000 : ℝ) * ((f19 w) * ((-(cut27 w))))))))) + (((((207 / 1000 : ℝ) * ((f19 w) * (cut28 w)) + (1 / 1000 : ℝ) * ((f20 w) * ((-(cut12 w))))) + ((157 / 1000 : ℝ) * ((cut0 w) * (cut21 w)) + ((49 / 1000 : ℝ) * ((cut0 w) * ((-(cut23 w)))) + (83 / 1000 : ℝ) * ((cut0 w) * ((-(cut26 w))))))) + (((27 / 500 : ℝ) * ((cut0 w) * (cut28 w)) + (287 / 500 : ℝ) * ((cut21 w) * (cut28 w))) + ((173 / 1000 : ℝ) * (((-(cut23 w))) * ((-(cut27 w)))) + ((73 / 200 : ℝ) * (((-(cut23 w))) * (cut28 w)) + (26 / 125 : ℝ) * (((-(cut25 w))) * ((-(cut26 w)))))))) + ((((303 / 1000 : ℝ) * (((-(cut25 w))) * (cut28 w)) + (3 / 40 : ℝ) * ((cut28 w) * (cut28 w))) + ((23 / 8000 : ℝ) * (w 0 * w 0) + ((21 / 4000 : ℝ) * (w 0 * w 1) + (39 / 8000 : ℝ) * (w 0 * w 2)))) + (((21 / 4000 : ℝ) * (w 0 * w 3) + ((59 / 8000 : ℝ) * (w 0 * w 4) + (1 / 125 : ℝ) * (w 0 * w 5))) + ((73 / 8000 : ℝ) * (w 0 * w 6) + ((57 / 8000 : ℝ) * (w 0 * w 7) + (73 / 8000 : ℝ) * (w 0 * w 8)))))))) + (((((((43 / 8000 : ℝ) * (w 0 * w 9) + (9 / 1000 : ℝ) * (w 0 * w 10)) + ((3 / 500 : ℝ) * (w 0 * w 11) + ((67 / 8000 : ℝ) * (w 0 * w 12) + (19 / 8000 : ℝ) * (w 1 * w 1)))) + (((7 / 1600 : ℝ) * (w 1 * w 2) + (27 / 4000 : ℝ) * (w 1 * w 3)) + ((63 / 8000 : ℝ) * (w 1 * w 4) + ((17 / 2000 : ℝ) * (w 1 * w 5) + (61 / 8000 : ℝ) * (w 1 * w 6))))) + ((((61 / 8000 : ℝ) * (w 1 * w 7) + (61 / 8000 : ℝ) * (w 1 * w 8)) + ((47 / 8000 : ℝ) * (w 1 * w 9) + ((17 / 2000 : ℝ) * (w 1 * w 10) + (13 / 2000 : ℝ) * (w 1 * w 11)))) + (((63 / 8000 : ℝ) * (w 1 * w 12) + (1 / 250 : ℝ) * (w 2 * w 2)) + ((59 / 8000 : ℝ) * (w 2 * w 3) + ((3 / 400 : ℝ) * (w 2 * w 4) + (57 / 8000 : ℝ) * (w 2 * w 5)))))) + (((((1 / 160 : ℝ) * (w 2 * w 6) + (29 / 4000 : ℝ) * (w 2 * w 7)) + ((1 / 160 : ℝ) * (w 2 * w 8) + ((3 / 400 : ℝ) * (w 2 * w 9) + (49 / 8000 : ℝ) * (w 2 * w 10)))) + (((57 / 8000 : ℝ) * (w 2 * w 11) + (13 / 2000 : ℝ) * (w 2 * w 12)) + ((7 / 1600 : ℝ) * (w 3 * w 3) + ((11 / 1600 : ℝ) * (w 3 * w 4) + (3 / 400 : ℝ) * (w 3 * w 5))))) + ((((37 / 8000 : ℝ) * (w 3 * w 6) + (53 / 8000 : ℝ) * (w 3 * w 7)) + ((37 / 8000 : ℝ) * (w 3 * w 8) + ((11 / 1600 : ℝ) * (w 3 * w 9) + (11 / 2000 : ℝ) * (w 3 * w 10)))) + (((13 / 2000 : ℝ) * (w 3 * w 11) + ((11 / 1600 : ℝ) * (w 3 * w 12) + (109 / 2000 : ℝ) * (w 4 * w 4))) + ((53 / 8000 : ℝ) * (w 4 * w 5) + ((23 / 4000 : ℝ) * (w 4 * w 6) + (27 / 4000 : ℝ) * (w 4 * w 7))))))) + ((((((23 / 4000 : ℝ) * (w 4 * w 8) + (3 / 500 : ℝ) * (w 4 * w 9)) + ((37 / 8000 : ℝ) * (w 4 * w 10) + ((61 / 8000 : ℝ) * (w 4 * w 11) + (3 / 500 : ℝ) * (w 4 * w 12)))) + (((1 / 320 : ℝ) * (w 5 * w 5) + (43 / 8000 : ℝ) * (w 5 * w 6)) + ((51 / 8000 : ℝ) * (w 5 * w 7) + ((43 / 8000 : ℝ) * (w 5 * w 8) + (61 / 8000 : ℝ) * (w 5 * w 9))))) + ((((17 / 4000 : ℝ) * (w 5 * w 10) + (29 / 4000 : ℝ) * (w 5 * w 11)) + ((9 / 1600 : ℝ) * (w 5 * w 12) + ((17 / 4000 : ℝ) * (w 6 * w 6) + (11 / 2000 : ℝ) * (w 6 * w 7)))) + (((17 / 2000 : ℝ) * (w 6 * w 8) + (27 / 4000 : ℝ) * (w 6 * w 9)) + ((51 / 8000 : ℝ) * (w 6 * w 10) + ((59 / 8000 : ℝ) * (w 6 * w 11) + (31 / 4000 : ℝ) * (w 6 * w 12)))))) + (((((17 / 4000 : ℝ) * (w 7 * w 7) + (11 / 2000 : ℝ) * (w 7 * w 8)) + ((27 / 4000 : ℝ) * (w 7 * w 9) + ((43 / 8000 : ℝ) * (w 7 * w 10) + (67 / 8000 : ℝ) * (w 7 * w 11)))) + (((19 / 4000 : ℝ) * (w 7 * w 12) + (17 / 4000 : ℝ) * (w 8 * w 8)) + ((27 / 4000 : ℝ) * (w 8 * w 9) + ((51 / 8000 : ℝ) * (w 8 * w 10) + (59 / 8000 : ℝ) * (w 8 * w 11))))) + ((((31 / 4000 : ℝ) * (w 8 * w 12) + (1 / 400 : ℝ) * (w 9 * w 9)) + ((69 / 8000 : ℝ) * (w 9 * w 10) + ((9 / 1600 : ℝ) * (w 9 * w 11) + (7 / 1000 : ℝ) * (w 9 * w 12)))) + (((17 / 8000 : ℝ) * (w 10 * w 10) + ((29 / 4000 : ℝ) * (w 10 * w 11) + (53 / 8000 : ℝ) * (w 10 * w 12))) + ((33 / 8000 : ℝ) * (w 11 * w 11) + ((37 / 8000 : ℝ) * (w 11 * w 12) + (9 / 2000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h4 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h27)) (mul_nonneg (by norm_num) (mul_nonneg h4 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (mul_nonneg (by norm_num) (mul_nonneg h4 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h43)) (mul_nonneg (by norm_num) (mul_nonneg h4 h46)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h10 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h40)) (mul_nonneg (by norm_num) (mul_nonneg h10 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (mul_nonneg (by norm_num) (mul_nonneg h15 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h46)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h30 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h45))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h46)) (mul_nonneg (by norm_num) (mul_nonneg h33 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h42)) (mul_nonneg (by norm_num) (mul_nonneg h34 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h46)) (mul_nonneg (by norm_num) (mul_nonneg h40 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h46)) (mul_nonneg (by norm_num) (mul_nonneg h43 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h46)) (mul_nonneg (by norm_num) (mul_nonneg h46 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, cut27, cut28, take025_0, take025_1, take025_2, take025_3, take025_4, take025_5, take025_6, take025_7, take025_8, take025_9, take025_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take025_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take025_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take025_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take025_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take025_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take025_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take025_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take025_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take025_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take025_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take025_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell025
end E128Session82f0.QFull
