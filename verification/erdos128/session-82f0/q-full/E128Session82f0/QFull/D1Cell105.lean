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

def take105_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 7 + w 9)))
  | _ => 0

def take105_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take105_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 7) + (w 9 + w 11)))
  | 4 => 0
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take105_3 (w : W) : W := fun i => match i.val with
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

def take105_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 8) + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take105_5 (w : W) : W := fun i => match i.val with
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

def take105_6 (w : W) : W := fun i => match i.val with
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

def take105_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take105_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell105 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (_h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (_h43 : 0 ≤ (-(cut101 w)))
    (h44 : 0 ≤ (-(cut102 w)))
    (h45 : 0 ≤ (-(cut103 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 7 + w 9))) := by
    calc
      0 ≤ (((f1 w + (1 / 2 : ℝ) * (f2 w)) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (cut88 w))) + (((1 / 2 : ℝ) * ((-(cut92 w))) + (1 / 2 : ℝ) * ((-(cut103 w)))) + (w 2 + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 7 + w 9)))) := by
    calc
      0 ≤ ((f1 w + (f8 w + f10 w)) + ((f17 w + 2 * ((-(cut103 w)))) + (w 0 + w 2))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap0 : ∀ i, 0 ≤ take105_0 w i ∧ take105_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take105_0 w) = mass w / 2 := by
    norm_num [mass, take105_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((((2 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f6 w)) + ((1 / 3 : ℝ) * (f7 w) + ((1 / 3 : ℝ) * (f8 w) + (1 / 3 : ℝ) * (f9 w)))) + (((1 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * ((-(cut92 w)))) + ((2 / 3 : ℝ) * ((-(cut103 w))) + ((2 / 3 : ℝ) * (w 2) + (1 / 3 : ℝ) * (w 4))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi1 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f16 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap1 : ∀ i, 0 ≤ take105_1 w i ∧ take105_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take105_1 w) = mass w / 2 := by
    norm_num [mass, take105_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f6 w + 2 * (f10 w))) + ((-(cut92 w)) + ((-(cut103 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ (((f2 w + f9 w) + (f10 w + f18 w)) + (((-(cut92 w)) + (-(cut103 w))) + (w 0 + (w 2 + 2 * (w 5))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap2 : ∀ i, 0 ≤ take105_2 w i ∧ take105_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take105_2 w) = mass w / 2 := by
    norm_num [mass, take105_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (((f2 w + f9 w) + (2 * (f10 w) + (-(cut92 w)))) + (((-(cut103 w)) + w 0) + (w 2 + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((((6 / 11 : ℝ) * (f2 w) + ((3 / 11 : ℝ) * (f3 w) + (5 / 11 : ℝ) * (f6 w))) + ((1 / 11 : ℝ) * (f7 w) + ((4 / 11 : ℝ) * (f10 w) + (3 / 11 : ℝ) * (f13 w)))) + (((7 / 11 : ℝ) * (f17 w) + ((2 / 11 : ℝ) * (f20 w) + (4 / 11 : ℝ) * ((-(cut92 w))))) + ((7 / 11 : ℝ) * ((-(cut103 w))) + ((4 / 11 : ℝ) * (w 0) + (1 / 88 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap3 : ∀ i, 0 ≤ take105_3 w i ∧ take105_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take105_3 w) = mass w / 2 := by
    norm_num [mass, take105_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 8) + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f9 w + 2 * (f10 w))) + ((-(cut92 w)) + ((-(cut103 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 5 + w 8) + (w 9 + w 11)))) := by
    calc
      0 ≤ ((((2 / 7 : ℝ) * (f2 w) + (3 / 7 : ℝ) * (f3 w)) + ((1 / 7 : ℝ) * (f6 w) + ((1 / 7 : ℝ) * (f7 w) + (3 / 7 : ℝ) * (f13 w)))) + (((3 / 7 : ℝ) * (f16 w) + (2 / 7 : ℝ) * (f20 w)) + ((3 / 7 : ℝ) * ((-(cut103 w))) + ((10 / 7 : ℝ) * (w 2) + (1 / 56 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap4 : ∀ i, 0 ≤ take105_4 w i ∧ take105_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take105_4 w) = mass w / 2 := by
    norm_num [mass, take105_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap5 : ∀ i, 0 ≤ take105_5 w i ∧ take105_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take105_5 w) = mass w / 2 := by
    norm_num [mass, take105_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap6 : ∀ i, 0 ≤ take105_6 w i ∧ take105_6 w i ≤ w i := by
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
  have mass6 : mass (take105_6 w) = mass w / 2 := by
    norm_num [mass, take105_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ ((((6 / 11 : ℝ) * (f2 w) + ((3 / 11 : ℝ) * (f3 w) + (5 / 11 : ℝ) * (f6 w))) + ((1 / 11 : ℝ) * (f7 w) + ((4 / 11 : ℝ) * (f10 w) + (3 / 11 : ℝ) * (f13 w)))) + (((7 / 11 : ℝ) * (f17 w) + ((2 / 11 : ℝ) * (f20 w) + (4 / 11 : ℝ) * ((-(cut92 w))))) + ((7 / 11 : ℝ) * ((-(cut103 w))) + ((4 / 11 : ℝ) * (w 0) + (1 / 88 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap7 : ∀ i, 0 ≤ take105_7 w i ∧ take105_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take105_7 w) = mass w / 2 := by
    norm_num [mass, take105_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 5 : ℝ) * (f2 w) + (2 / 5 : ℝ) * (f5 w)) + ((1 / 5 : ℝ) * (f6 w) + ((1 / 5 : ℝ) * (f10 w) + (2 / 5 : ℝ) * (f13 w)))) + (((2 / 5 : ℝ) * (f18 w) + ((1 / 5 : ℝ) * (f20 w) + (3 / 5 : ℝ) * ((-(cut103 w))))) + ((1 / 5 : ℝ) * (w 0) + ((3 / 5 : ℝ) * (w 2) + (1 / 40 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (f9 w + 2 * (f10 w))) + (((-(cut92 w)) + (-(cut103 w))) + (w 0 + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103] ; ring
  have cap8 : ∀ i, 0 ≤ take105_8 w i ∧ take105_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take105_8 w) = mass w / 2 := by
    norm_num [mass, take105_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((2 / 25 : ℝ) * (energy (take105_0 w)) + (109 / 1000 : ℝ) * (energy (take105_1 w))) + ((3 / 25 : ℝ) * (energy (take105_2 w)) + (3 / 40 : ℝ) * (energy (take105_3 w)))) + (((6 / 125 : ℝ) * (energy (take105_4 w)) + (3 / 200 : ℝ) * (energy (take105_5 w))) + ((163 / 500 : ℝ) * (energy (take105_6 w)) + ((103 / 1000 : ℝ) * (energy (take105_7 w)) + (31 / 250 : ℝ) * (energy (take105_8 w)))))) := by
    calc
      0 ≤ ((((((((97 / 1000 : ℝ) * ((w 0) * (f2 w)) + (91 / 500 : ℝ) * ((w 0) * (f8 w))) + ((157 / 1000 : ℝ) * ((w 0) * (f16 w)) + ((9 / 200 : ℝ) * ((w 2) * (f1 w)) + (41 / 200 : ℝ) * ((w 2) * (f5 w))))) + (((489 / 1000 : ℝ) * ((w 2) * (f8 w)) + (269 / 1000 : ℝ) * ((w 2) * (f9 w))) + ((331 / 1000 : ℝ) * ((w 2) * (f10 w)) + ((43 / 125 : ℝ) * ((w 2) * (f13 w)) + (151 / 1000 : ℝ) * ((w 2) * (f17 w)))))) + ((((89 / 1000 : ℝ) * ((w 2) * (f18 w)) + (61 / 500 : ℝ) * ((w 3) * ((-(cut103 w))))) + ((167 / 1000 : ℝ) * ((w 5) * (f1 w)) + ((249 / 1000 : ℝ) * ((w 5) * (f10 w)) + (1 / 1000 : ℝ) * ((w 5) * (f16 w))))) + (((17 / 100 : ℝ) * ((w 5) * (f18 w)) + (29 / 125 : ℝ) * ((w 5) * (cut84 w))) + ((173 / 1000 : ℝ) * ((w 5) * ((-(cut103 w)))) + ((61 / 500 : ℝ) * ((w 9) * (f2 w)) + (59 / 1000 : ℝ) * ((w 10) * (f2 w))))))) + (((((7 / 100 : ℝ) * ((w 10) * ((-(cut92 w)))) + (27 / 1000 : ℝ) * ((w 11) * (f2 w))) + ((57 / 1000 : ℝ) * ((f1 w) * (f2 w)) + ((7 / 500 : ℝ) * ((f1 w) * (f10 w)) + (47 / 1000 : ℝ) * ((f1 w) * (f19 w))))) + (((38 / 125 : ℝ) * ((f1 w) * (cut84 w)) + (9 / 125 : ℝ) * ((f1 w) * ((-(cut103 w))))) + ((1 / 8 : ℝ) * ((f2 w) * (f4 w)) + ((73 / 250 : ℝ) * ((f2 w) * (f5 w)) + (11 / 1000 : ℝ) * ((f2 w) * (f6 w)))))) + ((((119 / 500 : ℝ) * ((f2 w) * (f7 w)) + (297 / 1000 : ℝ) * ((f2 w) * (f10 w))) + ((1 / 1000 : ℝ) * ((f2 w) * (cut88 w)) + ((57 / 500 : ℝ) * ((f2 w) * ((-(cut89 w)))) + (41 / 200 : ℝ) * ((f4 w) * (f20 w))))) + (((53 / 250 : ℝ) * ((f4 w) * ((-(cut103 w)))) + ((3 / 1000 : ℝ) * ((f5 w) * (f10 w)) + (331 / 1000 : ℝ) * ((f5 w) * (f19 w)))) + ((209 / 1000 : ℝ) * ((f5 w) * (cut84 w)) + ((217 / 1000 : ℝ) * ((f6 w) * (f6 w)) + (1 / 200 : ℝ) * ((f6 w) * (f8 w)))))))) + ((((((27 / 1000 : ℝ) * ((f6 w) * (cut84 w)) + (8 / 125 : ℝ) * ((f7 w) * (f10 w))) + ((1 / 1000 : ℝ) * ((f7 w) * (f17 w)) + ((67 / 200 : ℝ) * ((f7 w) * (f19 w)) + (17 / 1000 : ℝ) * ((f7 w) * (cut84 w))))) + (((31 / 1000 : ℝ) * ((f7 w) * ((-(cut92 w)))) + (121 / 1000 : ℝ) * ((f8 w) * (f10 w))) + ((73 / 1000 : ℝ) * ((f8 w) * (f11 w)) + ((89 / 500 : ℝ) * ((f8 w) * (f13 w)) + (11 / 1000 : ℝ) * ((f8 w) * (f20 w)))))) + ((((13 / 250 : ℝ) * ((f8 w) * (cut84 w)) + (289 / 1000 : ℝ) * ((f8 w) * (cut88 w))) + ((23 / 1000 : ℝ) * ((f8 w) * ((-(cut102 w)))) + ((29 / 40 : ℝ) * ((f8 w) * ((-(cut103 w)))) + (129 / 1000 : ℝ) * ((f9 w) * (f17 w))))) + (((41 / 1000 : ℝ) * ((f9 w) * (f18 w)) + (799 / 1000 : ℝ) * ((f10 w) * (f10 w))) + ((439 / 1000 : ℝ) * ((f10 w) * (f13 w)) + ((107 / 500 : ℝ) * ((f10 w) * (f18 w)) + (3 / 200 : ℝ) * ((f10 w) * ((-(cut85 w))))))))) + (((((61 / 200 : ℝ) * ((f10 w) * ((-(cut92 w)))) + (53 / 100 : ℝ) * ((f10 w) * ((-(cut103 w))))) + ((209 / 1000 : ℝ) * ((f13 w) * (f13 w)) + ((137 / 500 : ℝ) * ((f13 w) * (f17 w)) + (119 / 1000 : ℝ) * ((f13 w) * ((-(cut92 w))))))) + (((289 / 1000 : ℝ) * ((f13 w) * ((-(cut103 w)))) + (9 / 100 : ℝ) * ((f17 w) * ((-(cut103 w))))) + ((317 / 1000 : ℝ) * ((f18 w) * ((-(cut103 w)))) + ((31 / 250 : ℝ) * ((f19 w) * ((-(cut89 w)))) + (1 / 1000 : ℝ) * ((f20 w) * ((-(cut89 w)))))))) + ((((101 / 1000 : ℝ) * (((-(cut45 w))) * ((-(cut103 w)))) + (52 / 125 : ℝ) * ((cut84 w) * ((-(cut103 w))))) + ((3 / 40 : ℝ) * (((-(cut103 w))) * ((-(cut103 w)))) + ((9 / 6400 : ℝ) * (w 0 * w 0) + (41 / 16000 : ℝ) * (w 0 * w 1)))) + (((33 / 16000 : ℝ) * (w 0 * w 2) + ((43 / 16000 : ℝ) * (w 0 * w 3) + (61 / 16000 : ℝ) * (w 0 * w 4))) + ((63 / 16000 : ℝ) * (w 0 * w 5) + ((79 / 16000 : ℝ) * (w 0 * w 6) + (51 / 16000 : ℝ) * (w 0 * w 7)))))))) + (((((((73 / 16000 : ℝ) * (w 0 * w 8) + (31 / 16000 : ℝ) * (w 0 * w 9)) + ((63 / 16000 : ℝ) * (w 0 * w 10) + ((37 / 16000 : ℝ) * (w 0 * w 11) + (63 / 16000 : ℝ) * (w 0 * w 12)))) + (((69 / 32000 : ℝ) * (w 1 * w 1) + (61 / 16000 : ℝ) * (w 1 * w 2)) + ((11 / 3200 : ℝ) * (w 1 * w 3) + ((41 / 16000 : ℝ) * (w 1 * w 4) + (59 / 16000 : ℝ) * (w 1 * w 5))))) + ((((43 / 16000 : ℝ) * (w 1 * w 6) + (63 / 16000 : ℝ) * (w 1 * w 7)) + ((37 / 16000 : ℝ) * (w 1 * w 8) + ((43 / 16000 : ℝ) * (w 1 * w 9) + (43 / 16000 : ℝ) * (w 1 * w 10)))) + (((49 / 16000 : ℝ) * (w 1 * w 11) + (59 / 16000 : ℝ) * (w 1 * w 12)) + ((337 / 6400 : ℝ) * (w 2 * w 2) + ((79 / 16000 : ℝ) * (w 2 * w 3) + (49 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((51 / 16000 : ℝ) * (w 2 * w 5) + (7 / 3200 : ℝ) * (w 2 * w 6)) + ((6007 / 16000 : ℝ) * (w 2 * w 7) + ((429 / 16000 : ℝ) * (w 2 * w 8) + (51 / 16000 : ℝ) * (w 2 * w 9)))) + (((1347 / 16000 : ℝ) * (w 2 * w 10) + (57 / 16000 : ℝ) * (w 2 * w 11)) + ((67 / 16000 : ℝ) * (w 2 * w 12) + ((73 / 32000 : ℝ) * (w 3 * w 3) + (59 / 16000 : ℝ) * (w 3 * w 4))))) + ((((9 / 3200 : ℝ) * (w 3 * w 5) + (29 / 16000 : ℝ) * (w 3 * w 6)) + ((13 / 3200 : ℝ) * (w 3 * w 7) + ((39 / 16000 : ℝ) * (w 3 * w 8) + (61 / 16000 : ℝ) * (w 3 * w 9)))) + (((61 / 16000 : ℝ) * (w 3 * w 10) + ((51 / 16000 : ℝ) * (w 3 * w 11) + (61 / 16000 : ℝ) * (w 3 * w 12))) + ((9 / 6400 : ℝ) * (w 4 * w 4) + ((31 / 16000 : ℝ) * (w 4 * w 5) + (47 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((51 / 16000 : ℝ) * (w 4 * w 7) + (57 / 16000 : ℝ) * (w 4 * w 8)) + ((79 / 16000 : ℝ) * (w 4 * w 9) + ((47 / 16000 : ℝ) * (w 4 * w 10) + (69 / 16000 : ℝ) * (w 4 * w 11)))) + (((47 / 16000 : ℝ) * (w 4 * w 12) + (49 / 32000 : ℝ) * (w 5 * w 5)) + ((13 / 3200 : ℝ) * (w 5 * w 6) + ((69 / 16000 : ℝ) * (w 5 * w 7) + (347 / 16000 : ℝ) * (w 5 * w 8))))) + ((((81 / 16000 : ℝ) * (w 5 * w 9) + (49 / 16000 : ℝ) * (w 5 * w 10)) + ((71 / 16000 : ℝ) * (w 5 * w 11) + ((33 / 16000 : ℝ) * (w 5 * w 12) + (81 / 32000 : ℝ) * (w 6 * w 6)))) + (((53 / 16000 : ℝ) * (w 6 * w 7) + ((3 / 640 : ℝ) * (w 6 * w 8) + (49 / 16000 : ℝ) * (w 6 * w 9))) + ((49 / 16000 : ℝ) * (w 6 * w 10) + ((71 / 16000 : ℝ) * (w 6 * w 11) + (49 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((57 / 32000 : ℝ) * (w 7 * w 7) + (47 / 16000 : ℝ) * (w 7 * w 8)) + ((69 / 16000 : ℝ) * (w 7 * w 9) + ((53 / 16000 : ℝ) * (w 7 * w 10) + (43 / 16000 : ℝ) * (w 7 * w 11)))) + (((37 / 16000 : ℝ) * (w 7 * w 12) + (69 / 32000 : ℝ) * (w 8 * w 8)) + ((43 / 16000 : ℝ) * (w 8 * w 9) + ((59 / 16000 : ℝ) * (w 8 * w 10) + (13 / 3200 : ℝ) * (w 8 * w 11))))) + ((((59 / 16000 : ℝ) * (w 8 * w 12) + (49 / 32000 : ℝ) * (w 9 * w 9)) + ((13 / 3200 : ℝ) * (w 9 * w 10) + ((23 / 16000 : ℝ) * (w 9 * w 11) + (49 / 16000 : ℝ) * (w 9 * w 12)))) + (((49 / 32000 : ℝ) * (w 10 * w 10) + ((71 / 16000 : ℝ) * (w 10 * w 11) + (49 / 16000 : ℝ) * (w 10 * w 12))) + ((29 / 32000 : ℝ) * (w 11 * w 11) + ((71 / 16000 : ℝ) * (w 11 * w 12) + (49 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h14)) (mul_nonneg (by norm_num) (mul_nonneg h2 h18))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h21)) (mul_nonneg (by norm_num) (mul_nonneg h2 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h26)) (mul_nonneg (by norm_num) (mul_nonneg h2 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h31)) (mul_nonneg (by norm_num) (mul_nonneg h3 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (mul_nonneg (by norm_num) (mul_nonneg h5 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h31)) (mul_nonneg (by norm_num) (mul_nonneg h5 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h15)) (mul_nonneg (by norm_num) (mul_nonneg h10 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h42)) (mul_nonneg (by norm_num) (mul_nonneg h11 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h23)) (mul_nonneg (by norm_num) (mul_nonneg h14 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h37)) (mul_nonneg (by norm_num) (mul_nonneg h14 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h42)) (mul_nonneg (by norm_num) (mul_nonneg h21 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h24)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h26)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h45)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h30)) (mul_nonneg (by norm_num) (mul_nonneg h26 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h45)) (mul_nonneg (by norm_num) (mul_nonneg h30 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h45)) (mul_nonneg (by norm_num) (mul_nonneg h37 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h45 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, take105_0, take105_1, take105_2, take105_3, take105_4, take105_5, take105_6, take105_7, take105_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take105_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take105_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take105_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take105_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take105_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take105_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take105_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take105_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take105_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell105
end E128Session82f0.QFull
