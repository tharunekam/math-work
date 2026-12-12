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

def take110_0 (w : W) : W := fun i => match i.val with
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

def take110_1 (w : W) : W := fun i => match i.val with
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

def take110_2 (w : W) : W := fun i => match i.val with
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

def take110_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take110_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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
  | _ => 0

def take110_5 (w : W) : W := fun i => match i.val with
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

def take110_6 (w : W) : W := fun i => match i.val with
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

def take110_7 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take110_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take110_9 (w : W) : W := fun i => match i.val with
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

def take110_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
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

def take110_11 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell110 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (_h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ (-(cut108 w)))
    (_h42 : 0 ≤ cut110 w)
    (h43 : 0 ≤ (-(cut111 w)))
    (h44 : 0 ≤ cut112 w)
    (h45 : 0 ≤ (-(cut113 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + ((1 / 2 : ℝ) * (f4 w) + (1 / 2 : ℝ) * (f5 w))) + ((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * ((-(cut88 w))) + (1 / 2 : ℝ) * (w 5)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut112 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap0 : ∀ i, 0 ≤ take110_0 w i ∧ take110_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take110_0 w) = mass w / 2 := by
    norm_num [mass, take110_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((1 / 11 : ℝ) * (f2 w) + (3 / 11 : ℝ) * (f6 w)) + ((7 / 11 : ℝ) * (f10 w) + ((2 / 11 : ℝ) * (f12 w) + (2 / 11 : ℝ) * (f16 w)))) + (((2 / 11 : ℝ) * (f18 w) + ((1 / 11 : ℝ) * (f20 w) + (2 / 11 : ℝ) * (cut84 w))) + ((4 / 11 : ℝ) * ((-(cut111 w))) + ((9 / 11 : ℝ) * (cut112 w) + (1 / 88 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut88 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap1 : ∀ i, 0 ≤ take110_1 w i ∧ take110_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take110_1 w) = mass w / 2 := by
    norm_num [mass, take110_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap2 : ∀ i, 0 ≤ take110_2 w i ∧ take110_2 w i ≤ w i := by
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
  have mass2 : mass (take110_2 w) = mass w / 2 := by
    norm_num [mass, take110_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut112 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f10 w)) + ((1 / 4 : ℝ) * (f13 w) + ((1 / 4 : ℝ) * (f18 w) + (1 / 4 : ℝ) * (f20 w)))) + (((-(cut88 w)) + (1 / 4 : ℝ) * (cut107 w)) + ((1 / 2 : ℝ) * ((-(cut111 w))) + ((1 / 2 : ℝ) * (w 0) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap3 : ∀ i, 0 ≤ take110_3 w i ∧ take110_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take110_3 w) = mass w / 2 := by
    norm_num [mass, take110_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap4 : ∀ i, 0 ≤ take110_4 w i ∧ take110_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take110_4 w) = mass w / 2 := by
    norm_num [mass, take110_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap5 : ∀ i, 0 ≤ take110_5 w i ∧ take110_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take110_5 w) = mass w / 2 := by
    norm_num [mass, take110_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap6 : ∀ i, 0 ≤ take110_6 w i ∧ take110_6 w i ≤ w i := by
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
  have mass6 : mass (take110_6 w) = mass w / 2 := by
    norm_num [mass, take110_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi7 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap7 : ∀ i, 0 ≤ take110_7 w i ∧ take110_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take110_7 w) = mass w / 2 := by
    norm_num [mass, take110_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 4 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f10 w)) + ((1 / 4 : ℝ) * (f13 w) + ((1 / 4 : ℝ) * (f18 w) + (1 / 4 : ℝ) * (f20 w)))) + (((-(cut88 w)) + (1 / 4 : ℝ) * (cut107 w)) + ((1 / 2 : ℝ) * ((-(cut111 w))) + ((1 / 2 : ℝ) * (w 0) + (1 / 32 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut112 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap8 : ∀ i, 0 ≤ take110_8 w i ∧ take110_8 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take110_8 w) = mass w / 2 := by
    norm_num [mass, take110_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi9 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap9 : ∀ i, 0 ≤ take110_9 w i ∧ take110_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take110_9 w) = mass w / 2 := by
    norm_num [mass, take110_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi10 : 0 ≤ w 2 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut110 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap10 : ∀ i, 0 ≤ take110_10 w i ∧ take110_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take110_10 w) = mass w / 2 := by
    norm_num [mass, take110_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut113 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi11 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap11 : ∀ i, 0 ≤ take110_11 w i ∧ take110_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take110_11 w) = mass w / 2 := by
    norm_num [mass, take110_11] ; ring
  have square0 : 0 ≤ (17 / 25000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 7 * (w 2))) + ((-8) * (w 3) + ((-4) * (w 5) + 8 * (w 6)))) + ((w 7 + ((-7) * (w 8) + 2 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((12109 / 100000 : ℝ) * (energy (take110_0 w)) + ((3679 / 100000 : ℝ) * (energy (take110_1 w)) + (1849 / 50000 : ℝ) * (energy (take110_2 w)))) + ((529 / 20000 : ℝ) * (energy (take110_3 w)) + ((5159 / 25000 : ℝ) * (energy (take110_4 w)) + (2413 / 100000 : ℝ) * (energy (take110_5 w))))) + (((6873 / 50000 : ℝ) * (energy (take110_6 w)) + ((1289 / 20000 : ℝ) * (energy (take110_7 w)) + (1593 / 20000 : ℝ) * (energy (take110_8 w)))) + ((1607 / 100000 : ℝ) * (energy (take110_9 w)) + ((2247 / 100000 : ℝ) * (energy (take110_10 w)) + (2281 / 10000 : ℝ) * (energy (take110_11 w)))))) := by
    calc
      0 ≤ ((((((((21269 / 100000 : ℝ) * ((w 0) * ((-(cut88 w)))) + (477 / 3125 : ℝ) * ((w 0) * (cut112 w))) + ((14849 / 100000 : ℝ) * ((w 2) * (f20 w)) + ((1217 / 20000 : ℝ) * ((w 3) * ((-(cut88 w)))) + (157 / 50000 : ℝ) * ((w 5) * (f6 w))))) + (((19869 / 100000 : ℝ) * ((w 5) * (f14 w)) + (1457 / 20000 : ℝ) * ((w 5) * (f18 w))) + ((4911 / 50000 : ℝ) * ((w 5) * ((-(cut45 w)))) + ((19 / 80 : ℝ) * ((w 5) * (cut107 w)) + (13321 / 100000 : ℝ) * ((w 5) * (cut112 w)))))) + ((((4333 / 100000 : ℝ) * ((w 5) * ((-(cut113 w)))) + (9153 / 50000 : ℝ) * ((f1 w) * (f20 w))) + ((2331 / 5000 : ℝ) * ((f2 w) * (f2 w)) + ((19697 / 100000 : ℝ) * ((f2 w) * (f6 w)) + (281 / 6250 : ℝ) * ((f2 w) * (f8 w))))) + (((1781 / 25000 : ℝ) * ((f2 w) * (f9 w)) + ((25997 / 50000 : ℝ) * ((f2 w) * (f10 w)) + (20583 / 50000 : ℝ) * ((f2 w) * (f16 w)))) + ((4779 / 25000 : ℝ) * ((f2 w) * (f18 w)) + ((19121 / 100000 : ℝ) * ((f2 w) * (f19 w)) + (12151 / 50000 : ℝ) * ((f2 w) * ((-(cut88 w))))))))) + (((((23679 / 100000 : ℝ) * ((f2 w) * ((-(cut108 w)))) + (1141 / 5000 : ℝ) * ((f2 w) * ((-(cut111 w))))) + ((9573 / 50000 : ℝ) * ((f2 w) * (cut112 w)) + ((7919 / 100000 : ℝ) * ((f3 w) * (f14 w)) + (169 / 3125 : ℝ) * ((f3 w) * (f19 w))))) + (((10713 / 100000 : ℝ) * ((f3 w) * (f20 w)) + (13381 / 50000 : ℝ) * ((f5 w) * (f6 w))) + ((2563 / 50000 : ℝ) * ((f5 w) * (f19 w)) + ((30393 / 100000 : ℝ) * ((f5 w) * (f20 w)) + (1353 / 25000 : ℝ) * ((f6 w) * (f6 w)))))) + ((((889 / 12500 : ℝ) * ((f6 w) * (f16 w)) + (241 / 2000 : ℝ) * ((f6 w) * (f20 w))) + ((211 / 25000 : ℝ) * ((f6 w) * ((-(cut45 w)))) + ((2169 / 12500 : ℝ) * ((f6 w) * (cut107 w)) + (18999 / 100000 : ℝ) * ((f6 w) * ((-(cut113 w))))))) + (((471 / 25000 : ℝ) * ((f8 w) * (f18 w)) + ((753 / 50000 : ℝ) * ((f10 w) * (f12 w)) + (5361 / 100000 : ℝ) * ((f10 w) * (f14 w)))) + ((1297 / 20000 : ℝ) * ((f10 w) * (f15 w)) + ((159 / 5000 : ℝ) * ((f10 w) * (f20 w)) + (3387 / 50000 : ℝ) * ((f10 w) * (cut107 w)))))))) + ((((((1209 / 4000 : ℝ) * ((f10 w) * (cut112 w)) + (4857 / 100000 : ℝ) * ((f10 w) * ((-(cut113 w))))) + ((29 / 6250 : ℝ) * ((f12 w) * (cut84 w)) + ((12051 / 100000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (271 / 12500 : ℝ) * ((f14 w) * (f16 w))))) + (((15409 / 100000 : ℝ) * ((f14 w) * (cut84 w)) + (1867 / 20000 : ℝ) * ((f14 w) * ((-(cut111 w))))) + ((433 / 10000 : ℝ) * ((f15 w) * (f18 w)) + ((1371 / 50000 : ℝ) * ((f15 w) * ((-(cut88 w)))) + (28 / 3125 : ℝ) * ((f16 w) * (f20 w)))))) + ((((9857 / 100000 : ℝ) * ((f18 w) * (f19 w)) + (11019 / 50000 : ℝ) * ((f18 w) * ((-(cut88 w))))) + ((2813 / 100000 : ℝ) * ((f18 w) * (cut107 w)) + ((6949 / 50000 : ℝ) * ((f18 w) * (cut112 w)) + (1871 / 20000 : ℝ) * ((f19 w) * ((-(cut45 w))))))) + (((1361 / 25000 : ℝ) * ((f19 w) * ((-(cut88 w)))) + ((2733 / 20000 : ℝ) * ((f19 w) * ((-(cut108 w)))) + (8467 / 50000 : ℝ) * ((f19 w) * (cut112 w)))) + ((53 / 10000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((1617 / 50000 : ℝ) * ((f20 w) * ((-(cut76 w)))) + (4089 / 100000 : ℝ) * ((f20 w) * (cut84 w))))))) + (((((1401 / 12500 : ℝ) * ((f20 w) * ((-(cut88 w)))) + (7069 / 50000 : ℝ) * ((f20 w) * ((-(cut108 w))))) + ((261 / 25000 : ℝ) * (((-(cut45 w))) * (cut84 w)) + ((4557 / 100000 : ℝ) * (((-(cut45 w))) * ((-(cut88 w)))) + (1283 / 20000 : ℝ) * (((-(cut45 w))) * ((-(cut108 w))))))) + (((461 / 100000 : ℝ) * ((cut84 w) * (cut84 w)) + (21 / 1250 : ℝ) * (((-(cut85 w))) * ((-(cut88 w))))) + ((1283 / 12500 : ℝ) * (((-(cut88 w))) * (cut107 w)) + ((9261 / 100000 : ℝ) * (((-(cut88 w))) * (cut112 w)) + (4167 / 50000 : ℝ) * (((-(cut88 w))) * ((-(cut113 w)))))))) + ((((9429 / 50000 : ℝ) * ((cut107 w) * (cut107 w)) + (1547 / 6250 : ℝ) * ((cut107 w) * ((-(cut113 w))))) + ((213 / 6250 : ℝ) * (((-(cut108 w))) * ((-(cut108 w)))) + ((993 / 12500 : ℝ) * (((-(cut108 w))) * (cut112 w)) + (17 / 25000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 7 * (w 2))) + ((-8) * (w 3) + ((-4) * (w 5) + 8 * (w 6)))) + ((w 7 + ((-7) * (w 8) + 2 * (w 9))) + (2 * (w 10) + ((-5) * (w 11) + 2 * (w 12)))))) ^ 2)))) + (((139 / 400000 : ℝ) * (w 0 * w 0) + ((129 / 400000 : ℝ) * (w 0 * w 1) + (127 / 200000 : ℝ) * (w 0 * w 2))) + ((107 / 800000 : ℝ) * (w 0 * w 3) + ((13 / 32000 : ℝ) * (w 0 * w 4) + (27 / 100000 : ℝ) * (w 0 * w 5)))))))) + (((((((543 / 800000 : ℝ) * (w 0 * w 6) + (7 / 16000 : ℝ) * (w 0 * w 7)) + ((33 / 160000 : ℝ) * (w 0 * w 8) + ((97 / 200000 : ℝ) * (w 0 * w 9) + (47 / 100000 : ℝ) * (w 0 * w 10)))) + (((203 / 800000 : ℝ) * (w 0 * w 11) + (381 / 800000 : ℝ) * (w 0 * w 12)) + ((9 / 40000 : ℝ) * (w 1 * w 1) + ((1 / 3200 : ℝ) * (w 1 * w 2) + (401 / 800000 : ℝ) * (w 1 * w 3))))) + ((((331 / 800000 : ℝ) * (w 1 * w 4) + (183 / 400000 : ℝ) * (w 1 * w 5)) + ((49 / 160000 : ℝ) * (w 1 * w 6) + ((81 / 200000 : ℝ) * (w 1 * w 7) + (411 / 800000 : ℝ) * (w 1 * w 8)))) + (((157 / 400000 : ℝ) * (w 1 * w 9) + ((159 / 400000 : ℝ) * (w 1 * w 10) + (77 / 160000 : ℝ) * (w 1 * w 11))) + ((307 / 800000 : ℝ) * (w 1 * w 12) + ((123 / 400000 : ℝ) * (w 2 * w 2) + (147 / 800000 : ℝ) * (w 2 * w 3)))))) + (((((333 / 800000 : ℝ) * (w 2 * w 4) + (31 / 100000 : ℝ) * (w 2 * w 5)) + ((519 / 800000 : ℝ) * (w 2 * w 6) + ((183 / 400000 : ℝ) * (w 2 * w 7) + (157 / 800000 : ℝ) * (w 2 * w 8)))) + (((93 / 200000 : ℝ) * (w 2 * w 9) + (3 / 6250 : ℝ) * (w 2 * w 10)) + ((203 / 800000 : ℝ) * (w 2 * w 11) + ((381 / 800000 : ℝ) * (w 2 * w 12) + (269 / 800000 : ℝ) * (w 3 * w 3))))) + ((((83 / 200000 : ℝ) * (w 3 * w 4) + (2631 / 32000 : ℝ) * (w 3 * w 5)) + ((63 / 400000 : ℝ) * (w 3 * w 6) + ((309 / 800000 : ℝ) * (w 3 * w 7) + (127 / 200000 : ℝ) * (w 3 * w 8)))) + (((11 / 32000 : ℝ) * (w 3 * w 9) + ((279 / 800000 : ℝ) * (w 3 * w 10) + (229 / 400000 : ℝ) * (w 3 * w 11))) + ((69 / 200000 : ℝ) * (w 3 * w 12) + ((167 / 800000 : ℝ) * (w 4 * w 4) + (69 / 160000 : ℝ) * (w 4 * w 5))))))) + ((((((43 / 100000 : ℝ) * (w 4 * w 6) + (327 / 800000 : ℝ) * (w 4 * w 7)) + ((167 / 400000 : ℝ) * (w 4 * w 8) + ((13 / 32000 : ℝ) * (w 4 * w 9) + (329 / 800000 : ℝ) * (w 4 * w 10)))) + (((81 / 200000 : ℝ) * (w 4 * w 11) + (163 / 400000 : ℝ) * (w 4 * w 12)) + ((97 / 400000 : ℝ) * (w 5 * w 5) + ((227 / 800000 : ℝ) * (w 5 * w 6) + (157 / 400000 : ℝ) * (w 5 * w 7))))) + ((((417 / 800000 : ℝ) * (w 5 * w 8) + (39 / 100000 : ℝ) * (w 5 * w 9)) + ((77 / 200000 : ℝ) * (w 5 * w 10) + ((391 / 800000 : ℝ) * (w 5 * w 11) + (61 / 160000 : ℝ) * (w 5 * w 12)))) + (((273 / 800000 : ℝ) * (w 6 * w 6) + ((353 / 800000 : ℝ) * (w 6 * w 7) + (9 / 50000 : ℝ) * (w 6 * w 8))) + ((391 / 800000 : ℝ) * (w 6 * w 9) + ((387 / 800000 : ℝ) * (w 6 * w 10) + (99 / 400000 : ℝ) * (w 6 * w 11)))))) + (((((3 / 6250 : ℝ) * (w 6 * w 12) + (21 / 100000 : ℝ) * (w 7 * w 7)) + ((59 / 160000 : ℝ) * (w 7 * w 8) + ((171 / 400000 : ℝ) * (w 7 * w 9) + (33 / 80000 : ℝ) * (w 7 * w 10)))) + (((317 / 800000 : ℝ) * (w 7 * w 11) + ((67 / 160000 : ℝ) * (w 7 * w 12) + (51 / 160000 : ℝ) * (w 8 * w 8))) + ((57 / 160000 : ℝ) * (w 8 * w 9) + ((281 / 800000 : ℝ) * (w 8 * w 10) + (113 / 200000 : ℝ) * (w 8 * w 11))))) + ((((139 / 400000 : ℝ) * (w 8 * w 12) + (83 / 400000 : ℝ) * (w 9 * w 9)) + ((43 / 100000 : ℝ) * (w 9 * w 10) + ((299 / 800000 : ℝ) * (w 9 * w 11) + (341 / 800000 : ℝ) * (w 9 * w 12)))) + (((17 / 80000 : ℝ) * (w 10 * w 10) + ((59 / 160000 : ℝ) * (w 10 * w 11) + (69 / 160000 : ℝ) * (w 10 * w 12))) + ((213 / 800000 : ℝ) * (w 11 * w 11) + ((3 / 8000 : ℝ) * (w 11 * w 12) + (7 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h39)) (mul_nonneg (by norm_num) (mul_nonneg h5 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h40)) (mul_nonneg (by norm_num) (mul_nonneg h5 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h45)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h27)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h45))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h37)) (mul_nonneg (by norm_num) (mul_nonneg h27 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (mul_nonneg (by norm_num) (mul_nonneg h29 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h44)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h41)) (mul_nonneg (by norm_num) (mul_nonneg h32 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h36)) (mul_nonneg (by norm_num) (mul_nonneg h33 h37))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (mul_nonneg (by norm_num) (mul_nonneg h35 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h38 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h44)) (mul_nonneg (by norm_num) (mul_nonneg h39 h45)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h44)) square0))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113, take110_0, take110_1, take110_2, take110_3, take110_4, take110_5, take110_6, take110_7, take110_8, take110_9, take110_10, take110_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take110_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take110_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take110_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take110_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take110_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take110_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take110_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take110_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take110_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take110_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take110_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take110_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell110
end E128Session82f0.QFull
