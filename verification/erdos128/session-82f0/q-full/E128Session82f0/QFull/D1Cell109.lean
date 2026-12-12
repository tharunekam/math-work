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

def take109_0 (w : W) : W := fun i => match i.val with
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

def take109_1 (w : W) : W := fun i => match i.val with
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

def take109_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 11)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take109_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => mass w / 2 - ((w 0 + (w 5 + w 7)) + (w 8 + (w 10 + w 11)))
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take109_4 (w : W) : W := fun i => match i.val with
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

def take109_5 (w : W) : W := fun i => match i.val with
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

def take109_6 (w : W) : W := fun i => match i.val with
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

def take109_7 (w : W) : W := fun i => match i.val with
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

def take109_8 (w : W) : W := fun i => match i.val with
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

def take109_9 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take109_10 (w : W) : W := fun i => match i.val with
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

def take109_11 (w : W) : W := fun i => match i.val with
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

theorem cell109 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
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
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (_h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ cut107 w)
    (h41 : 0 ≤ (-(cut108 w)))
    (h42 : 0 ≤ cut110 w)
    (_h43 : 0 ≤ (-(cut111 w)))
    (h44 : 0 ≤ cut112 w)
    (h45 : 0 ≤ cut113 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + w 11)) := by
    calc
      0 ≤ (f7 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + w 11))) := by
    calc
      0 ≤ cut113 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap0 : ∀ i, 0 ≤ take109_0 w i ∧ take109_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take109_0 w) = mass w / 2 := by
    norm_num [mass, take109_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f10 w)) + ((1 / 2 : ℝ) * (f11 w) + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * ((-(cut88 w))) + (1 / 2 : ℝ) * (cut112 w)) + ((1 / 2 : ℝ) * (cut113 w) + (1 / 2 : ℝ) * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap1 : ∀ i, 0 ≤ take109_1 w i ∧ take109_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take109_1 w) = mass w / 2 := by
    norm_num [mass, take109_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f6 w) + (2 / 3 : ℝ) * (f10 w)) + ((1 / 3 : ℝ) * (f12 w) + (1 / 3 : ℝ) * (f16 w))) + (((-(cut88 w)) + (-(cut108 w))) + ((2 / 3 : ℝ) * (cut112 w) + ((1 / 3 : ℝ) * (cut113 w) + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap2 : ∀ i, 0 ≤ take109_2 w i ∧ take109_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take109_2 w) = mass w / 2 := by
    norm_num [mass, take109_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (((f6 w + 2 * (f7 w)) + (f14 w + f20 w)) + (((-(cut45 w)) + (-(cut88 w))) + (cut112 w + 2 * (cut113 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi3 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 5 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut107 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap3 : ∀ i, 0 ≤ take109_3 w i ∧ take109_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take109_3 w) = mass w / 2 := by
    norm_num [mass, take109_3] ; ring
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
  have cap4 : ∀ i, 0 ≤ take109_4 w i ∧ take109_4 w i ≤ w i := by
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
  have mass4 : mass (take109_4 w) = mass w / 2 := by
    norm_num [mass, take109_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 9 + (w 10 + w 11))) := by
    calc
      0 ≤ (((1 / 3 : ℝ) * (f6 w) + ((2 / 3 : ℝ) * (f10 w) + (1 / 3 : ℝ) * (f19 w))) + ((1 / 3 : ℝ) * (f20 w) + ((1 / 3 : ℝ) * ((-(cut108 w))) + (2 / 3 : ℝ) * (cut113 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 9 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap5 : ∀ i, 0 ≤ take109_5 w i ∧ take109_5 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take109_5 w) = mass w / 2 := by
    norm_num [mass, take109_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f10 w))) + ((1 / 2 : ℝ) * (f19 w) + ((1 / 2 : ℝ) * (f20 w) + cut113 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap6 : ∀ i, 0 ≤ take109_6 w i ∧ take109_6 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take109_6 w) = mass w / 2 := by
    norm_num [mass, take109_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut113 w + (w 2 + w 3)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap7 : ∀ i, 0 ≤ take109_7 w i ∧ take109_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take109_7 w) = mass w / 2 := by
    norm_num [mass, take109_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f6 w + 2 * (f14 w)) + (f17 w + (cut112 w + cut113 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi8 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + w 1) + (w 5 + (w 8 + w 12)))) := by
    calc
      0 ≤ (cut113 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap8 : ∀ i, 0 ≤ take109_8 w i ∧ take109_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take109_8 w) = mass w / 2 := by
    norm_num [mass, take109_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f6 w + (f7 w + f14 w)) + (f19 w + (cut107 w + cut113 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 1 + w 5) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + (2 * (f7 w) + f12 w)) + (f20 w + ((-(cut88 w)) + 2 * (cut113 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap9 : ∀ i, 0 ≤ take109_9 w i ∧ take109_9 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take109_9 w) = mass w / 2 := by
    norm_num [mass, take109_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut108 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap10 : ∀ i, 0 ≤ take109_10 w i ∧ take109_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take109_10 w) = mass w / 2 := by
    norm_num [mass, take109_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * (f13 w) + (1 / 2 : ℝ) * (f16 w))) + (((1 / 2 : ℝ) * (f18 w) + (1 / 2 : ℝ) * ((-(cut88 w)))) + ((1 / 2 : ℝ) * (cut112 w) + (1 / 2 : ℝ) * (cut113 w)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have hi11 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut88 w)) + (cut110 w + cut112 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113] ; ring
  have cap11 : ∀ i, 0 ≤ take109_11 w i ∧ take109_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take109_11 w) = mass w / 2 := by
    norm_num [mass, take109_11] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((87 / 500 : ℝ) * (energy (take109_0 w)) + ((21 / 100 : ℝ) * (energy (take109_1 w)) + (1 / 250 : ℝ) * (energy (take109_2 w)))) + ((1 / 200 : ℝ) * (energy (take109_3 w)) + ((191 / 1000 : ℝ) * (energy (take109_4 w)) + (33 / 1000 : ℝ) * (energy (take109_5 w))))) + (((43 / 500 : ℝ) * (energy (take109_6 w)) + ((7 / 500 : ℝ) * (energy (take109_7 w)) + (73 / 1000 : ℝ) * (energy (take109_8 w)))) + ((37 / 500 : ℝ) * (energy (take109_9 w)) + ((9 / 500 : ℝ) * (energy (take109_10 w)) + (59 / 500 : ℝ) * (energy (take109_11 w)))))) := by
    calc
      0 ≤ ((((((((73 / 1000 : ℝ) * ((w 1) * (cut113 w)) + (63 / 250 : ℝ) * ((w 5) * (f12 w))) + ((3 / 200 : ℝ) * ((w 5) * (f14 w)) + ((93 / 1000 : ℝ) * ((w 5) * (cut107 w)) + (11 / 200 : ℝ) * ((w 5) * (cut112 w))))) + (((1 / 5 : ℝ) * ((w 5) * (cut113 w)) + (53 / 1000 : ℝ) * ((w 7) * ((-(cut88 w))))) + ((53 / 1000 : ℝ) * ((w 8) * (cut113 w)) + ((103 / 250 : ℝ) * ((w 11) * (cut113 w)) + (87 / 1000 : ℝ) * ((f0 w) * (f20 w)))))) + ((((49 / 250 : ℝ) * ((f1 w) * (f20 w)) + (7 / 125 : ℝ) * ((f1 w) * (cut107 w))) + ((129 / 1000 : ℝ) * ((f2 w) * (f2 w)) + ((33 / 250 : ℝ) * ((f2 w) * (f6 w)) + (279 / 1000 : ℝ) * ((f2 w) * (f10 w))))) + (((67 / 1000 : ℝ) * ((f2 w) * (f12 w)) + (87 / 250 : ℝ) * ((f2 w) * (f16 w))) + ((7 / 125 : ℝ) * ((f2 w) * (f18 w)) + ((31 / 1000 : ℝ) * ((f2 w) * ((-(cut45 w)))) + (9 / 250 : ℝ) * ((f2 w) * (cut107 w))))))) + (((((63 / 1000 : ℝ) * ((f5 w) * (f20 w)) + (36 / 125 : ℝ) * ((f6 w) * (f6 w))) + ((9 / 125 : ℝ) * ((f6 w) * (f16 w)) + ((27 / 125 : ℝ) * ((f6 w) * (f20 w)) + (49 / 250 : ℝ) * ((f6 w) * ((-(cut45 w))))))) + (((219 / 1000 : ℝ) * ((f6 w) * ((-(cut88 w)))) + (119 / 500 : ℝ) * ((f6 w) * (cut112 w))) + ((127 / 500 : ℝ) * ((f7 w) * (f7 w)) + ((11 / 500 : ℝ) * ((f7 w) * (f14 w)) + (3 / 200 : ℝ) * ((f7 w) * (f19 w)))))) + ((((23 / 250 : ℝ) * ((f7 w) * (f20 w)) + (51 / 500 : ℝ) * ((f7 w) * (cut107 w))) + ((469 / 1000 : ℝ) * ((f7 w) * ((-(cut108 w)))) + ((117 / 500 : ℝ) * ((f7 w) * (cut113 w)) + (81 / 1000 : ℝ) * ((f8 w) * ((-(cut88 w))))))) + (((11 / 40 : ℝ) * ((f9 w) * (cut107 w)) + (13 / 500 : ℝ) * ((f10 w) * (f10 w))) + ((57 / 1000 : ℝ) * ((f10 w) * (f20 w)) + ((13 / 250 : ℝ) * ((f10 w) * ((-(cut88 w)))) + (351 / 1000 : ℝ) * ((f10 w) * (cut107 w)))))))) + ((((((157 / 1000 : ℝ) * ((f10 w) * (cut112 w)) + (37 / 250 : ℝ) * ((f10 w) * (cut113 w))) + ((31 / 1000 : ℝ) * ((f11 w) * (cut113 w)) + ((1 / 100 : ℝ) * ((f12 w) * (f12 w)) + (1 / 500 : ℝ) * ((f12 w) * ((-(cut88 w))))))) + (((101 / 1000 : ℝ) * ((f12 w) * (cut112 w)) + (181 / 1000 : ℝ) * ((f13 w) * (f14 w))) + ((7 / 125 : ℝ) * ((f13 w) * ((-(cut45 w)))) + ((13 / 200 : ℝ) * ((f13 w) * ((-(cut88 w)))) + (27 / 200 : ℝ) * ((f14 w) * (f20 w)))))) + ((((71 / 500 : ℝ) * ((f14 w) * ((-(cut88 w)))) + (181 / 1000 : ℝ) * ((f15 w) * (f18 w))) + ((7 / 250 : ℝ) * ((f15 w) * (cut107 w)) + ((1 / 100 : ℝ) * ((f15 w) * (cut112 w)) + (49 / 250 : ℝ) * ((f16 w) * ((-(cut45 w))))))) + (((13 / 125 : ℝ) * ((f17 w) * (cut113 w)) + (7 / 250 : ℝ) * ((f18 w) * (f18 w))) + ((133 / 1000 : ℝ) * ((f18 w) * (f20 w)) + ((13 / 200 : ℝ) * ((f18 w) * ((-(cut88 w)))) + (293 / 1000 : ℝ) * ((f19 w) * ((-(cut45 w))))))))) + (((((47 / 500 : ℝ) * ((f19 w) * (cut112 w)) + (1 / 500 : ℝ) * ((f19 w) * (cut113 w))) + ((189 / 1000 : ℝ) * ((f20 w) * ((-(cut88 w)))) + ((1 / 4 : ℝ) * ((f20 w) * ((-(cut108 w)))) + (103 / 1000 : ℝ) * ((f20 w) * (cut110 w))))) + (((49 / 1000 : ℝ) * ((f20 w) * (cut112 w)) + (33 / 250 : ℝ) * (((-(cut88 w))) * (cut107 w))) + ((107 / 1000 : ℝ) * (((-(cut88 w))) * ((-(cut108 w)))) + ((27 / 250 : ℝ) * (((-(cut88 w))) * (cut112 w)) + (12 / 125 : ℝ) * ((cut107 w) * (cut107 w)))))) + ((((129 / 1000 : ℝ) * ((cut107 w) * ((-(cut108 w)))) + (519 / 1000 : ℝ) * (((-(cut108 w))) * (cut113 w))) + ((29 / 16000 : ℝ) * (w 0 * w 0) + ((19 / 8000 : ℝ) * (w 0 * w 1) + (3 / 8000 : ℝ) * (w 0 * w 2)))) + (((1 / 500 : ℝ) * (w 0 * w 3) + ((1 / 500 : ℝ) * (w 0 * w 4) + (3 / 1600 : ℝ) * (w 0 * w 5))) + ((31 / 8000 : ℝ) * (w 0 * w 6) + ((7 / 8000 : ℝ) * (w 0 * w 7) + (31 / 8000 : ℝ) * (w 0 * w 8)))))))) + (((((((17 / 8000 : ℝ) * (w 0 * w 9) + (13 / 8000 : ℝ) * (w 0 * w 10)) + ((13 / 4000 : ℝ) * (w 0 * w 11) + ((17 / 8000 : ℝ) * (w 0 * w 12) + (9 / 16000 : ℝ) * (w 1 * w 1)))) + (((1 / 8000 : ℝ) * (w 1 * w 2) + (7 / 4000 : ℝ) * (w 1 * w 3)) + ((11 / 4000 : ℝ) * (w 1 * w 4) + ((29 / 8000 : ℝ) * (w 1 * w 5) + (29 / 8000 : ℝ) * (w 1 * w 6))))) + ((((29 / 8000 : ℝ) * (w 1 * w 7) + (21 / 8000 : ℝ) * (w 1 * w 8)) + ((3 / 1600 : ℝ) * (w 1 * w 9) + ((7 / 1600 : ℝ) * (w 1 * w 10) + (3 / 1000 : ℝ) * (w 1 * w 11)))) + (((31 / 8000 : ℝ) * (w 1 * w 12) + (1 / 640 : ℝ) * (w 2 * w 2)) + ((19 / 4000 : ℝ) * (w 2 * w 3) + ((19 / 4000 : ℝ) * (w 2 * w 4) + (29 / 8000 : ℝ) * (w 2 * w 5)))))) + (((((29 / 8000 : ℝ) * (w 2 * w 6) + (37 / 8000 : ℝ) * (w 2 * w 7)) + ((13 / 8000 : ℝ) * (w 2 * w 8) + ((23 / 8000 : ℝ) * (w 2 * w 9) + (7 / 1600 : ℝ) * (w 2 * w 10)))) + (((1 / 500 : ℝ) * (w 2 * w 11) + (31 / 8000 : ℝ) * (w 2 * w 12)) + ((7 / 3200 : ℝ) * (w 3 * w 3) + ((7 / 1600 : ℝ) * (w 3 * w 4) + (13 / 4000 : ℝ) * (w 3 * w 5))))) + ((((13 / 4000 : ℝ) * (w 3 * w 6) + (13 / 4000 : ℝ) * (w 3 * w 7)) + ((9 / 4000 : ℝ) * (w 3 * w 8) + ((1 / 400 : ℝ) * (w 3 * w 9) + (3 / 1000 : ℝ) * (w 3 * w 10)))) + (((13 / 8000 : ℝ) * (w 3 * w 11) + ((7 / 2000 : ℝ) * (w 3 * w 12) + (7 / 3200 : ℝ) * (w 4 * w 4))) + ((13 / 4000 : ℝ) * (w 4 * w 5) + ((9 / 4000 : ℝ) * (w 4 * w 6) + (13 / 4000 : ℝ) * (w 4 * w 7))))))) + ((((((9 / 4000 : ℝ) * (w 4 * w 8) + (1 / 400 : ℝ) * (w 4 * w 9)) + ((3 / 1000 : ℝ) * (w 4 * w 10) + ((13 / 8000 : ℝ) * (w 4 * w 11) + (7 / 2000 : ℝ) * (w 4 * w 12)))) + (((17 / 16000 : ℝ) * (w 5 * w 5) + (17 / 8000 : ℝ) * (w 5 * w 6)) + ((17 / 8000 : ℝ) * (w 5 * w 7) + ((1 / 320 : ℝ) * (w 5 * w 8) + (19 / 8000 : ℝ) * (w 5 * w 9))))) + ((((3 / 1600 : ℝ) * (w 5 * w 10) + (7 / 2000 : ℝ) * (w 5 * w 11)) + ((27 / 8000 : ℝ) * (w 5 * w 12) + ((17 / 16000 : ℝ) * (w 6 * w 6) + (17 / 8000 : ℝ) * (w 6 * w 7)))) + (((33 / 8000 : ℝ) * (w 6 * w 8) + (19 / 8000 : ℝ) * (w 6 * w 9)) + ((3 / 1600 : ℝ) * (w 6 * w 10) + ((7 / 2000 : ℝ) * (w 6 * w 11) + (27 / 8000 : ℝ) * (w 6 * w 12)))))) + (((((17 / 16000 : ℝ) * (w 7 * w 7) + (9 / 8000 : ℝ) * (w 7 * w 8)) + ((27 / 8000 : ℝ) * (w 7 * w 9) + ((3 / 1600 : ℝ) * (w 7 * w 10) + (1 / 400 : ℝ) * (w 7 * w 11)))) + (((27 / 8000 : ℝ) * (w 7 * w 12) + (33 / 16000 : ℝ) * (w 8 * w 8)) + ((19 / 8000 : ℝ) * (w 8 * w 9) + ((23 / 8000 : ℝ) * (w 8 * w 10) + (1 / 400 : ℝ) * (w 8 * w 11))))) + ((((19 / 8000 : ℝ) * (w 8 * w 12) + (21 / 16000 : ℝ) * (w 9 * w 9)) + ((1 / 320 : ℝ) * (w 9 * w 10) + ((3 / 800 : ℝ) * (w 9 * w 11) + (29 / 8000 : ℝ) * (w 9 * w 12)))) + (((13 / 16000 : ℝ) * (w 10 * w 10) + ((1 / 800 : ℝ) * (w 10 * w 11) + (17 / 8000 : ℝ) * (w 10 * w 12))) + ((23 / 16000 : ℝ) * (w 11 * w 11) + ((11 / 4000 : ℝ) * (w 11 * w 12) + (1 / 3200 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h45)) (mul_nonneg (by norm_num) (mul_nonneg h5 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h40)) (mul_nonneg (by norm_num) (mul_nonneg h5 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h45)) (mul_nonneg (by norm_num) (mul_nonneg h7 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h45)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (mul_nonneg (by norm_num) (mul_nonneg h19 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h45)) (mul_nonneg (by norm_num) (mul_nonneg h21 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h39)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h44)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h39)) (mul_nonneg (by norm_num) (mul_nonneg h27 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h39)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h44)) (mul_nonneg (by norm_num) (mul_nonneg h29 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h45)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h39)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (mul_nonneg (by norm_num) (mul_nonneg h32 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h41)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h44)) (mul_nonneg (by norm_num) (mul_nonneg h39 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h44)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h41 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut108, cut110, cut111, cut112, cut113, take109_0, take109_1, take109_2, take109_3, take109_4, take109_5, take109_6, take109_7, take109_8, take109_9, take109_10, take109_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take109_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take109_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take109_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take109_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take109_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take109_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take109_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take109_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take109_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take109_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take109_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take109_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell109
end E128Session82f0.QFull
