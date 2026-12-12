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

def take118_0 (w : W) : W := fun i => match i.val with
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

def take118_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take118_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take118_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take118_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))

def take118_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take118_6 (w : W) : W := fun i => match i.val with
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

def take118_7 (w : W) : W := fun i => match i.val with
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

def take118_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))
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

def take118_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 8 + w 10) + (w 11 + w 12)))
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => w 12

theorem cell118 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (_h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ (-(cut107 w)))
    (h41 : 0 ≤ (-(cut115 w))) : Good w := by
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
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f5 w) + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * ((-(cut115 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap0 : ∀ i, 0 ≤ take118_0 w i ∧ take118_0 w i ≤ w i := by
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
  have mass0 : mass (take118_0 w) = mass w / 2 := by
    norm_num [mass, take118_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f13 w)) + ((-(cut107 w)) + ((-(cut115 w)) + 2 * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f5 w + (f10 w + f11 w)) + (f14 w + (2 * ((-(cut115 w))) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap1 : ∀ i, 0 ≤ take118_1 w i ∧ take118_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take118_1 w) = mass w / 2 := by
    norm_num [mass, take118_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f13 w)) + ((-(cut107 w)) + ((-(cut115 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut88 w)) + (w 0 + w 3)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap2 : ∀ i, 0 ≤ take118_2 w i ∧ take118_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take118_2 w) = mass w / 2 := by
    norm_num [mass, take118_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi3 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f2 w) + (1 / 2 : ℝ) * (f3 w)) + ((1 / 2 : ℝ) * (f7 w) + (1 / 2 : ℝ) * (f10 w))) + (((1 / 2 : ℝ) * (f14 w) + (1 / 2 : ℝ) * (f20 w)) + ((3 / 2 : ℝ) * ((-(cut115 w))) + ((1 / 2 : ℝ) * (w 0) + (1 / 16 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap3 : ∀ i, 0 ≤ take118_3 w i ∧ take118_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take118_3 w) = mass w / 2 := by
    norm_num [mass, take118_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + (2 * (f10 w) + f14 w)) + ((-(cut107 w)) + ((-(cut115 w)) + 2 * (w 0)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi4 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + ((f13 w + (-(cut107 w))) + ((-(cut115 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap4 : ∀ i, 0 ≤ take118_4 w i ∧ take118_4 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
  have mass4 : mass (take118_4 w) = mass w / 2 := by
    norm_num [mass, take118_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap5 : ∀ i, 0 ≤ take118_5 w i ∧ take118_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
  have mass5 : mass (take118_5 w) = mass w / 2 := by
    norm_num [mass, take118_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f13 w)) + ((f14 w + (-(cut107 w))) + ((-(cut115 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap6 : ∀ i, 0 ≤ take118_6 w i ∧ take118_6 w i ≤ w i := by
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
  have mass6 : mass (take118_6 w) = mass w / 2 := by
    norm_num [mass, take118_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ ((((1 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f5 w)) + ((1 / 3 : ℝ) * (f6 w) + f10 w)) + (((2 / 3 : ℝ) * (f13 w) + (1 / 3 : ℝ) * (f20 w)) + ((5 / 3 : ℝ) * ((-(cut115 w))) + (w 0 + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap7 : ∀ i, 0 ≤ take118_7 w i ∧ take118_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take118_7 w) = mass w / 2 := by
    norm_num [mass, take118_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f9 w)) + ((1 / 2 : ℝ) * (f10 w) + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f20 w) + (-(cut115 w))) + (w 0 + (1 / 2 : ℝ) * (w 10)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi8 : 0 ≤ w 1 - (mass w / 2 - ((w 5 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((((1 / 2 : ℝ) * (f1 w) + f2 w) + ((1 / 2 : ℝ) * (f3 w) + (1 / 2 : ℝ) * (f5 w))) + ((f10 w + (1 / 2 : ℝ) * (f14 w)) + ((1 / 2 : ℝ) * (f20 w) + ((1 / 2 : ℝ) * ((-(cut107 w))) + (-(cut115 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap8 : ∀ i, 0 ≤ take118_8 w i ∧ take118_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take118_8 w) = mass w / 2 := by
    norm_num [mass, take118_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 8 + w 10) + (w 11 + w 12))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f6 w) + (f10 w + (1 / 2 : ℝ) * (f14 w))) + (((1 / 2 : ℝ) * (f20 w) + (1 / 2 : ℝ) * ((-(cut107 w)))) + ((3 / 2 : ℝ) * ((-(cut115 w))) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have hi9 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 8 + w 10) + (w 11 + w 12)))) := by
    calc
      0 ≤ (f2 w + (1 / 8 : ℝ) * (mass w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115] ; ring
  have cap9 : ∀ i, 0 ≤ take118_9 w i ∧ take118_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take118_9 w) = mass w / 2 := by
    norm_num [mass, take118_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1739 / 10000 : ℝ) * (energy (take118_0 w)) + (53 / 10000 : ℝ) * (energy (take118_1 w))) + ((291 / 1250 : ℝ) * (energy (take118_2 w)) + ((353 / 10000 : ℝ) * (energy (take118_3 w)) + (1433 / 10000 : ℝ) * (energy (take118_4 w))))) + (((221 / 10000 : ℝ) * (energy (take118_5 w)) + (211 / 1250 : ℝ) * (energy (take118_6 w))) + ((863 / 10000 : ℝ) * (energy (take118_7 w)) + ((77 / 1250 : ℝ) * (energy (take118_8 w)) + (353 / 5000 : ℝ) * (energy (take118_9 w)))))) := by
    calc
      0 ≤ ((((((((927 / 5000 : ℝ) * ((w 0) * (f4 w)) + (2539 / 10000 : ℝ) * ((w 0) * (f11 w))) + ((407 / 1250 : ℝ) * ((w 0) * (f14 w)) + (221 / 10000 : ℝ) * ((w 0) * (f19 w)))) + (((6179 / 10000 : ℝ) * ((w 0) * ((-(cut88 w)))) + (2381 / 10000 : ℝ) * ((w 3) * ((-(cut115 w))))) + ((111 / 10000 : ℝ) * ((w 4) * (f20 w)) + ((697 / 10000 : ℝ) * ((w 8) * (f2 w)) + (221 / 2000 : ℝ) * ((w 9) * (f2 w)))))) + ((((1233 / 10000 : ℝ) * ((w 10) * (f6 w)) + (2127 / 10000 : ℝ) * ((w 10) * (f10 w))) + ((1161 / 5000 : ℝ) * ((w 11) * (f20 w)) + (2313 / 10000 : ℝ) * ((w 11) * ((-(cut115 w)))))) + (((131 / 2000 : ℝ) * ((w 12) * (f20 w)) + (663 / 10000 : ℝ) * ((f1 w) * (f5 w))) + ((391 / 10000 : ℝ) * ((f1 w) * (f14 w)) + ((3011 / 10000 : ℝ) * ((f2 w) * (f3 w)) + (17 / 2500 : ℝ) * ((f2 w) * (f5 w))))))) + (((((1361 / 5000 : ℝ) * ((f2 w) * (f6 w)) + (2781 / 10000 : ℝ) * ((f2 w) * (f13 w))) + ((3453 / 10000 : ℝ) * ((f2 w) * (f14 w)) + (757 / 5000 : ℝ) * ((f2 w) * (f15 w)))) + (((757 / 5000 : ℝ) * ((f2 w) * ((-(cut0 w)))) + (469 / 10000 : ℝ) * ((f2 w) * ((-(cut107 w))))) + ((353 / 5000 : ℝ) * ((f3 w) * (f20 w)) + ((263 / 10000 : ℝ) * ((f3 w) * ((-(cut107 w)))) + (1611 / 10000 : ℝ) * ((f4 w) * ((-(cut115 w)))))))) + ((((3147 / 10000 : ℝ) * ((f5 w) * (f6 w)) + (233 / 2000 : ℝ) * ((f5 w) * (f13 w))) + ((251 / 1250 : ℝ) * ((f5 w) * ((-(cut107 w)))) + ((223 / 2500 : ℝ) * ((f6 w) * (f10 w)) + (273 / 1000 : ℝ) * ((f6 w) * (f11 w))))) + (((2679 / 10000 : ℝ) * ((f6 w) * (f14 w)) + (3061 / 10000 : ℝ) * ((f6 w) * (f19 w))) + ((973 / 5000 : ℝ) * ((f6 w) * ((-(cut85 w)))) + ((603 / 10000 : ℝ) * ((f6 w) * ((-(cut107 w)))) + (569 / 5000 : ℝ) * ((f6 w) * ((-(cut115 w)))))))))) + ((((((119 / 5000 : ℝ) * ((f7 w) * (f14 w)) + (2493 / 10000 : ℝ) * ((f7 w) * ((-(cut107 w))))) + ((7 / 40 : ℝ) * ((f10 w) * (f10 w)) + (2541 / 10000 : ℝ) * ((f10 w) * (f14 w)))) + (((221 / 10000 : ℝ) * ((f10 w) * (f18 w)) + (101 / 1250 : ℝ) * ((f10 w) * (f20 w))) + ((807 / 10000 : ℝ) * ((f12 w) * ((-(cut115 w)))) + ((4983 / 10000 : ℝ) * ((f13 w) * (f13 w)) + (387 / 2500 : ℝ) * ((f13 w) * (f14 w)))))) + ((((221 / 10000 : ℝ) * ((f13 w) * (cut84 w)) + (461 / 1000 : ℝ) * ((f13 w) * ((-(cut107 w))))) + ((59 / 625 : ℝ) * ((f14 w) * (f20 w)) + (14 / 25 : ℝ) * ((f14 w) * ((-(cut115 w)))))) + (((439 / 2000 : ℝ) * ((f15 w) * ((-(cut115 w)))) + (73 / 1250 : ℝ) * ((f17 w) * ((-(cut115 w))))) + ((1 / 8 : ℝ) * ((f19 w) * (f20 w)) + ((49 / 1250 : ℝ) * ((f20 w) * ((-(cut107 w)))) + (7 / 50 : ℝ) * ((f20 w) * ((-(cut115 w))))))))) + (((((993 / 10000 : ℝ) * (((-(cut88 w))) * ((-(cut115 w)))) + (8 / 625 : ℝ) * (((-(cut107 w))) * ((-(cut107 w))))) + ((351 / 10000 : ℝ) * (((-(cut107 w))) * ((-(cut115 w)))) + (17229 / 64000 : ℝ) * (w 0 * w 0))) + (((179 / 160000 : ℝ) * (w 0 * w 1) + (197 / 160000 : ℝ) * (w 0 * w 2)) + ((213 / 160000 : ℝ) * (w 0 * w 3) + ((207 / 160000 : ℝ) * (w 0 * w 4) + (227 / 160000 : ℝ) * (w 0 * w 5))))) + ((((227 / 160000 : ℝ) * (w 0 * w 6) + (189 / 160000 : ℝ) * (w 0 * w 7)) + ((211 / 160000 : ℝ) * (w 0 * w 8) + ((179 / 160000 : ℝ) * (w 0 * w 9) + (26339 / 160000 : ℝ) * (w 0 * w 10)))) + (((183 / 160000 : ℝ) * (w 0 * w 11) + (213 / 160000 : ℝ) * (w 0 * w 12)) + ((197 / 320000 : ℝ) * (w 1 * w 1) + ((43 / 32000 : ℝ) * (w 1 * w 2) + (43 / 32000 : ℝ) * (w 1 * w 3)))))))) + (((((((209 / 160000 : ℝ) * (w 1 * w 4) + (197 / 160000 : ℝ) * (w 1 * w 5)) + ((197 / 160000 : ℝ) * (w 1 * w 6) + (191 / 160000 : ℝ) * (w 1 * w 7))) + (((197 / 160000 : ℝ) * (w 1 * w 8) + (197 / 160000 : ℝ) * (w 1 * w 9)) + ((197 / 160000 : ℝ) * (w 1 * w 10) + ((37 / 32000 : ℝ) * (w 1 * w 11) + (199 / 160000 : ℝ) * (w 1 * w 12))))) + ((((201 / 320000 : ℝ) * (w 2 * w 2) + (201 / 160000 : ℝ) * (w 2 * w 3)) + ((39 / 32000 : ℝ) * (w 2 * w 4) + (183 / 160000 : ℝ) * (w 2 * w 5))) + (((183 / 160000 : ℝ) * (w 2 * w 6) + (193 / 160000 : ℝ) * (w 2 * w 7)) + ((199 / 160000 : ℝ) * (w 2 * w 8) + ((199 / 160000 : ℝ) * (w 2 * w 9) + (199 / 160000 : ℝ) * (w 2 * w 10)))))) + (((((187 / 160000 : ℝ) * (w 2 * w 11) + (201 / 160000 : ℝ) * (w 2 * w 12)) + ((201 / 320000 : ℝ) * (w 3 * w 3) + (39 / 32000 : ℝ) * (w 3 * w 4))) + (((83447 / 160000 : ℝ) * (w 3 * w 5) + (183 / 160000 : ℝ) * (w 3 * w 6)) + ((193 / 160000 : ℝ) * (w 3 * w 7) + ((199 / 160000 : ℝ) * (w 3 * w 8) + (199 / 160000 : ℝ) * (w 3 * w 9))))) + ((((199 / 160000 : ℝ) * (w 3 * w 10) + (187 / 160000 : ℝ) * (w 3 * w 11)) + ((201 / 160000 : ℝ) * (w 3 * w 12) + ((189 / 320000 : ℝ) * (w 4 * w 4) + (177 / 160000 : ℝ) * (w 4 * w 5)))) + (((177 / 160000 : ℝ) * (w 4 * w 6) + (203 / 160000 : ℝ) * (w 4 * w 7)) + ((193 / 160000 : ℝ) * (w 4 * w 8) + ((209 / 160000 : ℝ) * (w 4 * w 9) + (193 / 160000 : ℝ) * (w 4 * w 10))))))) + ((((((197 / 160000 : ℝ) * (w 4 * w 11) + (39 / 32000 : ℝ) * (w 4 * w 12)) + ((197 / 320000 : ℝ) * (w 5 * w 5) + (197 / 160000 : ℝ) * (w 5 * w 6))) + (((207 / 160000 : ℝ) * (w 5 * w 7) + (197 / 160000 : ℝ) * (w 5 * w 8)) + ((197 / 160000 : ℝ) * (w 5 * w 9) + ((213 / 160000 : ℝ) * (w 5 * w 10) + (201 / 160000 : ℝ) * (w 5 * w 11))))) + ((((183 / 160000 : ℝ) * (w 5 * w 12) + (197 / 320000 : ℝ) * (w 6 * w 6)) + ((207 / 160000 : ℝ) * (w 6 * w 7) + ((197 / 160000 : ℝ) * (w 6 * w 8) + (197 / 160000 : ℝ) * (w 6 * w 9)))) + (((213 / 160000 : ℝ) * (w 6 * w 10) + (201 / 160000 : ℝ) * (w 6 * w 11)) + ((183 / 160000 : ℝ) * (w 6 * w 12) + ((217 / 320000 : ℝ) * (w 7 * w 7) + (191 / 160000 : ℝ) * (w 7 * w 8)))))) + (((((207 / 160000 : ℝ) * (w 7 * w 9) + (191 / 160000 : ℝ) * (w 7 * w 10)) + ((39 / 32000 : ℝ) * (w 7 * w 11) + (193 / 160000 : ℝ) * (w 7 * w 12))) + (((197 / 320000 : ℝ) * (w 8 * w 8) + (197 / 160000 : ℝ) * (w 8 * w 9)) + ((197 / 160000 : ℝ) * (w 8 * w 10) + ((201 / 160000 : ℝ) * (w 8 * w 11) + (199 / 160000 : ℝ) * (w 8 * w 12))))) + ((((197 / 320000 : ℝ) * (w 9 * w 9) + (197 / 160000 : ℝ) * (w 9 * w 10)) + ((201 / 160000 : ℝ) * (w 9 * w 11) + ((199 / 160000 : ℝ) * (w 9 * w 12) + (197 / 320000 : ℝ) * (w 10 * w 10)))) + (((201 / 160000 : ℝ) * (w 10 * w 11) + (199 / 160000 : ℝ) * (w 10 * w 12)) + ((41 / 64000 : ℝ) * (w 11 * w 11) + ((219 / 160000 : ℝ) * (w 11 * w 12) + (201 / 320000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h17)) (mul_nonneg (by norm_num) (mul_nonneg h0 h24))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h27)) (mul_nonneg (by norm_num) (mul_nonneg h0 h32)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h3 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h9 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h19)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h33)) (mul_nonneg (by norm_num) (mul_nonneg h11 h41)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (mul_nonneg (by norm_num) (mul_nonneg h15 h28)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h34)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h23)) (mul_nonneg (by norm_num) (mul_nonneg h19 h24))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h27)) (mul_nonneg (by norm_num) (mul_nonneg h19 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h41)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h27)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h26)) (mul_nonneg (by norm_num) (mul_nonneg h26 h27)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h37)) (mul_nonneg (by norm_num) (mul_nonneg h26 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h41)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h30 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h41))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h41)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, take118_0, take118_1, take118_2, take118_3, take118_4, take118_5, take118_6, take118_7, take118_8, take118_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take118_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take118_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take118_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take118_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take118_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take118_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take118_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take118_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take118_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take118_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell118
end E128Session82f0.QFull
