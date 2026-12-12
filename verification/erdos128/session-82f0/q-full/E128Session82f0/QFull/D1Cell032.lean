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

def take032_0 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))
  | _ => 0

def take032_1 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 1 => 0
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

def take032_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take032_3 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | _ => w 12

def take032_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take032_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take032_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take032_7 (w : W) : W := fun i => match i.val with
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

theorem cell032 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (_h38 : 0 ≤ (-(cut30 w)))
    (h39 : 0 ≤ cut33 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 8 + w 10)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap0 : ∀ i, 0 ≤ take032_0 w i ∧ take032_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take032_0 w) = mass w / 2 := by
    norm_num [mass, take032_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi1 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f9 w + f10 w)) + (f19 w + ((-(cut1 w)) + cut33 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap1 : ∀ i, 0 ≤ take032_1 w i ∧ take032_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass1 : mass (take032_1 w) = mass w / 2 := by
    norm_num [mass, take032_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap2 : ∀ i, 0 ≤ take032_2 w i ∧ take032_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take032_2 w) = mass w / 2 := by
    norm_num [mass, take032_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi3 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap3 : ∀ i, 0 ≤ take032_3 w i ∧ take032_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take032_3 w) = mass w / 2 := by
    norm_num [mass, take032_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap4 : ∀ i, 0 ≤ take032_4 w i ∧ take032_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take032_4 w) = mass w / 2 := by
    norm_num [mass, take032_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi5 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap5 : ∀ i, 0 ≤ take032_5 w i ∧ take032_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take032_5 w) = mass w / 2 := by
    norm_num [mass, take032_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (cut33 w + w 12) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap6 : ∀ i, 0 ≤ take032_6 w i ∧ take032_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take032_6 w) = mass w / 2 := by
    norm_num [mass, take032_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f0 w + (f4 w + f8 w)) + (f9 w + (2 * (cut33 w) + w 1))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33] ; ring
  have cap7 : ∀ i, 0 ≤ take032_7 w i ∧ take032_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take032_7 w) = mass w / 2 := by
    norm_num [mass, take032_7] ; ring
  have square0 : 0 ≤ (7493 / 5000000 : ℝ) * (((((w 1 + w 2) + (4 * (w 3) + ((-4) * (w 4) + 4 * (w 5)))) + ((2 * (w 7) + ((-2) * (w 8) + (-3) * (w 9))) + ((-4) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (487 / 5000000 : ℝ) * (((((5 * (w 0) + (-3) * (w 2)) + ((-5) * (w 3) + (4 * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + 7 * (w 7)) + ((-8) * (w 8) + ((-2) * (w 9) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (9 / 5000000 : ℝ) * (((((3 * (w 0) + (4 * (w 2) + (-7) * (w 3))) + (4 * (w 4) + ((-8) * (w 5) + w 6))) + ((3 * (w 7) + (8 * (w 8) + (-3) * (w 9))) + (3 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (417 / 1250000 : ℝ) * (((((4 * (w 0) + (-(w 2))) + (2 * (w 3) + (4 * (w 4) + 3 * (w 5)))) + (((-2) * (w 7) + ((-4) * (w 8) + (-4) * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (117 / 400000 : ℝ) * (((((8 * (w 0) + (-2) * (w 2)) + (4 * (w 3) + (8 * (w 4) + 5 * (w 5)))) + (((-4) * (w 7) + ((-8) * (w 8) + (-8) * (w 9))) + ((-4) * (w 10) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (807 / 5000000 : ℝ) * ((((4 * (w 0) + (w 2 + (-6) * (w 5))) + ((-3) * (w 7) + (3 * (w 8) + 3 * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (3881 / 10000000 : ℝ) * (((((7 * (w 2) + 3 * (w 3)) + ((-6) * (w 4) + (3 * (w 5) + (-6) * (w 6)))) + (((-5) * (w 7) + (7 * (w 8) + (-3) * (w 9))) + ((-3) * (w 10) + ((-8) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (28753 / 10000000 : ℝ) * ((((w 0 + ((-2) * (w 3) + 6 * (w 6))) + ((3 * (w 7) + (-4) * (w 8)) + ((-(w 11)) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (4333 / 10000000 : ℝ) * (((((w 2 + w 3) + (3 * (w 4) + (-8) * (w 5))) + (((-(w 6)) + (-3) * (w 7)) + (4 * (w 8) + (3 * (w 10) + 6 * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (703 / 5000000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-8) * (w 2) + (8 * (w 3) + 7 * (w 4)))) + ((3 * (w 5) + ((-3) * (w 7) + (-3) * (w 8))) + ((-2) * (w 9) + (w 11 + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (13 / 200000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-3) * (w 3) + 4 * (w 4)))) + ((4 * (w 6) + (w 8 + (-5) * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (32737 / 2500000 : ℝ) * ((((w 0 + (2 * (w 3) + (-(w 5)))) + ((-(w 6)) + ((-2) * (w 7) + 2 * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (89 / 2500000 : ℝ) * (((((w 0 + ((-(w 1)) + (-4) * (w 2))) + ((-(w 3)) + (2 * (w 4) + 8 * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + (-8) * (w 8))) + (((-2) * (w 9) + (-7) * (w 10)) + ((-(w 11)) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (1051 / 2500000 : ℝ) * (((((8 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (w 4 + ((-6) * (w 5) + 2 * (w 6)))) + (((-4) * (w 7) + (3 * (w 8) + (-6) * (w 9))) + ((-(w 10)) + ((-4) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (1697 / 5000000 : ℝ) * (((((3 * (w 2) + w 3) + ((-4) * (w 4) + ((-4) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (2 * (w 8) + w 9)) + (2 * (w 10) + (w 11 + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (3721 / 5000000 : ℝ) * (((((2 * (w 2) + w 3) + ((-3) * (w 4) + ((-3) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (w 8 + w 9)) + (w 10 + (w 11 + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (5367 / 10000000 : ℝ) * (((((w 0 + ((-(w 1)) + (-2) * (w 2))) + (4 * (w 3) + (8 * (w 5) + 3 * (w 6)))) + ((w 7 + ((-6) * (w 8) + (-4) * (w 9))) + ((-6) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (1781 / 10000000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + (w 3 + (4 * (w 4) + (-4) * (w 5)))) + ((3 * (w 6) + ((-5) * (w 7) + 5 * (w 8))) + (((-2) * (w 9) + (-2) * (w 10)) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((114809 / 2000000 : ℝ) * (energy (take032_0 w)) + (1288423 / 10000000 : ℝ) * (energy (take032_1 w))) + ((36977 / 312500 : ℝ) * (energy (take032_2 w)) + (634563 / 10000000 : ℝ) * (energy (take032_3 w)))) + (((1063059 / 10000000 : ℝ) * (energy (take032_4 w)) + (101267 / 400000 : ℝ) * (energy (take032_5 w))) + ((1128429 / 10000000 : ℝ) * (energy (take032_6 w)) + (798271 / 5000000 : ℝ) * (energy (take032_7 w))))) := by
    calc
      0 ≤ ((((((((3261849 / 5000000 : ℝ) * ((w 1) * (f0 w)) + (4272179 / 10000000 : ℝ) * ((w 1) * (f2 w))) + ((571991 / 10000000 : ℝ) * ((w 1) * (f4 w)) + ((720349 / 5000000 : ℝ) * ((w 1) * (f5 w)) + (465913 / 10000000 : ℝ) * ((w 1) * (f8 w))))) + (((723163 / 5000000 : ℝ) * ((w 1) * (f17 w)) + (99643 / 2000000 : ℝ) * ((w 1) * (f19 w))) + ((444151 / 2500000 : ℝ) * ((w 1) * ((-(cut1 w)))) + ((175913 / 10000000 : ℝ) * ((w 1) * ((-(cut12 w)))) + (193481 / 5000000 : ℝ) * ((w 3) * (f0 w)))))) + ((((2234873 / 10000000 : ℝ) * ((w 3) * (f4 w)) + (920867 / 10000000 : ℝ) * ((w 3) * (f8 w))) + ((101419 / 5000000 : ℝ) * ((w 3) * ((-(cut1 w)))) + ((3410241 / 10000000 : ℝ) * ((w 6) * (f1 w)) + (428669 / 10000000 : ℝ) * ((w 6) * (f2 w))))) + (((1536873 / 10000000 : ℝ) * ((w 6) * (f4 w)) + ((2480639 / 10000000 : ℝ) * ((w 6) * (f7 w)) + (4045239 / 10000000 : ℝ) * ((w 6) * (f8 w)))) + ((12827 / 2500000 : ℝ) * ((w 6) * (f9 w)) + ((47503 / 500000 : ℝ) * ((w 6) * (f10 w)) + (396997 / 10000000 : ℝ) * ((w 6) * ((-(cut1 w))))))))) + (((((75399 / 2000000 : ℝ) * ((w 6) * ((-(cut13 w)))) + (332007 / 10000000 : ℝ) * ((w 6) * (cut33 w))) + ((261021 / 2000000 : ℝ) * ((w 10) * (f0 w)) + ((1326351 / 10000000 : ℝ) * ((f0 w) * (f6 w)) + (291333 / 2000000 : ℝ) * ((f0 w) * (f9 w))))) + (((31281 / 2000000 : ℝ) * ((f0 w) * (f10 w)) + ((27723 / 1250000 : ℝ) * ((f0 w) * (f12 w)) + (177897 / 10000000 : ℝ) * ((f0 w) * (f19 w)))) + ((2993857 / 10000000 : ℝ) * ((f0 w) * (cut0 w)) + ((121361 / 156250 : ℝ) * ((f0 w) * (cut33 w)) + (65541 / 1250000 : ℝ) * ((f2 w) * (f3 w)))))) + ((((410301 / 10000000 : ℝ) * ((f2 w) * (f4 w)) + (104833 / 5000000 : ℝ) * ((f2 w) * (f5 w))) + ((1135409 / 5000000 : ℝ) * ((f2 w) * (f6 w)) + ((4209257 / 10000000 : ℝ) * ((f2 w) * (f9 w)) + (353683 / 2500000 : ℝ) * ((f2 w) * (f10 w))))) + (((1332467 / 10000000 : ℝ) * ((f2 w) * (f17 w)) + ((327431 / 2500000 : ℝ) * ((f2 w) * (f19 w)) + (6046187 / 10000000 : ℝ) * ((f2 w) * (cut33 w)))) + ((673281 / 10000000 : ℝ) * ((f3 w) * (f10 w)) + ((1382327 / 5000000 : ℝ) * ((f4 w) * (f6 w)) + (1523981 / 5000000 : ℝ) * ((f4 w) * (f9 w)))))))) + ((((((3978041 / 10000000 : ℝ) * ((f4 w) * (cut33 w)) + (61149 / 10000000 : ℝ) * ((f6 w) * (f6 w))) + ((468811 / 2500000 : ℝ) * ((f6 w) * (f19 w)) + ((104363 / 1000000 : ℝ) * ((f7 w) * (cut33 w)) + (302343 / 2000000 : ℝ) * ((f9 w) * (f10 w))))) + (((16409 / 10000000 : ℝ) * ((f9 w) * (f19 w)) + (1341181 / 5000000 : ℝ) * ((f9 w) * (cut33 w))) + ((474391 / 10000000 : ℝ) * ((f10 w) * (f12 w)) + ((19283 / 1250000 : ℝ) * ((f10 w) * ((-(cut1 w)))) + (177193 / 2500000 : ℝ) * ((f12 w) * (f19 w)))))) + ((((10953 / 2500000 : ℝ) * ((f15 w) * (f18 w)) + (1027981 / 10000000 : ℝ) * ((f16 w) * (f19 w))) + ((1322171 / 5000000 : ℝ) * ((f17 w) * (f19 w)) + ((2427969 / 10000000 : ℝ) * ((f17 w) * (cut33 w)) + (1178921 / 10000000 : ℝ) * ((f18 w) * (f19 w))))) + (((9113 / 1250000 : ℝ) * ((f19 w) * (f19 w)) + ((37 / 400 : ℝ) * ((f19 w) * (cut33 w)) + (2853303 / 10000000 : ℝ) * (((-(cut1 w))) * (cut33 w)))) + ((579119 / 10000000 : ℝ) * (((-(cut12 w))) * (cut33 w)) + ((163011 / 5000000 : ℝ) * (((-(cut13 w))) * (cut33 w)) + (164667 / 2000000 : ℝ) * ((cut33 w) * (cut33 w))))))) + (((((7493 / 5000000 : ℝ) * (((((w 1 + w 2) + (4 * (w 3) + ((-4) * (w 4) + 4 * (w 5)))) + ((2 * (w 7) + ((-2) * (w 8) + (-3) * (w 9))) + ((-4) * (w 10) + ((-2) * (w 11) + 2 * (w 12)))))) ^ 2) + (487 / 5000000 : ℝ) * (((((5 * (w 0) + (-3) * (w 2)) + ((-5) * (w 3) + (4 * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + 7 * (w 7)) + ((-8) * (w 8) + ((-2) * (w 9) + (-4) * (w 11)))))) ^ 2)) + ((9 / 5000000 : ℝ) * (((((3 * (w 0) + (4 * (w 2) + (-7) * (w 3))) + (4 * (w 4) + ((-8) * (w 5) + w 6))) + ((3 * (w 7) + (8 * (w 8) + (-3) * (w 9))) + (3 * (w 10) + ((-2) * (w 11) + (-2) * (w 12)))))) ^ 2) + ((417 / 1250000 : ℝ) * (((((4 * (w 0) + (-(w 2))) + (2 * (w 3) + (4 * (w 4) + 3 * (w 5)))) + (((-2) * (w 7) + ((-4) * (w 8) + (-4) * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + (117 / 400000 : ℝ) * (((((8 * (w 0) + (-2) * (w 2)) + (4 * (w 3) + (8 * (w 4) + 5 * (w 5)))) + (((-4) * (w 7) + ((-8) * (w 8) + (-8) * (w 9))) + ((-4) * (w 10) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2)))) + (((807 / 5000000 : ℝ) * ((((4 * (w 0) + (w 2 + (-6) * (w 5))) + ((-3) * (w 7) + (3 * (w 8) + 3 * (w 12))))) ^ 2) + ((3881 / 10000000 : ℝ) * (((((7 * (w 2) + 3 * (w 3)) + ((-6) * (w 4) + (3 * (w 5) + (-6) * (w 6)))) + (((-5) * (w 7) + (7 * (w 8) + (-3) * (w 9))) + ((-3) * (w 10) + ((-8) * (w 11) + 2 * (w 12)))))) ^ 2) + (28753 / 10000000 : ℝ) * ((((w 0 + ((-2) * (w 3) + 6 * (w 6))) + ((3 * (w 7) + (-4) * (w 8)) + ((-(w 11)) + w 12)))) ^ 2))) + ((4333 / 10000000 : ℝ) * (((((w 2 + w 3) + (3 * (w 4) + (-8) * (w 5))) + (((-(w 6)) + (-3) * (w 7)) + (4 * (w 8) + (3 * (w 10) + 6 * (w 11)))))) ^ 2) + ((703 / 5000000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-8) * (w 2) + (8 * (w 3) + 7 * (w 4)))) + ((3 * (w 5) + ((-3) * (w 7) + (-3) * (w 8))) + ((-2) * (w 9) + (w 11 + 4 * (w 12)))))) ^ 2) + (13 / 200000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-3) * (w 3) + 4 * (w 4)))) + ((4 * (w 6) + (w 8 + (-5) * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + 2 * (w 12)))))) ^ 2))))) + ((((32737 / 2500000 : ℝ) * ((((w 0 + (2 * (w 3) + (-(w 5)))) + ((-(w 6)) + ((-2) * (w 7) + 2 * (w 12))))) ^ 2) + (89 / 2500000 : ℝ) * (((((w 0 + ((-(w 1)) + (-4) * (w 2))) + ((-(w 3)) + (2 * (w 4) + 8 * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + (-8) * (w 8))) + (((-2) * (w 9) + (-7) * (w 10)) + ((-(w 11)) + 5 * (w 12)))))) ^ 2)) + ((1051 / 2500000 : ℝ) * (((((8 * (w 0) + ((-(w 1)) + 3 * (w 2))) + (w 4 + ((-6) * (w 5) + 2 * (w 6)))) + (((-4) * (w 7) + (3 * (w 8) + (-6) * (w 9))) + ((-(w 10)) + ((-4) * (w 11) + 6 * (w 12)))))) ^ 2) + ((1697 / 5000000 : ℝ) * (((((3 * (w 2) + w 3) + ((-4) * (w 4) + ((-4) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (2 * (w 8) + w 9)) + (2 * (w 10) + (w 11 + w 12))))) ^ 2) + (3721 / 5000000 : ℝ) * (((((2 * (w 2) + w 3) + ((-3) * (w 4) + ((-3) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (w 8 + w 9)) + (w 10 + (w 11 + w 12))))) ^ 2)))) + (((5367 / 10000000 : ℝ) * (((((w 0 + ((-(w 1)) + (-2) * (w 2))) + (4 * (w 3) + (8 * (w 5) + 3 * (w 6)))) + ((w 7 + ((-6) * (w 8) + (-4) * (w 9))) + ((-6) * (w 10) + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((1781 / 10000000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + (w 3 + (4 * (w 4) + (-4) * (w 5)))) + ((3 * (w 6) + ((-5) * (w 7) + 5 * (w 8))) + (((-2) * (w 9) + (-2) * (w 10)) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) + (451 / 160000000 : ℝ) * (w 0 * w 0))) + ((663 / 40000000 : ℝ) * (w 0 * w 1) + ((233 / 20000000 : ℝ) * (w 0 * w 2) + (1437 / 80000000 : ℝ) * (w 0 * w 3)))))))) + (((((((51 / 5000000 : ℝ) * (w 0 * w 4) + (1709 / 80000000 : ℝ) * (w 0 * w 5)) + ((687 / 80000000 : ℝ) * (w 0 * w 6) + ((571 / 40000000 : ℝ) * (w 0 * w 7) + (411 / 40000000 : ℝ) * (w 0 * w 8)))) + (((1569 / 80000000 : ℝ) * (w 0 * w 9) + (7 / 500000 : ℝ) * (w 0 * w 10)) + ((1631 / 80000000 : ℝ) * (w 0 * w 11) + ((799 / 80000000 : ℝ) * (w 0 * w 12) + (1017 / 160000000 : ℝ) * (w 1 * w 1))))) + ((((1079 / 80000000 : ℝ) * (w 1 * w 2) + (79 / 5000000 : ℝ) * (w 1 * w 3)) + ((1403 / 80000000 : ℝ) * (w 1 * w 4) + ((121 / 10000000 : ℝ) * (w 1 * w 5) + (593 / 40000000 : ℝ) * (w 1 * w 6)))) + (((189 / 16000000 : ℝ) * (w 1 * w 7) + ((1281 / 80000000 : ℝ) * (w 1 * w 8) + (259 / 20000000 : ℝ) * (w 1 * w 9))) + ((1187 / 80000000 : ℝ) * (w 1 * w 10) + ((521 / 40000000 : ℝ) * (w 1 * w 11) + (5608121 / 40000000 : ℝ) * (w 1 * w 12)))))) + (((((597 / 160000000 : ℝ) * (w 2 * w 2) + (799 / 40000000 : ℝ) * (w 2 * w 3)) + ((253 / 16000000 : ℝ) * (w 2 * w 4) + ((27 / 1600000 : ℝ) * (w 2 * w 5) + (53 / 5000000 : ℝ) * (w 2 * w 6)))) + (((243 / 16000000 : ℝ) * (w 2 * w 7) + ((927 / 80000000 : ℝ) * (w 2 * w 8) + (697 / 40000000 : ℝ) * (w 2 * w 9))) + ((1473 / 80000000 : ℝ) * (w 2 * w 10) + ((181 / 10000000 : ℝ) * (w 2 * w 11) + (61 / 5000000 : ℝ) * (w 2 * w 12))))) + ((((59 / 32000000 : ℝ) * (w 3 * w 3) + (569 / 40000000 : ℝ) * (w 3 * w 4)) + ((1007 / 80000000 : ℝ) * (w 3 * w 5) + ((293 / 16000000 : ℝ) * (w 3 * w 6) + (197 / 10000000 : ℝ) * (w 3 * w 7)))) + (((27 / 2000000 : ℝ) * (w 3 * w 8) + ((939 / 80000000 : ℝ) * (w 3 * w 9) + (553 / 40000000 : ℝ) * (w 3 * w 10))) + ((673 / 80000000 : ℝ) * (w 3 * w 11) + ((937 / 80000000 : ℝ) * (w 3 * w 12) + (573 / 160000000 : ℝ) * (w 4 * w 4))))))) + ((((((773 / 40000000 : ℝ) * (w 4 * w 5) + (237 / 20000000 : ℝ) * (w 4 * w 6)) + ((247 / 16000000 : ℝ) * (w 4 * w 7) + ((803 / 80000000 : ℝ) * (w 4 * w 8) + (639 / 40000000 : ℝ) * (w 4 * w 9)))) + (((917 / 80000000 : ℝ) * (w 4 * w 10) + ((333 / 20000000 : ℝ) * (w 4 * w 11) + (249 / 20000000 : ℝ) * (w 4 * w 12))) + ((1111 / 160000000 : ℝ) * (w 5 * w 5) + ((1529 / 80000000 : ℝ) * (w 5 * w 6) + (83 / 10000000 : ℝ) * (w 5 * w 7))))) + ((((143 / 10000000 : ℝ) * (w 5 * w 8) + (483 / 80000000 : ℝ) * (w 5 * w 9)) + ((289 / 40000000 : ℝ) * (w 5 * w 10) + ((713 / 80000000 : ℝ) * (w 5 * w 11) + (1777 / 80000000 : ℝ) * (w 5 * w 12)))) + (((811 / 160000000 : ℝ) * (w 6 * w 6) + ((97 / 8000000 : ℝ) * (w 6 * w 7) + (489 / 40000000 : ℝ) * (w 6 * w 8))) + ((273 / 16000000 : ℝ) * (w 6 * w 9) + ((249 / 20000000 : ℝ) * (w 6 * w 10) + (1619 / 80000000 : ℝ) * (w 6 * w 11)))))) + (((((43 / 3200000 : ℝ) * (w 6 * w 12) + (473 / 160000000 : ℝ) * (w 7 * w 7)) + ((1761 / 80000000 : ℝ) * (w 7 * w 8) + ((283 / 20000000 : ℝ) * (w 7 * w 9) + (1187 / 80000000 : ℝ) * (w 7 * w 10)))) + (((657 / 40000000 : ℝ) * (w 7 * w 11) + ((681 / 40000000 : ℝ) * (w 7 * w 12) + (969 / 160000000 : ℝ) * (w 8 * w 8))) + ((407 / 20000000 : ℝ) * (w 8 * w 9) + ((1699 / 80000000 : ℝ) * (w 8 * w 10) + (681 / 40000000 : ℝ) * (w 8 * w 11))))) + ((((61 / 8000000 : ℝ) * (w 8 * w 12) + (863 / 160000000 : ℝ) * (w 9 * w 9)) + ((627 / 40000000 : ℝ) * (w 9 * w 10) + ((861 / 80000000 : ℝ) * (w 9 * w 11) + (1301 / 80000000 : ℝ) * (w 9 * w 12)))) + (((1469 / 160000000 : ℝ) * (w 10 * w 10) + ((273 / 20000000 : ℝ) * (w 10 * w 11) + (233 / 20000000 : ℝ) * (w 10 * w 12))) + ((587 / 160000000 : ℝ) * (w 11 * w 11) + ((1299 / 80000000 : ℝ) * (w 11 * w 12) + (939 / 160000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h13)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h18)) (mul_nonneg (by norm_num) (mul_nonneg h1 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h30)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h36)) (mul_nonneg (by norm_num) (mul_nonneg h3 h13)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h17)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h20)) (mul_nonneg (by norm_num) (mul_nonneg h6 h21)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h37)) (mul_nonneg (by norm_num) (mul_nonneg h6 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h13)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (mul_nonneg (by norm_num) (mul_nonneg h13 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h25)) (mul_nonneg (by norm_num) (mul_nonneg h13 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h39)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h32)) (mul_nonneg (by norm_num) (mul_nonneg h22 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (mul_nonneg (by norm_num) (mul_nonneg h25 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h39)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h36 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h39)) (mul_nonneg (by norm_num) (mul_nonneg h39 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg square5 (add_nonneg square6 square7)) (add_nonneg square8 (add_nonneg square9 square10)))) (add_nonneg (add_nonneg (add_nonneg square11 square12) (add_nonneg square13 (add_nonneg square14 square15))) (add_nonneg (add_nonneg square16 (add_nonneg square17 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, take032_0, take032_1, take032_2, take032_3, take032_4, take032_5, take032_6, take032_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take032_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take032_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take032_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take032_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take032_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take032_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take032_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take032_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell032
end E128Session82f0.QFull
