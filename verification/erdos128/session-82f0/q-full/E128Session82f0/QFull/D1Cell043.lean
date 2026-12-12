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

def take043_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))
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

def take043_1 (w : W) : W := fun i => match i.val with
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

def take043_2 (w : W) : W := fun i => match i.val with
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

def take043_3 (w : W) : W := fun i => match i.val with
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

def take043_4 (w : W) : W := fun i => match i.val with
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

def take043_5 (w : W) : W := fun i => match i.val with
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

def take043_6 (w : W) : W := fun i => match i.val with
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

def take043_7 (w : W) : W := fun i => match i.val with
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

def take043_8 (w : W) : W := fun i => match i.val with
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

theorem cell043 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (_h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ (-(cut34 w)))
    (h41 : 0 ≤ cut42 w)
    (h42 : 0 ≤ (-(cut43 w)))
    (h43 : 0 ≤ (-(cut44 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ ((-(cut44 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut43 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap0 : ∀ i, 0 ≤ take043_0 w i ∧ take043_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take043_0 w) = mass w / 2 := by
    norm_num [mass, take043_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut44 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut43 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap1 : ∀ i, 0 ≤ take043_1 w i ∧ take043_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take043_1 w) = mass w / 2 := by
    norm_num [mass, take043_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap2 : ∀ i, 0 ≤ take043_2 w i ∧ take043_2 w i ≤ w i := by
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
  have mass2 : mass (take043_2 w) = mass w / 2 := by
    norm_num [mass, take043_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap3 : ∀ i, 0 ≤ take043_3 w i ∧ take043_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take043_3 w) = mass w / 2 := by
    norm_num [mass, take043_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap4 : ∀ i, 0 ≤ take043_4 w i ∧ take043_4 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take043_4 w) = mass w / 2 := by
    norm_num [mass, take043_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut42 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap5 : ∀ i, 0 ≤ take043_5 w i ∧ take043_5 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take043_5 w) = mass w / 2 := by
    norm_num [mass, take043_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap6 : ∀ i, 0 ≤ take043_6 w i ∧ take043_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take043_6 w) = mass w / 2 := by
    norm_num [mass, take043_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut43 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut44 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap7 : ∀ i, 0 ≤ take043_7 w i ∧ take043_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take043_7 w) = mass w / 2 := by
    norm_num [mass, take043_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f19 w + ((-(cut1 w)) + cut42 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44] ; ring
  have cap8 : ∀ i, 0 ≤ take043_8 w i ∧ take043_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take043_8 w) = mass w / 2 := by
    norm_num [mass, take043_8] ; ring
  have square0 : 0 ≤ (7921 / 50000000 : ℝ) * (((((4 * (w 0) + (2 * (w 2) + (-4) * (w 3))) + (5 * (w 4) + ((-3) * (w 5) + 6 * (w 6)))) + (((-4) * (w 7) + (8 * (w 8) + 2 * (w 9))) + ((-8) * (w 10) + ((-8) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (34053 / 20000000 : ℝ) * (((((w 0 + w 1) + (2 * (w 3) + (3 * (w 4) + 4 * (w 5)))) + (((-(w 6)) + ((-4) * (w 7) + (-6) * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (9229 / 12500000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + 3 * (w 2))) + ((-2) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-3) * (w 7) + (-8) * (w 8))) + ((w 9 + w 10) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (6681 / 50000000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-(w 3)) + (w 4 + 3 * (w 5)))) + ((w 6 + (2 * (w 7) + (-5) * (w 8))) + (((-5) * (w 9) + (-7) * (w 10)) + (w 11 + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (831 / 50000000 : ℝ) * (((((3 * (w 0) + (-5) * (w 1)) + ((-6) * (w 3) + ((-4) * (w 4) + (-(w 5))))) + ((8 * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (6 * (w 10) + (8 * (w 11) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (77589 / 100000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (3 * (w 2) + (2 * (w 3) + w 5))) + (((-(w 6)) + ((-4) * (w 7) + (-3) * (w 8))) + (w 10 + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (76473 / 6250000 : ℝ) * (((((w 0 + w 1) + (w 2 + w 3)) + (((-(w 7)) + (-(w 8))) + ((-3) * (w 11) + 3 * (w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (29 / 25000000 : ℝ) * (((((w 0 + w 1) + (w 2 + w 6)) + ((w 7 + (-2) * (w 8)) + ((-3) * (w 9) + ((-4) * (w 10) + 2 * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (71497 / 100000000 : ℝ) * (((((7 * (w 0) + 2 * (w 1)) + (w 2 + ((-2) * (w 3) + w 4))) + ((3 * (w 6) + (2 * (w 7) + (-8) * (w 8))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (29081 / 100000000 : ℝ) * (((((4 * (w 0) + (w 1 + 3 * (w 2))) + ((-6) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + (((-3) * (w 6) + (4 * (w 7) + 3 * (w 8))) + (4 * (w 9) + (6 * (w 10) + (-8) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (738891 / 50000000 : ℝ) * ((((w 1 + w 3) + ((-2) * (w 8) + ((-(w 9)) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (23603 / 25000000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (w 2 + (w 3 + 3 * (w 4)))) + ((w 6 + ((-3) * (w 7) + w 8)) + (2 * (w 10) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((10601 / 10000000 : ℝ) * (energy (take043_0 w)) + (1809047 / 20000000 : ℝ) * (energy (take043_1 w))) + ((4318341 / 100000000 : ℝ) * (energy (take043_2 w)) + (7475021 / 50000000 : ℝ) * (energy (take043_3 w)))) + (((20640791 / 100000000 : ℝ) * (energy (take043_4 w)) + (614613 / 20000000 : ℝ) * (energy (take043_5 w))) + ((3750369 / 20000000 : ℝ) * (energy (take043_6 w)) + ((2508909 / 50000000 : ℝ) * (energy (take043_7 w)) + (24096853 / 100000000 : ℝ) * (energy (take043_8 w)))))) := by
    calc
      0 ≤ ((((((((14655443 / 100000000 : ℝ) * ((w 0) * (f4 w)) + (366007 / 100000000 : ℝ) * ((w 0) * (f7 w))) + ((5812061 / 100000000 : ℝ) * ((w 0) * (cut42 w)) + ((411841 / 5000000 : ℝ) * ((w 0) * ((-(cut43 w)))) + (9255743 / 100000000 : ℝ) * ((w 3) * (f0 w))))) + (((7348937 / 100000000 : ℝ) * ((w 3) * (f1 w)) + (5851569 / 25000000 : ℝ) * ((w 3) * (f3 w))) + ((244217 / 20000000 : ℝ) * ((w 3) * (f6 w)) + ((5718107 / 100000000 : ℝ) * ((w 3) * (f7 w)) + (1359401 / 25000000 : ℝ) * ((w 3) * (f8 w)))))) + ((((1153561 / 10000000 : ℝ) * ((w 3) * (f10 w)) + (6888277 / 100000000 : ℝ) * ((w 3) * (cut0 w))) + ((867963 / 100000000 : ℝ) * ((w 3) * (cut42 w)) + ((17087517 / 100000000 : ℝ) * ((w 3) * ((-(cut43 w)))) + (2094761 / 10000000 : ℝ) * ((w 6) * (f1 w))))) + (((1121523 / 25000000 : ℝ) * ((w 6) * (f2 w)) + ((3015141 / 25000000 : ℝ) * ((w 6) * (f10 w)) + (1580313 / 50000000 : ℝ) * ((w 6) * (f13 w)))) + ((5698807 / 50000000 : ℝ) * ((w 6) * (cut0 w)) + ((77129 / 10000000 : ℝ) * ((w 6) * ((-(cut1 w)))) + (12788043 / 100000000 : ℝ) * ((f0 w) * (f2 w))))))) + (((((19965829 / 100000000 : ℝ) * ((f0 w) * (f20 w)) + (13144777 / 100000000 : ℝ) * ((f0 w) * (cut0 w))) + ((38477 / 2500000 : ℝ) * ((f1 w) * (f2 w)) + ((110479 / 25000000 : ℝ) * ((f1 w) * (f20 w)) + (34197243 / 100000000 : ℝ) * ((f2 w) * (f2 w))))) + (((2293251 / 10000000 : ℝ) * ((f2 w) * (f5 w)) + ((7437421 / 100000000 : ℝ) * ((f2 w) * (f6 w)) + (14426231 / 25000000 : ℝ) * ((f2 w) * (f9 w)))) + ((101933 / 5000000 : ℝ) * ((f2 w) * (f12 w)) + ((32477399 / 100000000 : ℝ) * ((f2 w) * (f18 w)) + (278123 / 6250000 : ℝ) * ((f2 w) * (f19 w)))))) + ((((7793263 / 20000000 : ℝ) * ((f2 w) * (f20 w)) + (20884433 / 50000000 : ℝ) * ((f2 w) * ((-(cut1 w))))) + ((20032567 / 100000000 : ℝ) * ((f2 w) * ((-(cut13 w)))) + ((51621 / 50000000 : ℝ) * ((f4 w) * (f6 w)) + (2208011 / 100000000 : ℝ) * ((f4 w) * (f13 w))))) + (((1422671 / 50000000 : ℝ) * ((f4 w) * (f20 w)) + ((4036557 / 100000000 : ℝ) * ((f5 w) * (f19 w)) + (2500137 / 20000000 : ℝ) * ((f5 w) * (f20 w)))) + ((25093593 / 100000000 : ℝ) * ((f5 w) * ((-(cut34 w)))) + ((10783 / 50000000 : ℝ) * ((f6 w) * (f7 w)) + (17533 / 20000000 : ℝ) * ((f6 w) * (f17 w)))))))) + ((((((1947809 / 20000000 : ℝ) * ((f6 w) * (f18 w)) + (221193 / 20000000 : ℝ) * ((f6 w) * ((-(cut1 w))))) + ((134383 / 100000000 : ℝ) * ((f6 w) * ((-(cut43 w)))) + ((1054387 / 12500000 : ℝ) * ((f7 w) * (f20 w)) + (776691 / 12500000 : ℝ) * ((f7 w) * ((-(cut34 w))))))) + (((1686521 / 12500000 : ℝ) * ((f9 w) * (f20 w)) + (4133989 / 50000000 : ℝ) * ((f10 w) * (f14 w))) + ((6202213 / 100000000 : ℝ) * ((f10 w) * (f20 w)) + ((2440489 / 12500000 : ℝ) * ((f10 w) * (cut0 w)) + (2831991 / 100000000 : ℝ) * ((f10 w) * ((-(cut1 w)))))))) + ((((7057481 / 100000000 : ℝ) * ((f10 w) * ((-(cut30 w)))) + (424937 / 20000000 : ℝ) * ((f10 w) * (cut42 w))) + ((455743 / 25000000 : ℝ) * ((f12 w) * (f14 w)) + ((3595389 / 100000000 : ℝ) * ((f12 w) * (f18 w)) + (2683231 / 25000000 : ℝ) * ((f12 w) * (cut0 w))))) + (((10207 / 1250000 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((1383467 / 12500000 : ℝ) * ((f13 w) * (f14 w)) + (1905577 / 12500000 : ℝ) * ((f14 w) * (f16 w)))) + ((5008649 / 100000000 : ℝ) * ((f14 w) * ((-(cut34 w)))) + ((91339 / 5000000 : ℝ) * ((f16 w) * ((-(cut44 w)))) + (23489553 / 100000000 : ℝ) * ((f18 w) * (f19 w))))))) + (((((72327 / 100000000 : ℝ) * ((f18 w) * ((-(cut13 w)))) + (1925341 / 20000000 : ℝ) * ((f19 w) * ((-(cut1 w))))) + ((2938403 / 50000000 : ℝ) * ((f19 w) * ((-(cut43 w)))) + ((442719 / 6250000 : ℝ) * ((f20 w) * ((-(cut1 w)))) + (850449 / 100000000 : ℝ) * ((f20 w) * ((-(cut43 w))))))) + (((6401191 / 100000000 : ℝ) * ((cut0 w) * ((-(cut34 w)))) + ((7921 / 50000000 : ℝ) * (((((4 * (w 0) + (2 * (w 2) + (-4) * (w 3))) + (5 * (w 4) + ((-3) * (w 5) + 6 * (w 6)))) + (((-4) * (w 7) + (8 * (w 8) + 2 * (w 9))) + ((-8) * (w 10) + ((-8) * (w 11) + 4 * (w 12)))))) ^ 2) + (34053 / 20000000 : ℝ) * (((((w 0 + w 1) + (2 * (w 3) + (3 * (w 4) + 4 * (w 5)))) + (((-(w 6)) + ((-4) * (w 7) + (-6) * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + 5 * (w 12)))))) ^ 2))) + ((9229 / 12500000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + 3 * (w 2))) + ((-2) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-3) * (w 7) + (-8) * (w 8))) + ((w 9 + w 10) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2) + ((6681 / 50000000 : ℝ) * (((((8 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-(w 3)) + (w 4 + 3 * (w 5)))) + ((w 6 + (2 * (w 7) + (-5) * (w 8))) + (((-5) * (w 9) + (-7) * (w 10)) + (w 11 + 3 * (w 12)))))) ^ 2) + (831 / 50000000 : ℝ) * (((((3 * (w 0) + (-5) * (w 1)) + ((-6) * (w 3) + ((-4) * (w 4) + (-(w 5))))) + ((8 * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (6 * (w 10) + (8 * (w 11) + (-8) * (w 12)))))) ^ 2))))) + ((((77589 / 100000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (3 * (w 2) + (2 * (w 3) + w 5))) + (((-(w 6)) + ((-4) * (w 7) + (-3) * (w 8))) + (w 10 + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2) + (76473 / 6250000 : ℝ) * (((((w 0 + w 1) + (w 2 + w 3)) + (((-(w 7)) + (-(w 8))) + ((-3) * (w 11) + 3 * (w 12))))) ^ 2)) + ((29 / 25000000 : ℝ) * (((((w 0 + w 1) + (w 2 + w 6)) + ((w 7 + (-2) * (w 8)) + ((-3) * (w 9) + ((-4) * (w 10) + 2 * (w 11)))))) ^ 2) + ((71497 / 100000000 : ℝ) * (((((7 * (w 0) + 2 * (w 1)) + (w 2 + ((-2) * (w 3) + w 4))) + ((3 * (w 6) + (2 * (w 7) + (-8) * (w 8))) + (w 10 + ((-2) * (w 11) + w 12))))) ^ 2) + (29081 / 100000000 : ℝ) * (((((4 * (w 0) + (w 1 + 3 * (w 2))) + ((-6) * (w 3) + ((-5) * (w 4) + (-2) * (w 5)))) + (((-3) * (w 6) + (4 * (w 7) + 3 * (w 8))) + (4 * (w 9) + (6 * (w 10) + (-8) * (w 12)))))) ^ 2)))) + (((738891 / 50000000 : ℝ) * ((((w 1 + w 3) + ((-2) * (w 8) + ((-(w 9)) + w 12)))) ^ 2) + ((23603 / 25000000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (w 2 + (w 3 + 3 * (w 4)))) + ((w 6 + ((-3) * (w 7) + w 8)) + (2 * (w 10) + ((-5) * (w 11) + 6 * (w 12)))))) ^ 2) + (5829 / 3200000000 : ℝ) * (w 0 * w 0))) + ((5217 / 1600000000 : ℝ) * (w 0 * w 1) + ((5513 / 1600000000 : ℝ) * (w 0 * w 2) + (5429 / 1600000000 : ℝ) * (w 0 * w 3)))))))) + (((((((5321 / 1600000000 : ℝ) * (w 0 * w 4) + (1137 / 320000000 : ℝ) * (w 0 * w 5)) + ((5327 / 1600000000 : ℝ) * (w 0 * w 6) + ((5463 / 1600000000 : ℝ) * (w 0 * w 7) + (4857 / 1600000000 : ℝ) * (w 0 * w 8)))) + (((4771 / 1600000000 : ℝ) * (w 0 * w 9) + (37 / 12800000 : ℝ) * (w 0 * w 10)) + ((5553 / 1600000000 : ℝ) * (w 0 * w 11) + ((5661 / 1600000000 : ℝ) * (w 0 * w 12) + (1081 / 640000000 : ℝ) * (w 1 * w 1))))) + ((((1073 / 320000000 : ℝ) * (w 1 * w 2) + (5409 / 1600000000 : ℝ) * (w 1 * w 3)) + ((5381 / 1600000000 : ℝ) * (w 1 * w 4) + ((1053 / 320000000 : ℝ) * (w 1 * w 5) + (5339 / 1600000000 : ℝ) * (w 1 * w 6)))) + (((5187 / 1600000000 : ℝ) * (w 1 * w 7) + ((5541 / 1600000000 : ℝ) * (w 1 * w 8) + (5439 / 1600000000 : ℝ) * (w 1 * w 9))) + ((5613 / 1600000000 : ℝ) * (w 1 * w 10) + ((1033 / 320000000 : ℝ) * (w 1 * w 11) + (5497 / 1600000000 : ℝ) * (w 1 * w 12)))))) + (((((5453 / 3200000000 : ℝ) * (w 2 * w 2) + (5449 / 1600000000 : ℝ) * (w 2 * w 3)) + ((5357 / 1600000000 : ℝ) * (w 2 * w 4) + ((5481 / 1600000000 : ℝ) * (w 2 * w 5) + (5331 / 1600000000 : ℝ) * (w 2 * w 6)))) + (((5323 / 1600000000 : ℝ) * (w 2 * w 7) + ((5069 / 1600000000 : ℝ) * (w 2 * w 8) + (5159 / 1600000000 : ℝ) * (w 2 * w 9))) + ((41 / 12800000 : ℝ) * (w 2 * w 10) + ((1057 / 320000000 : ℝ) * (w 2 * w 11) + (1117 / 320000000 : ℝ) * (w 2 * w 12))))) + ((((5157 / 3200000000 : ℝ) * (w 3 * w 3) + (5209 / 1600000000 : ℝ) * (w 3 * w 4)) + ((5221 / 1600000000 : ℝ) * (w 3 * w 5) + ((5327 / 1600000000 : ℝ) * (w 3 * w 6) + (5463 / 1600000000 : ℝ) * (w 3 * w 7)))) + (((1093 / 320000000 : ℝ) * (w 3 * w 8) + ((5539 / 1600000000 : ℝ) * (w 3 * w 9) + (5489 / 1600000000 : ℝ) * (w 3 * w 10))) + ((5281 / 1600000000 : ℝ) * (w 3 * w 11) + ((5149 / 1600000000 : ℝ) * (w 3 * w 12) + (5037 / 3200000000 : ℝ) * (w 4 * w 4))))))) + ((((((1061 / 320000000 : ℝ) * (w 4 * w 5) + (5219 / 1600000000 : ℝ) * (w 4 * w 6)) + ((5707 / 1600000000 : ℝ) * (w 4 * w 7) + ((213 / 64000000 : ℝ) * (w 4 * w 8) + (5383 / 1600000000 : ℝ) * (w 4 * w 9)))) + (((5381 / 1600000000 : ℝ) * (w 4 * w 10) + ((5749 / 1600000000 : ℝ) * (w 4 * w 11) + (4849 / 1600000000 : ℝ) * (w 4 * w 12))) + ((5317 / 3200000000 : ℝ) * (w 5 * w 5) + ((5423 / 1600000000 : ℝ) * (w 5 * w 6) + (5463 / 1600000000 : ℝ) * (w 5 * w 7))))) + ((((5369 / 1600000000 : ℝ) * (w 5 * w 8) + (5267 / 1600000000 : ℝ) * (w 5 * w 9)) + ((5121 / 1600000000 : ℝ) * (w 5 * w 10) + ((5313 / 1600000000 : ℝ) * (w 5 * w 11) + (1081 / 320000000 : ℝ) * (w 5 * w 12)))) + (((5241 / 3200000000 : ℝ) * (w 6 * w 6) + ((5521 / 1600000000 : ℝ) * (w 6 * w 7) + (1047 / 320000000 : ℝ) * (w 6 * w 8))) + ((5261 / 1600000000 : ℝ) * (w 6 * w 9) + ((5323 / 1600000000 : ℝ) * (w 6 * w 10) + (5643 / 1600000000 : ℝ) * (w 6 * w 11)))))) + (((((5127 / 1600000000 : ℝ) * (w 6 * w 12) + (209 / 128000000 : ℝ) * (w 7 * w 7)) + ((5307 / 1600000000 : ℝ) * (w 7 * w 8) + ((5157 / 1600000000 : ℝ) * (w 7 * w 9) + (4963 / 1600000000 : ℝ) * (w 7 * w 10)))) + (((1063 / 320000000 : ℝ) * (w 7 * w 11) + ((5631 / 1600000000 : ℝ) * (w 7 * w 12) + (5197 / 3200000000 : ℝ) * (w 8 * w 8))) + ((5607 / 1600000000 : ℝ) * (w 8 * w 9) + ((237 / 64000000 : ℝ) * (w 8 * w 10) + (5541 / 1600000000 : ℝ) * (w 8 * w 11))))) + ((((5089 / 1600000000 : ℝ) * (w 8 * w 12) + (5697 / 3200000000 : ℝ) * (w 9 * w 9)) + ((5887 / 1600000000 : ℝ) * (w 9 * w 10) + ((1043 / 320000000 : ℝ) * (w 9 * w 11) + (5307 / 1600000000 : ℝ) * (w 9 * w 12)))) + (((5821 / 3200000000 : ℝ) * (w 10 * w 10) + ((4989 / 1600000000 : ℝ) * (w 10 * w 11) + (5337 / 1600000000 : ℝ) * (w 10 * w 12))) + ((5437 / 3200000000 : ℝ) * (w 11 * w 11) + ((5401 / 1600000000 : ℝ) * (w 11 * w 12) + (5173 / 3200000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h17)) (mul_nonneg (by norm_num) (mul_nonneg h0 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h42)) (mul_nonneg (by norm_num) (mul_nonneg h3 h13))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h14)) (mul_nonneg (by norm_num) (mul_nonneg h3 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h20)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h42)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (mul_nonneg (by norm_num) (mul_nonneg h6 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h35)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (mul_nonneg (by norm_num) (mul_nonneg h19 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h31)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h43)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg square0 square1)) (add_nonneg square2 (add_nonneg square3 square4)))) (add_nonneg (add_nonneg (add_nonneg square5 square6) (add_nonneg square7 (add_nonneg square8 square9))) (add_nonneg (add_nonneg square10 (add_nonneg square11 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, cut43, cut44, take043_0, take043_1, take043_2, take043_3, take043_4, take043_5, take043_6, take043_7, take043_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take043_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take043_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take043_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take043_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take043_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take043_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take043_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take043_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take043_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell043
end E128Session82f0.QFull
