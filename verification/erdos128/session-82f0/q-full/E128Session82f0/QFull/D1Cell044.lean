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

def take044_0 (w : W) : W := fun i => match i.val with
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

def take044_1 (w : W) : W := fun i => match i.val with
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

def take044_2 (w : W) : W := fun i => match i.val with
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
  | 10 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))
  | 11 => w 11
  | _ => 0

def take044_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take044_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take044_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | _ => w 12

def take044_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take044_7 (w : W) : W := fun i => match i.val with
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

def take044_8 (w : W) : W := fun i => match i.val with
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

theorem cell044 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h24 : 0 ≤ f11 w)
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
    (_h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (_h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ (-(cut34 w)))
    (h41 : 0 ≤ (-(cut42 w))) : Good w := by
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
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi0 : 0 ≤ w 1 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut34 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap0 : ∀ i, 0 ≤ take044_0 w i ∧ take044_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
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
  have mass0 : mass (take044_0 w) = mass w / 2 := by
    norm_num [mass, take044_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi1 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap1 : ∀ i, 0 ≤ take044_1 w i ∧ take044_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take044_1 w) = mass w / 2 := by
    norm_num [mass, take044_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi2 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut42 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap2 : ∀ i, 0 ≤ take044_2 w i ∧ take044_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take044_2 w) = mass w / 2 := by
    norm_num [mass, take044_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi3 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut42 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap3 : ∀ i, 0 ≤ take044_3 w i ∧ take044_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take044_3 w) = mass w / 2 := by
    norm_num [mass, take044_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut42 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap4 : ∀ i, 0 ≤ take044_4 w i ∧ take044_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take044_4 w) = mass w / 2 := by
    norm_num [mass, take044_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut42 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi5 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap5 : ∀ i, 0 ≤ take044_5 w i ∧ take044_5 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take044_5 w) = mass w / 2 := by
    norm_num [mass, take044_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi6 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap6 : ∀ i, 0 ≤ take044_6 w i ∧ take044_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take044_6 w) = mass w / 2 := by
    norm_num [mass, take044_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap7 : ∀ i, 0 ≤ take044_7 w i ∧ take044_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take044_7 w) = mass w / 2 := by
    norm_num [mass, take044_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42] ; ring
  have cap8 : ∀ i, 0 ≤ take044_8 w i ∧ take044_8 w i ≤ w i := by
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
  have mass8 : mass (take044_8 w) = mass w / 2 := by
    norm_num [mass, take044_8] ; ring
  have square0 : 0 ≤ (19 / 100000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + ((-5) * (w 3) + (w 4 + (-4) * (w 5)))) + ((6 * (w 6) + (2 * (w 7) + (-2) * (w 8))) + ((w 9 + 3 * (w 10)) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (139 / 125000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + 3 * (w 2))) + ((-2) * (w 3) + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (3 * (w 7) + (-4) * (w 8))) + (((-2) * (w 9) + 2 * (w 10)) + ((-4) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (213 / 1000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (6 * (w 4) + 3 * (w 5)))) + ((4 * (w 6) + ((-6) * (w 8) + 2 * (w 9))) + ((-5) * (w 10) + (w 11 + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((3677 / 62500 : ℝ) * (energy (take044_0 w)) + (9633 / 200000 : ℝ) * (energy (take044_1 w))) + ((243513 / 1000000 : ℝ) * (energy (take044_2 w)) + (118173 / 1000000 : ℝ) * (energy (take044_3 w)))) + (((41897 / 1000000 : ℝ) * (energy (take044_4 w)) + (7783 / 250000 : ℝ) * (energy (take044_5 w))) + ((1083 / 50000 : ℝ) * (energy (take044_6 w)) + ((50209 / 250000 : ℝ) * (energy (take044_7 w)) + (14737 / 62500 : ℝ) * (energy (take044_8 w)))))) := by
    calc
      0 ≤ ((((((((299 / 50000 : ℝ) * ((w 0) * (f2 w)) + (1201 / 200000 : ℝ) * ((w 0) * (f16 w))) + ((869 / 125000 : ℝ) * ((w 0) * (f17 w)) + ((34667 / 200000 : ℝ) * ((w 0) * (f19 w)) + (3493 / 200000 : ℝ) * ((w 0) * ((-(cut34 w))))))) + (((38829 / 200000 : ℝ) * ((w 1) * (f19 w)) + (72031 / 500000 : ℝ) * ((w 3) * (f2 w))) + ((37531 / 250000 : ℝ) * ((w 3) * (f3 w)) + ((152013 / 1000000 : ℝ) * ((w 3) * (f8 w)) + (28387 / 200000 : ℝ) * ((w 3) * (f10 w)))))) + ((((125547 / 1000000 : ℝ) * ((w 3) * (f19 w)) + (21807 / 1000000 : ℝ) * ((w 3) * (f20 w))) + ((931 / 500000 : ℝ) * ((w 3) * ((-(cut30 w)))) + ((107183 / 1000000 : ℝ) * ((w 4) * (f7 w)) + (11863 / 100000 : ℝ) * ((w 4) * (f20 w))))) + (((911 / 4000 : ℝ) * ((w 6) * (f1 w)) + ((10663 / 1000000 : ℝ) * ((w 6) * (f3 w)) + (18769 / 200000 : ℝ) * ((w 6) * (f10 w)))) + ((4681 / 250000 : ℝ) * ((w 6) * (f19 w)) + ((7301 / 250000 : ℝ) * ((w 6) * (cut0 w)) + (21733 / 1000000 : ℝ) * ((w 6) * ((-(cut1 w))))))))) + (((((141 / 100000 : ℝ) * ((w 10) * (f20 w)) + (114311 / 500000 : ℝ) * ((w 12) * (f20 w))) + ((63981 / 500000 : ℝ) * ((f0 w) * (f2 w)) + ((36563 / 500000 : ℝ) * ((f0 w) * (f3 w)) + (25137 / 1000000 : ℝ) * ((f0 w) * (f14 w))))) + (((29643 / 500000 : ℝ) * ((f0 w) * (f20 w)) + (6513 / 40000 : ℝ) * ((f0 w) * (cut0 w))) + ((7159 / 500000 : ℝ) * ((f1 w) * (f14 w)) + ((2367 / 250000 : ℝ) * ((f1 w) * (f20 w)) + (54087 / 200000 : ℝ) * ((f2 w) * (f2 w)))))) + ((((441 / 125000 : ℝ) * ((f2 w) * (f3 w)) + (80443 / 500000 : ℝ) * ((f2 w) * (f9 w))) + ((79631 / 125000 : ℝ) * ((f2 w) * (f10 w)) + ((546813 / 1000000 : ℝ) * ((f2 w) * (f16 w)) + (271 / 15625 : ℝ) * ((f2 w) * (f18 w))))) + (((4979 / 200000 : ℝ) * ((f2 w) * (f20 w)) + ((46287 / 1000000 : ℝ) * ((f3 w) * (f3 w)) + (23689 / 100000 : ℝ) * ((f3 w) * (f19 w)))) + ((22731 / 500000 : ℝ) * ((f4 w) * (f6 w)) + ((119 / 125000 : ℝ) * ((f4 w) * (f13 w)) + (8779 / 500000 : ℝ) * ((f4 w) * (f20 w)))))))) + ((((((3701 / 500000 : ℝ) * ((f5 w) * (f6 w)) + (12879 / 1000000 : ℝ) * ((f5 w) * (f12 w))) + ((12003 / 250000 : ℝ) * ((f5 w) * (f19 w)) + ((5233 / 50000 : ℝ) * ((f5 w) * (f20 w)) + (110259 / 1000000 : ℝ) * ((f6 w) * (f6 w))))) + (((36767 / 500000 : ℝ) * ((f6 w) * (f20 w)) + (19899 / 250000 : ℝ) * ((f6 w) * ((-(cut30 w))))) + ((3139 / 1000000 : ℝ) * ((f6 w) * ((-(cut34 w)))) + ((32739 / 250000 : ℝ) * ((f7 w) * (f7 w)) + (113151 / 500000 : ℝ) * ((f7 w) * (f9 w)))))) + ((((4403 / 1000000 : ℝ) * ((f7 w) * (f12 w)) + (19907 / 125000 : ℝ) * ((f7 w) * (f16 w))) + ((4761 / 500000 : ℝ) * ((f7 w) * (f19 w)) + ((56219 / 500000 : ℝ) * ((f7 w) * (f20 w)) + (16079 / 1000000 : ℝ) * ((f9 w) * (cut0 w))))) + (((70711 / 1000000 : ℝ) * ((f10 w) * (f12 w)) + ((54683 / 200000 : ℝ) * ((f10 w) * (f14 w)) + (2783 / 40000 : ℝ) * ((f10 w) * (f19 w)))) + ((119 / 250000 : ℝ) * ((f10 w) * (f20 w)) + ((138959 / 1000000 : ℝ) * ((f10 w) * (cut0 w)) + (971 / 1000000 : ℝ) * ((f10 w) * ((-(cut34 w))))))))) + (((((145169 / 1000000 : ℝ) * ((f11 w) * (f19 w)) + (2231 / 125000 : ℝ) * ((f12 w) * (cut0 w))) + ((7813 / 250000 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((41533 / 1000000 : ℝ) * ((f12 w) * ((-(cut30 w)))) + (387 / 125000 : ℝ) * ((f13 w) * ((-(cut1 w))))))) + (((2219 / 40000 : ℝ) * ((f14 w) * (f16 w)) + ((8161 / 50000 : ℝ) * ((f14 w) * ((-(cut1 w)))) + (2597 / 200000 : ℝ) * ((f18 w) * (f19 w)))) + ((293279 / 1000000 : ℝ) * ((f19 w) * (f19 w)) + ((15749 / 1000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (639693 / 1000000 : ℝ) * ((f19 w) * ((-(cut42 w)))))))) + ((((1131 / 50000 : ℝ) * ((cut0 w) * ((-(cut34 w)))) + (7541 / 100000 : ℝ) * (((-(cut42 w))) * ((-(cut42 w))))) + ((19 / 100000 : ℝ) * (((((5 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + ((-5) * (w 3) + (w 4 + (-4) * (w 5)))) + ((6 * (w 6) + (2 * (w 7) + (-2) * (w 8))) + ((w 9 + 3 * (w 10)) + ((-3) * (w 11) + (-2) * (w 12)))))) ^ 2) + ((139 / 125000 : ℝ) * (((((3 * (w 0) + (3 * (w 1) + 3 * (w 2))) + ((-2) * (w 3) + ((-3) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (3 * (w 7) + (-4) * (w 8))) + (((-2) * (w 9) + 2 * (w 10)) + ((-4) * (w 11) + w 12))))) ^ 2) + (213 / 1000000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + (6 * (w 4) + 3 * (w 5)))) + ((4 * (w 6) + ((-6) * (w 8) + 2 * (w 9))) + ((-5) * (w 10) + (w 11 + 6 * (w 12)))))) ^ 2)))) + (((129 / 2000000 : ℝ) * (w 0 * w 0) + ((49 / 320000 : ℝ) * (w 0 * w 1) + (1131 / 8000000 : ℝ) * (w 0 * w 2))) + ((1187 / 8000000 : ℝ) * (w 0 * w 3) + ((941 / 8000000 : ℝ) * (w 0 * w 4) + (561 / 4000000 : ℝ) * (w 0 * w 5)))))))) + (((((((1447511 / 8000000 : ℝ) * (w 0 * w 6) + (1123 / 8000000 : ℝ) * (w 0 * w 7)) + ((591 / 4000000 : ℝ) * (w 0 * w 8) + ((519 / 4000000 : ℝ) * (w 0 * w 9) + (291 / 2000000 : ℝ) * (w 0 * w 10)))) + (((1087 / 8000000 : ℝ) * (w 0 * w 11) + (1073 / 8000000 : ℝ) * (w 0 * w 12)) + ((549 / 8000000 : ℝ) * (w 1 * w 1) + ((59 / 400000 : ℝ) * (w 1 * w 2) + (251 / 2000000 : ℝ) * (w 1 * w 3))))) + ((((559 / 4000000 : ℝ) * (w 1 * w 4) + (1099 / 8000000 : ℝ) * (w 1 * w 5)) + ((39 / 250000 : ℝ) * (w 1 * w 6) + ((293 / 2000000 : ℝ) * (w 1 * w 7) + (39 / 320000 : ℝ) * (w 1 * w 8)))) + (((1119 / 8000000 : ℝ) * (w 1 * w 9) + ((1117 / 8000000 : ℝ) * (w 1 * w 10) + (13 / 100000 : ℝ) * (w 1 * w 11))) + ((589 / 4000000 : ℝ) * (w 1 * w 12) + ((551 / 8000000 : ℝ) * (w 2 * w 2) + (563 / 4000000 : ℝ) * (w 2 * w 3)))))) + (((((141 / 1000000 : ℝ) * (w 2 * w 4) + (1173 / 8000000 : ℝ) * (w 2 * w 5)) + ((553 / 4000000 : ℝ) * (w 2 * w 6) + ((559 / 4000000 : ℝ) * (w 2 * w 7) + (1009 / 8000000 : ℝ) * (w 2 * w 8)))) + (((1097 / 8000000 : ℝ) * (w 2 * w 9) + (211 / 1600000 : ℝ) * (w 2 * w 10)) + ((549 / 4000000 : ℝ) * (w 2 * w 11) + ((307 / 2000000 : ℝ) * (w 2 * w 12) + (511 / 8000000 : ℝ) * (w 3 * w 3))))) + ((((25331 / 1000000 : ℝ) * (w 3 * w 4) + (9309 / 8000000 : ℝ) * (w 3 * w 5)) + ((621 / 4000000 : ℝ) * (w 3 * w 6) + ((111 / 800000 : ℝ) * (w 3 * w 7) + (1017 / 8000000 : ℝ) * (w 3 * w 8)))) + (((237 / 1600000 : ℝ) * (w 3 * w 9) + ((1071 / 8000000 : ℝ) * (w 3 * w 10) + (557 / 4000000 : ℝ) * (w 3 * w 11))) + ((59 / 400000 : ℝ) * (w 3 * w 12) + ((497 / 8000000 : ℝ) * (w 4 * w 4) + (1047 / 8000000 : ℝ) * (w 4 * w 5))))))) + ((((((47 / 400000 : ℝ) * (w 4 * w 6) + (133 / 1000000 : ℝ) * (w 4 * w 7)) + ((1347 / 8000000 : ℝ) * (w 4 * w 8) + ((1083 / 8000000 : ℝ) * (w 4 * w 9) + (1233 / 8000000 : ℝ) * (w 4 * w 10)))) + (((57 / 400000 : ℝ) * (w 4 * w 11) + (467 / 4000000 : ℝ) * (w 4 * w 12)) + ((51 / 800000 : ℝ) * (w 5 * w 5) + ((1113 / 8000000 : ℝ) * (w 5 * w 6) + (9 / 64000 : ℝ) * (w 5 * w 7))))) + ((((3 / 20000 : ℝ) * (w 5 * w 8) + (137 / 1000000 : ℝ) * (w 5 * w 9)) + ((607 / 4000000 : ℝ) * (w 5 * w 10) + ((1073 / 8000000 : ℝ) * (w 5 * w 11) + (979 / 8000000 : ℝ) * (w 5 * w 12)))) + (((467 / 8000000 : ℝ) * (w 6 * w 6) + ((553 / 4000000 : ℝ) * (w 6 * w 7) + (1229 / 8000000 : ℝ) * (w 6 * w 8))) + ((1029 / 8000000 : ℝ) * (w 6 * w 9) + ((1171 / 8000000 : ℝ) * (w 6 * w 10) + (551 / 4000000 : ℝ) * (w 6 * w 11)))))) + (((((2 / 15625 : ℝ) * (w 6 * w 12) + (23 / 320000 : ℝ) * (w 7 * w 7)) + ((1073 / 8000000 : ℝ) * (w 7 * w 8) + ((1073 / 8000000 : ℝ) * (w 7 * w 9) + (1127 / 8000000 : ℝ) * (w 7 * w 10)))) + (((533 / 4000000 : ℝ) * (w 7 * w 11) + ((283 / 2000000 : ℝ) * (w 7 * w 12) + (249 / 4000000 : ℝ) * (w 8 * w 8))) + ((301 / 2000000 : ℝ) * (w 8 * w 9) + ((469 / 4000000 : ℝ) * (w 8 * w 10) + (1197 / 8000000 : ℝ) * (w 8 * w 11))))) + ((((1263 / 8000000 : ℝ) * (w 8 * w 12) + (281 / 4000000 : ℝ) * (w 9 * w 9)) + ((113 / 800000 : ℝ) * (w 9 * w 10) + ((1149 / 8000000 : ℝ) * (w 9 * w 11) + (1047 / 8000000 : ℝ) * (w 9 * w 12)))) + (((61 / 1000000 : ℝ) * (w 10 * w 10) + ((1131 / 8000000 : ℝ) * (w 10 * w 11) + (1277 / 8000000 : ℝ) * (w 10 * w 12))) + ((571 / 8000000 : ℝ) * (w 11 * w 11) + ((33 / 250000 : ℝ) * (w 11 * w 12) + (461 / 8000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h15)) (mul_nonneg (by norm_num) (mul_nonneg h0 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h0 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h20)) (mul_nonneg (by norm_num) (mul_nonneg h4 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h16)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h16)) (mul_nonneg (by norm_num) (mul_nonneg h13 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h16)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (mul_nonneg (by norm_num) (mul_nonneg h18 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (mul_nonneg (by norm_num) (mul_nonneg h20 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h25)) (mul_nonneg (by norm_num) (mul_nonneg h20 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h32)) (mul_nonneg (by norm_num) (mul_nonneg h25 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (mul_nonneg (by norm_num) (mul_nonneg h26 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (mul_nonneg (by norm_num) (mul_nonneg h41 h41))) (add_nonneg square0 (add_nonneg square1 square2))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut42, take044_0, take044_1, take044_2, take044_3, take044_4, take044_5, take044_6, take044_7, take044_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take044_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take044_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take044_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take044_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take044_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take044_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take044_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take044_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take044_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell044
end E128Session82f0.QFull
