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

def take009_0 (w : W) : W := fun i => match i.val with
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

def take009_1 (w : W) : W := fun i => match i.val with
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

def take009_2 (w : W) : W := fun i => match i.val with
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

def take009_3 (w : W) : W := fun i => match i.val with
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

def take009_4 (w : W) : W := fun i => match i.val with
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

def take009_5 (w : W) : W := fun i => match i.val with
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

def take009_6 (w : W) : W := fun i => match i.val with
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

def take009_7 (w : W) : W := fun i => match i.val with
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
  | 11 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))
  | _ => w 12

def take009_8 (w : W) : W := fun i => match i.val with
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

theorem cell009 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h35 : 0 ≤ cut1 w)
    (_h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ (-(cut3 w)))
    (h38 : 0 ≤ (-(cut7 w)))
    (h39 : 0 ≤ cut10 w)
    (h40 : 0 ≤ (-(cut11 w))) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap0 : ∀ i, 0 ≤ take009_0 w i ∧ take009_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take009_0 w) = mass w / 2 := by
    norm_num [mass, take009_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap1 : ∀ i, 0 ≤ take009_1 w i ∧ take009_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take009_1 w) = mass w / 2 := by
    norm_num [mass, take009_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut10 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap2 : ∀ i, 0 ≤ take009_2 w i ∧ take009_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take009_2 w) = mass w / 2 := by
    norm_num [mass, take009_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut10 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap3 : ∀ i, 0 ≤ take009_3 w i ∧ take009_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take009_3 w) = mass w / 2 := by
    norm_num [mass, take009_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut3 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap4 : ∀ i, 0 ≤ take009_4 w i ∧ take009_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take009_4 w) = mass w / 2 := by
    norm_num [mass, take009_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut7 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap5 : ∀ i, 0 ≤ take009_5 w i ∧ take009_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take009_5 w) = mass w / 2 := by
    norm_num [mass, take009_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut11 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap6 : ∀ i, 0 ≤ take009_6 w i ∧ take009_6 w i ≤ w i := by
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
  have mass6 : mass (take009_6 w) = mass w / 2 := by
    norm_num [mass, take009_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut11 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi7 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f0 w + f2 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap7 : ∀ i, 0 ≤ take009_7 w i ∧ take009_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take009_7 w) = mass w / 2 := by
    norm_num [mass, take009_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11] ; ring
  have cap8 : ∀ i, 0 ≤ take009_8 w i ∧ take009_8 w i ≤ w i := by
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
  have mass8 : mass (take009_8 w) = mass w / 2 := by
    norm_num [mass, take009_8] ; ring
  have square0 : 0 ≤ (29 / 5000 : ℝ) * (((((2 * (w 0) + w 1) + ((-(w 2)) + (2 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + (-(w 9)))) + ((-3) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (23 / 10000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-6) * (w 3) + 2 * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + (-3) * (w 8))) + (3 * (w 9) + (3 * (w 10) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((181 / 2500 : ℝ) * (energy (take009_0 w)) + (57 / 2000 : ℝ) * (energy (take009_1 w))) + ((31 / 2500 : ℝ) * (energy (take009_2 w)) + (1359 / 5000 : ℝ) * (energy (take009_3 w)))) + (((361 / 5000 : ℝ) * (energy (take009_4 w)) + (41 / 2500 : ℝ) * (energy (take009_5 w))) + ((3473 / 10000 : ℝ) * (energy (take009_6 w)) + ((141 / 10000 : ℝ) * (energy (take009_7 w)) + (1649 / 10000 : ℝ) * (energy (take009_8 w)))))) := by
    calc
      0 ≤ ((((((((33 / 1250 : ℝ) * ((w 0) * (f8 w)) + (23 / 2000 : ℝ) * ((w 0) * (f17 w))) + ((653 / 10000 : ℝ) * ((w 1) * (f7 w)) + ((103 / 10000 : ℝ) * ((w 1) * (f19 w)) + (173 / 5000 : ℝ) * ((w 3) * (f2 w))))) + (((1037 / 10000 : ℝ) * ((w 3) * (f4 w)) + (5763 / 10000 : ℝ) * ((w 3) * (f8 w))) + ((39 / 10000 : ℝ) * ((w 3) * ((-(cut3 w)))) + ((1679 / 10000 : ℝ) * ((w 5) * (cut1 w)) + (333 / 1250 : ℝ) * ((w 6) * (f1 w)))))) + ((((317 / 10000 : ℝ) * ((w 6) * (f2 w)) + (1199 / 10000 : ℝ) * ((w 6) * (f3 w))) + ((201 / 10000 : ℝ) * ((w 6) * (f7 w)) + ((33 / 1250 : ℝ) * ((w 10) * (f19 w)) + (1313 / 10000 : ℝ) * ((w 12) * (f20 w))))) + (((943 / 5000 : ℝ) * ((w 12) * (cut1 w)) + ((2809 / 10000 : ℝ) * ((f0 w) * (f2 w)) + (181 / 1250 : ℝ) * ((f0 w) * (f12 w)))) + ((1131 / 10000 : ℝ) * ((f0 w) * (f20 w)) + ((751 / 5000 : ℝ) * ((f0 w) * (cut0 w)) + (11 / 625 : ℝ) * ((f0 w) * ((-(cut11 w))))))))) + (((((19 / 2500 : ℝ) * ((f1 w) * (f2 w)) + (19 / 2000 : ℝ) * ((f1 w) * (f20 w))) + ((1091 / 10000 : ℝ) * ((f2 w) * (f7 w)) + ((78 / 625 : ℝ) * ((f2 w) * (f9 w)) + (321 / 2500 : ℝ) * ((f2 w) * (f10 w))))) + (((4461 / 10000 : ℝ) * ((f2 w) * (f16 w)) + ((47 / 1250 : ℝ) * ((f2 w) * (f19 w)) + (366 / 625 : ℝ) * ((f2 w) * (cut1 w)))) + ((29 / 2500 : ℝ) * ((f2 w) * (cut10 w)) + ((307 / 5000 : ℝ) * ((f4 w) * (f10 w)) + (117 / 10000 : ℝ) * ((f4 w) * (f12 w)))))) + ((((1 / 500 : ℝ) * ((f4 w) * (f13 w)) + (143 / 10000 : ℝ) * ((f4 w) * (f20 w))) + ((171 / 5000 : ℝ) * ((f4 w) * (cut0 w)) + ((1111 / 10000 : ℝ) * ((f4 w) * (cut1 w)) + (39 / 2500 : ℝ) * ((f5 w) * (f12 w))))) + (((3 / 400 : ℝ) * ((f5 w) * (cut1 w)) + ((533 / 10000 : ℝ) * ((f5 w) * ((-(cut11 w)))) + (3 / 400 : ℝ) * ((f6 w) * (cut10 w)))) + ((74 / 625 : ℝ) * ((f7 w) * (f7 w)) + ((347 / 10000 : ℝ) * ((f7 w) * (f16 w)) + (363 / 5000 : ℝ) * ((f7 w) * (f17 w)))))))) + ((((((1353 / 5000 : ℝ) * ((f7 w) * (f20 w)) + (1467 / 5000 : ℝ) * ((f7 w) * (cut0 w))) + ((1377 / 10000 : ℝ) * ((f7 w) * (cut1 w)) + ((127 / 1000 : ℝ) * ((f7 w) * ((-(cut3 w)))) + (71 / 1250 : ℝ) * ((f8 w) * (f16 w))))) + (((3 / 400 : ℝ) * ((f8 w) * (cut0 w)) + (581 / 10000 : ℝ) * ((f8 w) * (cut1 w))) + ((63 / 5000 : ℝ) * ((f8 w) * (cut10 w)) + ((337 / 10000 : ℝ) * ((f9 w) * (f16 w)) + (1349 / 10000 : ℝ) * ((f9 w) * (f17 w)))))) + ((((1301 / 10000 : ℝ) * ((f10 w) * (f12 w)) + (11 / 2000 : ℝ) * ((f10 w) * (f13 w))) + ((49 / 1000 : ℝ) * ((f10 w) * (f14 w)) + ((409 / 10000 : ℝ) * ((f10 w) * (f20 w)) + (1481 / 5000 : ℝ) * ((f10 w) * (cut1 w))))) + (((27 / 1250 : ℝ) * ((f10 w) * ((-(cut3 w)))) + ((471 / 10000 : ℝ) * ((f10 w) * ((-(cut11 w)))) + (1199 / 5000 : ℝ) * ((f12 w) * (f19 w)))) + ((1621 / 10000 : ℝ) * ((f12 w) * ((-(cut11 w)))) + ((1 / 500 : ℝ) * ((f13 w) * ((-(cut3 w)))) + (263 / 1250 : ℝ) * ((f16 w) * (cut10 w))))))) + (((((33 / 1250 : ℝ) * ((f17 w) * (f17 w)) + (753 / 10000 : ℝ) * ((f17 w) * (f18 w))) + ((943 / 10000 : ℝ) * ((f17 w) * (f19 w)) + ((1659 / 10000 : ℝ) * ((f18 w) * (cut1 w)) + (77 / 5000 : ℝ) * ((f18 w) * ((-(cut7 w))))))) + (((741 / 10000 : ℝ) * ((f18 w) * ((-(cut11 w)))) + ((83 / 2000 : ℝ) * ((f19 w) * (cut0 w)) + (239 / 1000 : ℝ) * ((f19 w) * (cut1 w)))) + ((1 / 200 : ℝ) * ((f19 w) * ((-(cut7 w)))) + ((1019 / 5000 : ℝ) * ((f20 w) * ((-(cut7 w)))) + (213 / 10000 : ℝ) * ((f20 w) * (cut10 w)))))) + ((((929 / 10000 : ℝ) * ((cut0 w) * ((-(cut3 w)))) + (347 / 2500 : ℝ) * ((cut0 w) * ((-(cut7 w))))) + ((4193 / 10000 : ℝ) * ((cut1 w) * (cut10 w)) + ((631 / 2000 : ℝ) * ((cut1 w) * ((-(cut11 w)))) + (477 / 2000 : ℝ) * (((-(cut7 w))) * ((-(cut11 w))))))) + (((29 / 5000 : ℝ) * (((((2 * (w 0) + w 1) + ((-(w 2)) + (2 * (w 5) + 2 * (w 6)))) + ((w 7 + ((-2) * (w 8) + (-(w 9)))) + ((-3) * (w 10) + ((-(w 11)) + w 12))))) ^ 2) + ((23 / 10000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (2 * (w 2) + ((-6) * (w 3) + 2 * (w 4)))) + (((-2) * (w 5) + (3 * (w 6) + (-3) * (w 8))) + (3 * (w 9) + (3 * (w 10) + (-2) * (w 11)))))) ^ 2) + (569 / 640000 : ℝ) * (w 0 * w 0))) + ((1 / 512 : ℝ) * (w 0 * w 1) + ((513 / 320000 : ℝ) * (w 0 * w 2) + (121 / 64000 : ℝ) * (w 0 * w 3)))))))) + (((((((469 / 320000 : ℝ) * (w 0 * w 4) + (497 / 320000 : ℝ) * (w 0 * w 5)) + ((493 / 320000 : ℝ) * (w 0 * w 6) + ((489 / 320000 : ℝ) * (w 0 * w 7) + (749 / 320000 : ℝ) * (w 0 * w 8)))) + (((533 / 320000 : ℝ) * (w 0 * w 9) + (561 / 320000 : ℝ) * (w 0 * w 10)) + ((697 / 320000 : ℝ) * (w 0 * w 11) + ((581 / 320000 : ℝ) * (w 0 * w 12) + (617 / 640000 : ℝ) * (w 1 * w 1))))) + ((((537 / 320000 : ℝ) * (w 1 * w 2) + (437 / 320000 : ℝ) * (w 1 * w 3)) + ((21 / 12800 : ℝ) * (w 1 * w 4) + ((489 / 320000 : ℝ) * (w 1 * w 5) + (549 / 320000 : ℝ) * (w 1 * w 6)))) + (((513 / 320000 : ℝ) * (w 1 * w 7) + ((129 / 64000 : ℝ) * (w 1 * w 8) + (589 / 320000 : ℝ) * (w 1 * w 9))) + ((617 / 320000 : ℝ) * (w 1 * w 10) + ((1 / 512 : ℝ) * (w 1 * w 11) + (121 / 64000 : ℝ) * (w 1 * w 12)))))) + (((((521 / 640000 : ℝ) * (w 2 * w 2) + (677 / 320000 : ℝ) * (w 2 * w 3)) + ((573 / 320000 : ℝ) * (w 2 * w 4) + ((133 / 64000 : ℝ) * (w 2 * w 5) + (597 / 320000 : ℝ) * (w 2 * w 6)))) + (((1 / 512 : ℝ) * (w 2 * w 7) + ((113 / 64000 : ℝ) * (w 2 * w 8) + (509 / 320000 : ℝ) * (w 2 * w 9))) + ((101 / 64000 : ℝ) * (w 2 * w 10) + ((577 / 320000 : ℝ) * (w 2 * w 11) + (589 / 320000 : ℝ) * (w 2 * w 12))))) + ((((257 / 640000 : ℝ) * (w 3 * w 3) + (697 / 320000 : ℝ) * (w 3 * w 4)) + ((501 / 320000 : ℝ) * (w 3 * w 5) + ((157 / 64000 : ℝ) * (w 3 * w 6) + (589 / 320000 : ℝ) * (w 3 * w 7)))) + (((401 / 320000 : ℝ) * (w 3 * w 8) + ((697 / 320000 : ℝ) * (w 3 * w 9) + (757 / 320000 : ℝ) * (w 3 * w 10))) + ((89 / 64000 : ℝ) * (w 3 * w 11) + ((117 / 64000 : ℝ) * (w 3 * w 12) + (561 / 640000 : ℝ) * (w 4 * w 4))))))) + ((((((621 / 320000 : ℝ) * (w 4 * w 5) + (521 / 320000 : ℝ) * (w 4 * w 6)) + ((581 / 320000 : ℝ) * (w 4 * w 7) + ((117 / 64000 : ℝ) * (w 4 * w 8) + (529 / 320000 : ℝ) * (w 4 * w 9)))) + (((21 / 12800 : ℝ) * (w 4 * w 10) + ((113 / 64000 : ℝ) * (w 4 * w 11) + (577 / 320000 : ℝ) * (w 4 * w 12))) + ((489 / 640000 : ℝ) * (w 5 * w 5) + ((517 / 320000 : ℝ) * (w 5 * w 6) + (109 / 64000 : ℝ) * (w 5 * w 7))))) + ((((549 / 320000 : ℝ) * (w 5 * w 8) + (653 / 320000 : ℝ) * (w 5 * w 9)) + ((713 / 320000 : ℝ) * (w 5 * w 10) + ((529 / 320000 : ℝ) * (w 5 * w 11) + (541 / 320000 : ℝ) * (w 5 * w 12)))) + (((417 / 640000 : ℝ) * (w 6 * w 6) + ((541 / 320000 : ℝ) * (w 6 * w 7) + (141 / 64000 : ℝ) * (w 6 * w 8))) + ((521 / 320000 : ℝ) * (w 6 * w 9) + ((549 / 320000 : ℝ) * (w 6 * w 10) + (653 / 320000 : ℝ) * (w 6 * w 11)))))) + (((((101 / 64000 : ℝ) * (w 6 * w 12) + (537 / 640000 : ℝ) * (w 7 * w 7)) + ((573 / 320000 : ℝ) * (w 7 * w 8) + ((581 / 320000 : ℝ) * (w 7 * w 9) + (609 / 320000 : ℝ) * (w 7 * w 10)))) + (((553 / 320000 : ℝ) * (w 7 * w 11) + ((113 / 64000 : ℝ) * (w 7 * w 12) + (481 / 640000 : ℝ) * (w 8 * w 8))) + ((117 / 64000 : ℝ) * (w 8 * w 9) + ((517 / 320000 : ℝ) * (w 8 * w 10) + (21 / 12800 : ℝ) * (w 8 * w 11))))) + ((((601 / 320000 : ℝ) * (w 8 * w 12) + (497 / 640000 : ℝ) * (w 9 * w 9)) + ((461 / 320000 : ℝ) * (w 9 * w 10) + ((597 / 320000 : ℝ) * (w 9 * w 11) + (577 / 320000 : ℝ) * (w 9 * w 12)))) + (((361 / 640000 : ℝ) * (w 10 * w 10) + ((529 / 320000 : ℝ) * (w 10 * w 11) + (121 / 64000 : ℝ) * (w 10 * w 12))) + ((569 / 640000 : ℝ) * (w 11 * w 11) + ((517 / 320000 : ℝ) * (w 11 * w 12) + (529 / 640000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h21)) (mul_nonneg (by norm_num) (mul_nonneg h0 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h17)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h32)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h25)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h13 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (mul_nonneg (by norm_num) (mul_nonneg h17 h25)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h18 h25))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (mul_nonneg (by norm_num) (mul_nonneg h20 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (mul_nonneg (by norm_num) (mul_nonneg h21 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h29)) (mul_nonneg (by norm_num) (mul_nonneg h22 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h40)) (mul_nonneg (by norm_num) (mul_nonneg h25 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h37)) (mul_nonneg (by norm_num) (mul_nonneg h29 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h35)) (mul_nonneg (by norm_num) (mul_nonneg h31 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h38 h40))))) (add_nonneg (add_nonneg square0 (add_nonneg square1 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut7, cut10, cut11, take009_0, take009_1, take009_2, take009_3, take009_4, take009_5, take009_6, take009_7, take009_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take009_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take009_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take009_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take009_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take009_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take009_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take009_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take009_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take009_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell009
end E128Session82f0.QFull
