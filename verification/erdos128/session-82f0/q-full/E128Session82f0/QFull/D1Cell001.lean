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

def take001_0 (w : W) : W := fun i => match i.val with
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

def take001_1 (w : W) : W := fun i => match i.val with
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

def take001_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take001_3 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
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
  | _ => 0

def take001_4 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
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
  | _ => w 12

def take001_5 (w : W) : W := fun i => match i.val with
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

def take001_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 1 + (w 2 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take001_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take001_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take001_9 (w : W) : W := fun i => match i.val with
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

def take001_10 (w : W) : W := fun i => match i.val with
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

theorem cell001 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (_h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ cut1 w)
    (h36 : 0 ≤ (-(cut2 w)))
    (h37 : 0 ≤ cut3 w)
    (h38 : 0 ≤ cut4 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap0 : ∀ i, 0 ≤ take001_0 w i ∧ take001_0 w i ≤ w i := by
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
  have mass0 : mass (take001_0 w) = mass w / 2 := by
    norm_num [mass, take001_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap1 : ∀ i, 0 ≤ take001_1 w i ∧ take001_1 w i ≤ w i := by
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
  have mass1 : mass (take001_1 w) = mass w / 2 := by
    norm_num [mass, take001_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut4 w + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap2 : ∀ i, 0 ≤ take001_2 w i ∧ take001_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take001_2 w) = mass w / 2 := by
    norm_num [mass, take001_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi3 : 0 ≤ w 0 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap3 : ∀ i, 0 ≤ take001_3 w i ∧ take001_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take001_3 w) = mass w / 2 := by
    norm_num [mass, take001_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut3 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap4 : ∀ i, 0 ≤ take001_4 w i ∧ take001_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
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
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take001_4 w) = mass w / 2 := by
    norm_num [mass, take001_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f17 w)) + (f18 w + (cut0 w + cut4 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (cut3 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap5 : ∀ i, 0 ≤ take001_5 w i ∧ take001_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take001_5 w) = mass w / 2 := by
    norm_num [mass, take001_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f4 w + f13 w) + (2 * (f18 w) + 2 * (cut4 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + (w 2 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f8 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap6 : ∀ i, 0 ≤ take001_6 w i ∧ take001_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take001_6 w) = mass w / 2 := by
    norm_num [mass, take001_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f17 w)) + ((f18 w + cut0 w) + (cut4 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut4 w + w 7) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap7 : ∀ i, 0 ≤ take001_7 w i ∧ take001_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass7 : mass (take001_7 w) = mass w / 2 := by
    norm_num [mass, take001_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f18 w)) + (f19 w + (cut0 w + cut4 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut4 w + (w 7 + w 8)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap8 : ∀ i, 0 ≤ take001_8 w i ∧ take001_8 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take001_8 w) = mass w / 2 := by
    norm_num [mass, take001_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap9 : ∀ i, 0 ≤ take001_9 w i ∧ take001_9 w i ≤ w i := by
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
  have mass9 : mass (take001_9 w) = mass w / 2 := by
    norm_num [mass, take001_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4] ; ring
  have cap10 : ∀ i, 0 ≤ take001_10 w i ∧ take001_10 w i ≤ w i := by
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
  have mass10 : mass (take001_10 w) = mass w / 2 := by
    norm_num [mass, take001_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((9 / 250 : ℝ) * (energy (take001_0 w)) + (51 / 1000 : ℝ) * (energy (take001_1 w))) + ((9 / 200 : ℝ) * (energy (take001_2 w)) + ((37 / 1000 : ℝ) * (energy (take001_3 w)) + (7 / 100 : ℝ) * (energy (take001_4 w))))) + (((133 / 1000 : ℝ) * (energy (take001_5 w)) + ((1 / 250 : ℝ) * (energy (take001_6 w)) + (219 / 1000 : ℝ) * (energy (take001_7 w)))) + ((29 / 125 : ℝ) * (energy (take001_8 w)) + ((73 / 1000 : ℝ) * (energy (take001_9 w)) + (1 / 10 : ℝ) * (energy (take001_10 w)))))) := by
    calc
      0 ≤ ((((((((59 / 200 : ℝ) * ((w 4) * (f4 w)) + (31 / 1000 : ℝ) * ((w 4) * (f7 w))) + ((61 / 250 : ℝ) * ((w 4) * (f8 w)) + ((19 / 200 : ℝ) * ((w 4) * (f9 w)) + (3 / 1000 : ℝ) * ((w 4) * (f13 w))))) + (((33 / 1000 : ℝ) * ((w 4) * (f17 w)) + (93 / 1000 : ℝ) * ((w 4) * ((-(cut2 w))))) + ((181 / 1000 : ℝ) * ((w 4) * (cut4 w)) + ((371 / 1000 : ℝ) * ((w 7) * (f2 w)) + (27 / 250 : ℝ) * ((w 8) * (f1 w)))))) + ((((49 / 250 : ℝ) * ((w 8) * (f2 w)) + (19 / 200 : ℝ) * ((w 8) * (f16 w))) + ((11 / 250 : ℝ) * ((w 10) * (f10 w)) + ((57 / 250 : ℝ) * ((w 12) * (f10 w)) + (93 / 1000 : ℝ) * ((f0 w) * (f2 w))))) + (((3 / 200 : ℝ) * ((f0 w) * (f6 w)) + (113 / 1000 : ℝ) * ((f0 w) * (f10 w))) + ((37 / 500 : ℝ) * ((f0 w) * (f16 w)) + ((63 / 1000 : ℝ) * ((f0 w) * (cut4 w)) + (281 / 500 : ℝ) * ((f1 w) * (f2 w))))))) + (((((3 / 50 : ℝ) * ((f1 w) * (f6 w)) + (43 / 1000 : ℝ) * ((f1 w) * (f15 w))) + ((779 / 1000 : ℝ) * ((f1 w) * (f17 w)) + ((499 / 1000 : ℝ) * ((f1 w) * (f19 w)) + (113 / 1000 : ℝ) * ((f1 w) * (f20 w))))) + (((69 / 100 : ℝ) * ((f1 w) * (cut0 w)) + (1 / 40 : ℝ) * ((f1 w) * (cut1 w))) + ((229 / 500 : ℝ) * ((f1 w) * (cut4 w)) + ((49 / 200 : ℝ) * ((f2 w) * (f2 w)) + (229 / 1000 : ℝ) * ((f2 w) * (f4 w)))))) + ((((43 / 500 : ℝ) * ((f2 w) * (f5 w)) + (151 / 250 : ℝ) * ((f2 w) * (f8 w))) + ((63 / 1000 : ℝ) * ((f2 w) * (f9 w)) + ((257 / 1000 : ℝ) * ((f2 w) * (f19 w)) + (4 / 125 : ℝ) * ((f2 w) * (cut1 w))))) + (((7 / 250 : ℝ) * ((f3 w) * (f4 w)) + ((13 / 1000 : ℝ) * ((f3 w) * (f6 w)) + (2 / 125 : ℝ) * ((f4 w) * (f6 w)))) + ((1 / 20 : ℝ) * ((f4 w) * (f8 w)) + ((69 / 500 : ℝ) * ((f4 w) * (f16 w)) + (87 / 1000 : ℝ) * ((f4 w) * (cut0 w)))))))) + ((((((89 / 500 : ℝ) * ((f4 w) * (cut1 w)) + (1 / 100 : ℝ) * ((f4 w) * (cut4 w))) + ((13 / 200 : ℝ) * ((f5 w) * (cut1 w)) + ((9 / 100 : ℝ) * ((f5 w) * (cut3 w)) + (53 / 500 : ℝ) * ((f5 w) * (cut4 w))))) + (((3 / 50 : ℝ) * ((f6 w) * (f8 w)) + (31 / 200 : ℝ) * ((f6 w) * (f10 w))) + ((13 / 250 : ℝ) * ((f6 w) * (f17 w)) + ((43 / 1000 : ℝ) * ((f8 w) * (f15 w)) + (19 / 40 : ℝ) * ((f8 w) * (f17 w)))))) + ((((697 / 1000 : ℝ) * ((f8 w) * (f18 w)) + (301 / 1000 : ℝ) * ((f8 w) * (f19 w))) + ((113 / 1000 : ℝ) * ((f8 w) * (f20 w)) + ((69 / 100 : ℝ) * ((f8 w) * (cut0 w)) + (1 / 40 : ℝ) * ((f8 w) * (cut1 w))))) + (((699 / 1000 : ℝ) * ((f8 w) * (cut4 w)) + ((13 / 1000 : ℝ) * ((f9 w) * (cut1 w)) + (1 / 5 : ℝ) * ((f9 w) * (cut4 w)))) + ((11 / 250 : ℝ) * ((f10 w) * (f10 w)) + ((17 / 1000 : ℝ) * ((f10 w) * (f16 w)) + (69 / 500 : ℝ) * ((f10 w) * (f17 w))))))) + (((((27 / 1000 : ℝ) * ((f10 w) * ((-(cut2 w)))) + (71 / 200 : ℝ) * ((f10 w) * (cut4 w))) + ((43 / 1000 : ℝ) * ((f15 w) * (cut0 w)) + ((243 / 1000 : ℝ) * ((f16 w) * (cut4 w)) + (48 / 125 : ℝ) * ((f17 w) * (f17 w))))) + (((149 / 500 : ℝ) * ((f17 w) * (cut0 w)) + (7 / 250 : ℝ) * ((f18 w) * (f18 w))) + ((233 / 1000 : ℝ) * ((f18 w) * (f19 w)) + ((277 / 1000 : ℝ) * ((f19 w) * (f19 w)) + (9 / 200 : ℝ) * ((f19 w) * (cut0 w)))))) + ((((69 / 250 : ℝ) * ((f19 w) * (cut4 w)) + (1 / 200 : ℝ) * ((cut0 w) * (cut1 w))) + ((1 / 500 : ℝ) * ((cut1 w) * (cut3 w)) + ((3 / 1000 : ℝ) * ((cut3 w) * (cut4 w)) + (209 / 64000 : ℝ) * (w 0 * w 0)))) + (((213 / 32000 : ℝ) * (w 0 * w 1) + ((269 / 32000 : ℝ) * (w 0 * w 2) + (57 / 6400 : ℝ) * (w 0 * w 3))) + ((289 / 32000 : ℝ) * (w 0 * w 4) + ((309 / 32000 : ℝ) * (w 0 * w 5) + (49 / 6400 : ℝ) * (w 0 * w 6)))))))) + (((((((61 / 6400 : ℝ) * (w 0 * w 7) + (49 / 6400 : ℝ) * (w 0 * w 8)) + ((261 / 32000 : ℝ) * (w 0 * w 9) + ((293 / 32000 : ℝ) * (w 0 * w 10) + (9 / 1280 : ℝ) * (w 0 * w 11)))) + (((49 / 6400 : ℝ) * (w 0 * w 12) + (217 / 64000 : ℝ) * (w 1 * w 1)) + ((241 / 32000 : ℝ) * (w 1 * w 2) + ((289 / 32000 : ℝ) * (w 1 * w 3) + (261 / 32000 : ℝ) * (w 1 * w 4))))) + ((((313 / 32000 : ℝ) * (w 1 * w 5) + (313 / 32000 : ℝ) * (w 1 * w 6)) + ((49 / 6400 : ℝ) * (w 1 * w 7) + ((249 / 32000 : ℝ) * (w 1 * w 8) + (233 / 32000 : ℝ) * (w 1 * w 9)))) + (((297 / 32000 : ℝ) * (w 1 * w 10) + ((229 / 32000 : ℝ) * (w 1 * w 11) + (281 / 32000 : ℝ) * (w 1 * w 12))) + ((53 / 12800 : ℝ) * (w 2 * w 2) + ((249 / 32000 : ℝ) * (w 2 * w 3) + (57 / 6400 : ℝ) * (w 2 * w 4)))))) + (((((273 / 32000 : ℝ) * (w 2 * w 5) + (61 / 6400 : ℝ) * (w 2 * w 6)) + ((269 / 32000 : ℝ) * (w 2 * w 7) + ((273 / 32000 : ℝ) * (w 2 * w 8) + (257 / 32000 : ℝ) * (w 2 * w 9)))) + (((289 / 32000 : ℝ) * (w 2 * w 10) + (57 / 6400 : ℝ) * (w 2 * w 11)) + ((273 / 32000 : ℝ) * (w 2 * w 12) + ((297 / 64000 : ℝ) * (w 3 * w 3) + (301 / 32000 : ℝ) * (w 3 * w 4))))) + ((((257 / 32000 : ℝ) * (w 3 * w 5) + (257 / 32000 : ℝ) * (w 3 * w 6)) + ((221 / 32000 : ℝ) * (w 3 * w 7) + ((9 / 1280 : ℝ) * (w 3 * w 8) + (273 / 32000 : ℝ) * (w 3 * w 9)))) + (((273 / 32000 : ℝ) * (w 3 * w 10) + ((269 / 32000 : ℝ) * (w 3 * w 11) + (321 / 32000 : ℝ) * (w 3 * w 12))) + ((61 / 12800 : ℝ) * (w 4 * w 4) + ((229 / 32000 : ℝ) * (w 4 * w 5) + (261 / 32000 : ℝ) * (w 4 * w 6))))))) + ((((((257 / 32000 : ℝ) * (w 4 * w 7) + (261 / 32000 : ℝ) * (w 4 * w 8)) + ((373 / 32000 : ℝ) * (w 4 * w 9) + ((49 / 6400 : ℝ) * (w 4 * w 10) + (273 / 32000 : ℝ) * (w 4 * w 11)))) + (((557 / 1280 : ℝ) * (w 4 * w 12) + (217 / 64000 : ℝ) * (w 5 * w 5)) + ((281 / 32000 : ℝ) * (w 5 * w 6) + ((49 / 6400 : ℝ) * (w 5 * w 7) + (313 / 32000 : ℝ) * (w 5 * w 8))))) + ((((297 / 32000 : ℝ) * (w 5 * w 9) + (233 / 32000 : ℝ) * (w 5 * w 10)) + ((293 / 32000 : ℝ) * (w 5 * w 11) + ((281 / 32000 : ℝ) * (w 5 * w 12) + (217 / 64000 : ℝ) * (w 6 * w 6)))) + (((341 / 32000 : ℝ) * (w 6 * w 7) + ((249 / 32000 : ℝ) * (w 6 * w 8) + (297 / 32000 : ℝ) * (w 6 * w 9))) + ((53 / 6400 : ℝ) * (w 6 * w 10) + ((261 / 32000 : ℝ) * (w 6 * w 11) + (217 / 32000 : ℝ) * (w 6 * w 12)))))) + (((((273 / 64000 : ℝ) * (w 7 * w 7) + (309 / 32000 : ℝ) * (w 7 * w 8)) + ((261 / 32000 : ℝ) * (w 7 * w 9) + ((261 / 32000 : ℝ) * (w 7 * w 10) + (289 / 32000 : ℝ) * (w 7 * w 11)))) + (((213 / 32000 : ℝ) * (w 7 * w 12) + (5273 / 64000 : ℝ) * (w 8 * w 8)) + ((53 / 6400 : ℝ) * (w 8 * w 9) + ((297 / 32000 : ℝ) * (w 8 * w 10) + (261 / 32000 : ℝ) * (w 8 * w 11))))) + ((((249 / 32000 : ℝ) * (w 8 * w 12) + (249 / 64000 : ℝ) * (w 9 * w 9)) + ((313 / 32000 : ℝ) * (w 9 * w 10) + ((49 / 6400 : ℝ) * (w 9 * w 11) + (53 / 6400 : ℝ) * (w 9 * w 12)))) + (((249 / 64000 : ℝ) * (w 10 * w 10) + ((277 / 32000 : ℝ) * (w 10 * w 11) + (53 / 6400 : ℝ) * (w 10 * w 12))) + ((241 / 64000 : ℝ) * (w 11 * w 11) + ((293 / 32000 : ℝ) * (w 11 * w 12) + (281 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h17)) (mul_nonneg (by norm_num) (mul_nonneg h4 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h30)) (mul_nonneg (by norm_num) (mul_nonneg h4 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h14)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h15)) (mul_nonneg (by norm_num) (mul_nonneg h8 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h19)) (mul_nonneg (by norm_num) (mul_nonneg h14 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h34)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h29)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h35)) (mul_nonneg (by norm_num) (mul_nonneg h17 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h18 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h28)) (mul_nonneg (by norm_num) (mul_nonneg h21 h30)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h29)) (mul_nonneg (by norm_num) (mul_nonneg h23 h30))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h38)) (mul_nonneg (by norm_num) (mul_nonneg h30 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut2, cut3, cut4, take001_0, take001_1, take001_2, take001_3, take001_4, take001_5, take001_6, take001_7, take001_8, take001_9, take001_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take001_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take001_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take001_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take001_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take001_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take001_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take001_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take001_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take001_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take001_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take001_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell001
end E128Session82f0.QFull
