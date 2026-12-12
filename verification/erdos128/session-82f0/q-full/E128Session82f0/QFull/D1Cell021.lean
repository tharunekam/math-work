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

def take021_0 (w : W) : W := fun i => match i.val with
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

def take021_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take021_2 (w : W) : W := fun i => match i.val with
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

def take021_3 (w : W) : W := fun i => match i.val with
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

def take021_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take021_5 (w : W) : W := fun i => match i.val with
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

def take021_6 (w : W) : W := fun i => match i.val with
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

def take021_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take021_8 (w : W) : W := fun i => match i.val with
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

def take021_9 (w : W) : W := fun i => match i.val with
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

theorem cell021 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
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
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ cut23 w)
    (h43 : 0 ≤ (-(cut24 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi0 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap0 : ∀ i, 0 ≤ take021_0 w i ∧ take021_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take021_0 w) = mass w / 2 := by
    norm_num [mass, take021_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut23 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi1 : 0 ≤ w 6 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut24 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap1 : ∀ i, 0 ≤ take021_1 w i ∧ take021_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take021_1 w) = mass w / 2 := by
    norm_num [mass, take021_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap2 : ∀ i, 0 ≤ take021_2 w i ∧ take021_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take021_2 w) = mass w / 2 := by
    norm_num [mass, take021_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap3 : ∀ i, 0 ≤ take021_3 w i ∧ take021_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take021_3 w) = mass w / 2 := by
    norm_num [mass, take021_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap4 : ∀ i, 0 ≤ take021_4 w i ∧ take021_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take021_4 w) = mass w / 2 := by
    norm_num [mass, take021_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap5 : ∀ i, 0 ≤ take021_5 w i ∧ take021_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
  have mass5 : mass (take021_5 w) = mass w / 2 := by
    norm_num [mass, take021_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi6 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap6 : ∀ i, 0 ≤ take021_6 w i ∧ take021_6 w i ≤ w i := by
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
  have mass6 : mass (take021_6 w) = mass w / 2 := by
    norm_num [mass, take021_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut24 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut23 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap7 : ∀ i, 0 ≤ take021_7 w i ∧ take021_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take021_7 w) = mass w / 2 := by
    norm_num [mass, take021_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap8 : ∀ i, 0 ≤ take021_8 w i ∧ take021_8 w i ≤ w i := by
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
  have mass8 : mass (take021_8 w) = mass w / 2 := by
    norm_num [mass, take021_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi9 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap9 : ∀ i, 0 ≤ take021_9 w i ∧ take021_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take021_9 w) = mass w / 2 := by
    norm_num [mass, take021_9] ; ring
  have square0 : 0 ≤ (47 / 2000000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + 2 * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + (-2) * (w 5)))) + ((7 * (w 6) + ((-4) * (w 7) + (-5) * (w 8))) + (3 * (w 10) + (3 * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (27 / 1250000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + (-2) * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + w 5))) + ((w 6 + ((-4) * (w 7) + (-5) * (w 8))) + (w 9 + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (259 / 1000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 4 * (w 2))) + ((-7) * (w 3) + ((-2) * (w 4) + (-(w 5))))) + ((8 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + (4 * (w 9) + ((-2) * (w 10) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (3149 / 10000000 : ℝ) * (((((4 * (w 0) + ((-4) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (5 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + (((-8) * (w 9) + (-3) * (w 10)) + (3 * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (429 / 625000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + w 2)) + ((-5) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-(w 7)) + 6 * (w 9))) + (w 10 + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (1471 / 5000000 : ℝ) * (((((8 * (w 0) + (-(w 1))) + ((-6) * (w 3) + (3 * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (-7) * (w 8)) + (2 * (w 9) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (2249 / 5000000 : ℝ) * (((((w 0 + (-(w 1))) + (3 * (w 2) + ((-3) * (w 3) + (-(w 4))))) + (((-2) * (w 5) + (3 * (w 6) + 3 * (w 7))) + (w 8 + ((-2) * (w 9) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (1311 / 250000 : ℝ) * (((((w 1 + (-2) * (w 2)) + (3 * (w 3) + (w 4 + 3 * (w 5)))) + (((-4) * (w 6) + ((-2) * (w 7) + (-3) * (w 8))) + ((-(w 9)) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (5933 / 2500000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + ((-2) * (w 8) + w 9)) + ((-(w 10)) + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (72 / 15625 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + (w 3 + ((-2) * (w 4) + (-2) * (w 6)))) + (((-3) * (w 7) + ((-(w 8)) + 3 * (w 9))) + ((-2) * (w 10) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((723659 / 10000000 : ℝ) * (energy (take021_0 w)) + (123341 / 2500000 : ℝ) * (energy (take021_1 w))) + ((1097613 / 10000000 : ℝ) * (energy (take021_2 w)) + ((392679 / 5000000 : ℝ) * (energy (take021_3 w)) + (2074703 / 10000000 : ℝ) * (energy (take021_4 w))))) + (((17069 / 2500000 : ℝ) * (energy (take021_5 w)) + (1970007 / 10000000 : ℝ) * (energy (take021_6 w))) + ((81211 / 1000000 : ℝ) * (energy (take021_7 w)) + ((107837 / 2000000 : ℝ) * (energy (take021_8 w)) + (57429 / 400000 : ℝ) * (energy (take021_9 w)))))) := by
    calc
      0 ≤ ((((((((2099939 / 5000000 : ℝ) * ((w 1) * (f2 w)) + (3899 / 1000000 : ℝ) * ((w 1) * (f6 w))) + ((1535419 / 10000000 : ℝ) * ((w 1) * (f13 w)) + ((39 / 62500 : ℝ) * ((w 1) * (f18 w)) + (1024609 / 10000000 : ℝ) * ((w 1) * (f19 w))))) + (((795393 / 10000000 : ℝ) * ((w 2) * (f2 w)) + (1779153 / 10000000 : ℝ) * ((w 4) * (f2 w))) + ((1906461 / 10000000 : ℝ) * ((w 4) * (f10 w)) + ((117831 / 5000000 : ℝ) * ((w 4) * (f12 w)) + (1165759 / 10000000 : ℝ) * ((w 4) * (f19 w)))))) + ((((1044047 / 5000000 : ℝ) * ((w 4) * (cut13 w)) + (14969 / 125000 : ℝ) * ((w 4) * (cut23 w))) + ((31607 / 1000000 : ℝ) * ((w 6) * (f5 w)) + ((2761 / 62500 : ℝ) * ((w 6) * (f6 w)) + (955239 / 10000000 : ℝ) * ((f0 w) * (f10 w))))) + (((109877 / 5000000 : ℝ) * ((f0 w) * (f14 w)) + ((411767 / 5000000 : ℝ) * ((f0 w) * (f20 w)) + (349967 / 10000000 : ℝ) * ((f0 w) * (cut21 w)))) + ((264321 / 10000000 : ℝ) * ((f1 w) * (f20 w)) + ((480229 / 5000000 : ℝ) * ((f1 w) * ((-(cut24 w)))) + (4445249 / 10000000 : ℝ) * ((f2 w) * (f4 w))))))) + (((((496103 / 5000000 : ℝ) * ((f2 w) * (f6 w)) + (1875813 / 10000000 : ℝ) * ((f2 w) * (f9 w))) + ((116463 / 1250000 : ℝ) * ((f2 w) * (f10 w)) + ((813499 / 2500000 : ℝ) * ((f2 w) * (f16 w)) + (15887 / 1000000 : ℝ) * ((f2 w) * (cut0 w))))) + (((855933 / 5000000 : ℝ) * ((f2 w) * ((-(cut1 w)))) + ((712333 / 10000000 : ℝ) * ((f2 w) * ((-(cut14 w)))) + (1806221 / 5000000 : ℝ) * ((f2 w) * (cut21 w)))) + ((64219 / 2000000 : ℝ) * ((f2 w) * (cut23 w)) + ((1111541 / 10000000 : ℝ) * ((f3 w) * (f19 w)) + (135713 / 500000 : ℝ) * ((f4 w) * (f19 w)))))) + ((((551209 / 5000000 : ℝ) * ((f4 w) * (f20 w)) + (2991171 / 10000000 : ℝ) * ((f4 w) * (cut0 w))) + ((564221 / 5000000 : ℝ) * ((f4 w) * (cut13 w)) + ((40163 / 125000 : ℝ) * ((f4 w) * ((-(cut22 w)))) + (209443 / 2500000 : ℝ) * ((f4 w) * (cut23 w))))) + (((184417 / 1000000 : ℝ) * ((f5 w) * (cut23 w)) + ((721119 / 10000000 : ℝ) * ((f6 w) * (f8 w)) + (18081 / 2500000 : ℝ) * ((f6 w) * (f20 w)))) + ((27017 / 5000000 : ℝ) * ((f6 w) * ((-(cut24 w)))) + ((4676061 / 10000000 : ℝ) * ((f8 w) * (f10 w)) + (132719 / 10000000 : ℝ) * ((f8 w) * (f12 w)))))))) + ((((((4129811 / 10000000 : ℝ) * ((f8 w) * (f19 w)) + (288381 / 10000000 : ℝ) * ((f8 w) * (cut0 w))) + ((43181 / 400000 : ℝ) * ((f9 w) * (f20 w)) + ((370259 / 2000000 : ℝ) * ((f9 w) * (cut0 w)) + (58321 / 625000 : ℝ) * ((f9 w) * (cut21 w))))) + (((190233 / 1000000 : ℝ) * ((f12 w) * (f15 w)) + (1832233 / 10000000 : ℝ) * ((f12 w) * ((-(cut1 w))))) + ((62843 / 1250000 : ℝ) * ((f14 w) * ((-(cut22 w)))) + ((45311 / 10000000 : ℝ) * ((f15 w) * ((-(cut22 w)))) + (38899 / 5000000 : ℝ) * ((f18 w) * (f20 w)))))) + ((((897 / 16000 : ℝ) * ((f18 w) * ((-(cut24 w)))) + (1000291 / 10000000 : ℝ) * ((f19 w) * (f19 w))) + ((2309883 / 10000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + ((461051 / 2000000 : ℝ) * ((f19 w) * ((-(cut14 w)))) + (123237 / 2500000 : ℝ) * ((f20 w) * ((-(cut1 w))))))) + (((841999 / 10000000 : ℝ) * ((f20 w) * (cut13 w)) + ((455549 / 10000000 : ℝ) * ((f20 w) * ((-(cut20 w)))) + (56139 / 10000000 : ℝ) * ((f20 w) * (cut23 w)))) + ((1295419 / 10000000 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + ((189411 / 10000000 : ℝ) * ((cut0 w) * (cut13 w)) + (581419 / 10000000 : ℝ) * ((cut0 w) * ((-(cut20 w))))))))) + (((((173333 / 10000000 : ℝ) * ((cut0 w) * ((-(cut24 w)))) + (21739 / 5000000 : ℝ) * (((-(cut1 w))) * (cut13 w))) + ((190427 / 5000000 : ℝ) * ((cut13 w) * ((-(cut14 w)))) + ((1169317 / 5000000 : ℝ) * (((-(cut14 w))) * (cut23 w)) + (78459 / 2500000 : ℝ) * ((cut21 w) * ((-(cut22 w))))))) + (((1398997 / 10000000 : ℝ) * ((cut21 w) * (cut23 w)) + ((202169 / 2500000 : ℝ) * ((cut21 w) * ((-(cut24 w)))) + (47 / 2000000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + 2 * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + (-2) * (w 5)))) + ((7 * (w 6) + ((-4) * (w 7) + (-5) * (w 8))) + (3 * (w 10) + (3 * (w 11) + w 12))))) ^ 2))) + ((27 / 1250000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + (-2) * (w 2))) + ((-2) * (w 3) + (8 * (w 4) + w 5))) + ((w 6 + ((-4) * (w 7) + (-5) * (w 8))) + (w 9 + ((-2) * (w 11) + 5 * (w 12)))))) ^ 2) + ((259 / 1000000 : ℝ) * (((((2 * (w 0) + ((-6) * (w 1) + 4 * (w 2))) + ((-7) * (w 3) + ((-2) * (w 4) + (-(w 5))))) + ((8 * (w 6) + (3 * (w 7) + (-2) * (w 8))) + (4 * (w 9) + ((-2) * (w 10) + (-3) * (w 12)))))) ^ 2) + (3149 / 10000000 : ℝ) * (((((4 * (w 0) + ((-4) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + (5 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + (((-8) * (w 9) + (-3) * (w 10)) + (3 * (w 11) + 5 * (w 12)))))) ^ 2))))) + ((((429 / 625000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + w 2)) + ((-5) * (w 3) + (3 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-(w 7)) + 6 * (w 9))) + (w 10 + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) + (1471 / 5000000 : ℝ) * (((((8 * (w 0) + (-(w 1))) + ((-6) * (w 3) + (3 * (w 4) + 2 * (w 5)))) + (((-2) * (w 6) + (-7) * (w 8)) + (2 * (w 9) + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2)) + ((2249 / 5000000 : ℝ) * (((((w 0 + (-(w 1))) + (3 * (w 2) + ((-3) * (w 3) + (-(w 4))))) + (((-2) * (w 5) + (3 * (w 6) + 3 * (w 7))) + (w 8 + ((-2) * (w 9) + (-(w 12))))))) ^ 2) + ((1311 / 250000 : ℝ) * (((((w 1 + (-2) * (w 2)) + (3 * (w 3) + (w 4 + 3 * (w 5)))) + (((-4) * (w 6) + ((-2) * (w 7) + (-3) * (w 8))) + ((-(w 9)) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) + (5933 / 2500000 : ℝ) * (((((3 * (w 0) + ((-2) * (w 1) + w 2)) + ((-3) * (w 3) + (2 * (w 4) + (-(w 5))))) + ((2 * (w 6) + ((-2) * (w 8) + w 9)) + ((-(w 10)) + ((-(w 11)) + w 12))))) ^ 2)))) + (((72 / 15625 : ℝ) * (((((2 * (w 0) + 2 * (w 1)) + (w 3 + ((-2) * (w 4) + (-2) * (w 6)))) + (((-3) * (w 7) + ((-(w 8)) + 3 * (w 9))) + ((-2) * (w 10) + ((-2) * (w 11) + w 12))))) ^ 2) + ((1127 / 640000000 : ℝ) * (w 0 * w 0) + (811 / 64000000 : ℝ) * (w 0 * w 1))) + ((3671 / 320000000 : ℝ) * (w 0 * w 2) + ((5411 / 320000000 : ℝ) * (w 0 * w 3) + (2263 / 320000000 : ℝ) * (w 0 * w 4)))))))) + (((((((667 / 64000000 : ℝ) * (w 0 * w 5) + (3887 / 320000000 : ℝ) * (w 0 * w 6)) + ((4447 / 320000000 : ℝ) * (w 0 * w 7) + ((5967 / 320000000 : ℝ) * (w 0 * w 8) + (2927 / 320000000 : ℝ) * (w 0 * w 9)))) + (((727 / 64000000 : ℝ) * (w 0 * w 10) + (5063 / 320000000 : ℝ) * (w 0 * w 11)) + ((2251 / 320000000 : ℝ) * (w 0 * w 12) + ((3207 / 640000000 : ℝ) * (w 1 * w 1) + (3751 / 320000000 : ℝ) * (w 1 * w 2))))) + ((((3443 / 320000000 : ℝ) * (w 1 * w 3) + (5319 / 320000000 : ℝ) * (w 1 * w 4)) + ((3543 / 320000000 : ℝ) * (w 1 * w 5) + ((4319 / 320000000 : ℝ) * (w 1 * w 6) + (3151 / 320000000 : ℝ) * (w 1 * w 7)))) + (((2911 / 320000000 : ℝ) * (w 1 * w 8) + ((691 / 64000000 : ℝ) * (w 1 * w 9) + (871 / 64000000 : ℝ) * (w 1 * w 10))) + ((3863 / 320000000 : ℝ) * (w 1 * w 11) + ((4091 / 320000000 : ℝ) * (w 1 * w 12) + (3399 / 640000000 : ℝ) * (w 2 * w 2)))))) + (((((3827 / 320000000 : ℝ) * (w 2 * w 3) + (3463 / 320000000 : ℝ) * (w 2 * w 4)) + ((811 / 64000000 : ℝ) * (w 2 * w 5) + ((3231 / 320000000 : ℝ) * (w 2 * w 6) + (3727 / 320000000 : ℝ) * (w 2 * w 7)))) + (((3583 / 320000000 : ℝ) * (w 2 * w 8) + ((3871 / 320000000 : ℝ) * (w 2 * w 9) + (3427 / 320000000 : ℝ) * (w 2 * w 10))) + ((3479 / 320000000 : ℝ) * (w 2 * w 11) + ((3899 / 320000000 : ℝ) * (w 2 * w 12) + (2399 / 640000000 : ℝ) * (w 3 * w 3))))) + ((((4947 / 320000000 : ℝ) * (w 3 * w 4) + (3747 / 320000000 : ℝ) * (w 3 * w 5)) + ((751 / 64000000 : ℝ) * (w 3 * w 6) + ((703 / 64000000 : ℝ) * (w 3 * w 7) + (2347 / 320000000 : ℝ) * (w 3 * w 8)))) + (((751 / 64000000 : ℝ) * (w 3 * w 9) + ((803 / 64000000 : ℝ) * (w 3 * w 10) + (2947 / 320000000 : ℝ) * (w 3 * w 11))) + ((4519 / 320000000 : ℝ) * (w 3 * w 12) + ((91 / 128000000 : ℝ) * (w 4 * w 4) + (3799 / 320000000 : ℝ) * (w 4 * w 5))))))) + ((((((2047 / 320000000 : ℝ) * (w 4 * w 6) + (5039 / 320000000 : ℝ) * (w 4 * w 7)) + ((6111 / 320000000 : ℝ) * (w 4 * w 8) + ((3327 / 320000000 : ℝ) * (w 4 * w 9) + (2819 / 320000000 : ℝ) * (w 4 * w 10)))) + (((3607 / 320000000 : ℝ) * (w 4 * w 11) + (2651 / 320000000 : ℝ) * (w 4 * w 12)) + ((127 / 25600000 : ℝ) * (w 5 * w 5) + ((4559 / 320000000 : ℝ) * (w 5 * w 6) + (3711 / 320000000 : ℝ) * (w 5 * w 7))))) + ((((4143 / 320000000 : ℝ) * (w 5 * w 8) + (3503 / 320000000 : ℝ) * (w 5 * w 9)) + ((3891 / 320000000 : ℝ) * (w 5 * w 10) + ((4263 / 320000000 : ℝ) * (w 5 * w 11) + (3243 / 320000000 : ℝ) * (w 5 * w 12)))) + (((2039 / 640000000 : ℝ) * (w 6 * w 6) + ((4359 / 320000000 : ℝ) * (w 6 * w 7) + (3863 / 320000000 : ℝ) * (w 6 * w 8))) + ((4311 / 320000000 : ℝ) * (w 6 * w 9) + ((2811 / 320000000 : ℝ) * (w 6 * w 10) + (103 / 12800000 : ℝ) * (w 6 * w 11)))))) + (((((3891 / 320000000 : ℝ) * (w 6 * w 12) + (2583 / 640000000 : ℝ) * (w 7 * w 7)) + ((19 / 2560000 : ℝ) * (w 7 * w 8) + ((4103 / 320000000 : ℝ) * (w 7 * w 9) + (751 / 64000000 : ℝ) * (w 7 * w 10)))) + (((3807 / 320000000 : ℝ) * (w 7 * w 11) + ((4419 / 320000000 : ℝ) * (w 7 * w 12) + (951 / 640000000 : ℝ) * (w 8 * w 8))) + ((4439 / 320000000 : ℝ) * (w 8 * w 9) + ((4219 / 320000000 : ℝ) * (w 8 * w 10) + (2703 / 320000000 : ℝ) * (w 8 * w 11))))) + ((((5331 / 320000000 : ℝ) * (w 8 * w 12) + (3703 / 640000000 : ℝ) * (w 9 * w 9)) + ((3899 / 320000000 : ℝ) * (w 9 * w 10) + ((4143 / 320000000 : ℝ) * (w 9 * w 11) + (2931 / 320000000 : ℝ) * (w 9 * w 12)))) + (((3391 / 640000000 : ℝ) * (w 10 * w 10) + ((3219 / 320000000 : ℝ) * (w 10 * w 11) + (747 / 64000000 : ℝ) * (w 10 * w 12))) + ((2471 / 640000000 : ℝ) * (w 11 * w 11) + ((4587 / 320000000 : ℝ) * (w 11 * w 12) + (2671 / 640000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h1 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h31)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h25)) (mul_nonneg (by norm_num) (mul_nonneg h4 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (mul_nonneg (by norm_num) (mul_nonneg h4 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h19)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h33)) (mul_nonneg (by norm_num) (mul_nonneg h17 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h41)) (mul_nonneg (by norm_num) (mul_nonneg h17 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h21)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h28)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h41)) (mul_nonneg (by norm_num) (mul_nonneg h31 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h43)) (mul_nonneg (by norm_num) (mul_nonneg h32 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h33 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (mul_nonneg (by norm_num) (mul_nonneg h35 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h43)) square0)) (add_nonneg square1 (add_nonneg square2 square3)))) (add_nonneg (add_nonneg (add_nonneg square4 square5) (add_nonneg square6 (add_nonneg square7 square8))) (add_nonneg (add_nonneg square9 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24, take021_0, take021_1, take021_2, take021_3, take021_4, take021_5, take021_6, take021_7, take021_8, take021_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take021_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take021_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take021_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take021_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take021_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take021_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take021_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take021_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take021_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take021_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell021
end E128Session82f0.QFull
