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

def take020_0 (w : W) : W := fun i => match i.val with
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

def take020_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))
  | 11 => w 11
  | _ => 0

def take020_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take020_3 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => w 11
  | _ => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))

def take020_4 (w : W) : W := fun i => match i.val with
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

def take020_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))
  | 11 => 0
  | _ => w 12

def take020_6 (w : W) : W := fun i => match i.val with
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

def take020_7 (w : W) : W := fun i => match i.val with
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

def take020_8 (w : W) : W := fun i => match i.val with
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

def take020_9 (w : W) : W := fun i => match i.val with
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

theorem cell020 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (_h18 : 0 ≤ f5 w)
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
    (_h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ cut23 w)
    (h43 : 0 ≤ cut24 w) : Good w := by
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
      0 ≤ ((f2 w + f7 w) + (2 * (f19 w) + ((-(cut1 w)) + cut24 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap0 : ∀ i, 0 ≤ take020_0 w i ∧ take020_0 w i ≤ w i := by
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
  have mass0 : mass (take020_0 w) = mass w / 2 := by
    norm_num [mass, take020_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ cut24 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi1 : 0 ≤ w 10 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap1 : ∀ i, 0 ≤ take020_1 w i ∧ take020_1 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take020_1 w) = mass w / 2 := by
    norm_num [mass, take020_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap2 : ∀ i, 0 ≤ take020_2 w i ∧ take020_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take020_2 w) = mass w / 2 := by
    norm_num [mass, take020_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f7 w)) + (f19 w + ((-(cut1 w)) + cut24 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap3 : ∀ i, 0 ≤ take020_3 w i ∧ take020_3 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take020_3 w) = mass w / 2 := by
    norm_num [mass, take020_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap4 : ∀ i, 0 ≤ take020_4 w i ∧ take020_4 w i ≤ w i := by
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
  have mass4 : mass (take020_4 w) = mass w / 2 := by
    norm_num [mass, take020_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi5 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut24 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap5 : ∀ i, 0 ≤ take020_5 w i ∧ take020_5 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take020_5 w) = mass w / 2 := by
    norm_num [mass, take020_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap6 : ∀ i, 0 ≤ take020_6 w i ∧ take020_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take020_6 w) = mass w / 2 := by
    norm_num [mass, take020_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut20 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap7 : ∀ i, 0 ≤ take020_7 w i ∧ take020_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take020_7 w) = mass w / 2 := by
    norm_num [mass, take020_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (2 * (f19 w) + ((-(cut1 w)) + cut24 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi8 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap8 : ∀ i, 0 ≤ take020_8 w i ∧ take020_8 w i ≤ w i := by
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
  have mass8 : mass (take020_8 w) = mass w / 2 := by
    norm_num [mass, take020_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have hi9 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f19 w)) + ((-(cut1 w)) + (cut13 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24] ; ring
  have cap9 : ∀ i, 0 ≤ take020_9 w i ∧ take020_9 w i ≤ w i := by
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
  have mass9 : mass (take020_9 w) = mass w / 2 := by
    norm_num [mass, take020_9] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((33 / 1000 : ℝ) * (energy (take020_0 w)) + (67 / 2500 : ℝ) * (energy (take020_1 w))) + ((123 / 10000 : ℝ) * (energy (take020_2 w)) + ((79 / 625 : ℝ) * (energy (take020_3 w)) + (1277 / 10000 : ℝ) * (energy (take020_4 w))))) + (((337 / 5000 : ℝ) * (energy (take020_5 w)) + (1619 / 10000 : ℝ) * (energy (take020_6 w))) + ((1873 / 10000 : ℝ) * (energy (take020_7 w)) + ((21 / 400 : ℝ) * (energy (take020_8 w)) + (2047 / 10000 : ℝ) * (energy (take020_9 w)))))) := by
    calc
      0 ≤ ((((((((131 / 1250 : ℝ) * ((w 1) * (f0 w)) + (1617 / 10000 : ℝ) * ((w 1) * (f12 w))) + ((1757 / 10000 : ℝ) * ((w 1) * (f19 w)) + ((19 / 125 : ℝ) * ((w 1) * (cut0 w)) + (111 / 1250 : ℝ) * ((w 1) * (cut13 w))))) + (((289 / 2500 : ℝ) * ((w 1) * (cut24 w)) + (2639 / 10000 : ℝ) * ((w 4) * (f2 w))) + ((163 / 2000 : ℝ) * ((w 4) * (f20 w)) + ((109 / 10000 : ℝ) * ((w 4) * (cut0 w)) + (71 / 200 : ℝ) * ((w 4) * (cut13 w)))))) + ((((1323 / 5000 : ℝ) * ((w 6) * (f1 w)) + (103 / 2500 : ℝ) * ((w 6) * (f4 w))) + ((1041 / 10000 : ℝ) * ((w 6) * (f14 w)) + ((2343 / 10000 : ℝ) * ((w 6) * (f19 w)) + (4237 / 10000 : ℝ) * ((w 6) * ((-(cut1 w))))))) + (((2753 / 10000 : ℝ) * ((w 6) * (cut13 w)) + (1041 / 10000 : ℝ) * ((w 6) * (cut24 w))) + ((237 / 625 : ℝ) * ((f0 w) * (f2 w)) + ((139 / 500 : ℝ) * ((f0 w) * (f10 w)) + (471 / 10000 : ℝ) * ((f0 w) * (f15 w))))))) + (((((1407 / 10000 : ℝ) * ((f0 w) * (f19 w)) + (909 / 5000 : ℝ) * ((f0 w) * (f20 w))) + ((1667 / 10000 : ℝ) * ((f1 w) * (f7 w)) + ((813 / 10000 : ℝ) * ((f1 w) * (cut24 w)) + (3617 / 10000 : ℝ) * ((f2 w) * (f2 w))))) + (((133 / 10000 : ℝ) * ((f2 w) * (f3 w)) + (3573 / 10000 : ℝ) * ((f2 w) * (f4 w))) + ((2063 / 5000 : ℝ) * ((f2 w) * (f8 w)) + ((4119 / 10000 : ℝ) * ((f2 w) * (f10 w)) + (6299 / 10000 : ℝ) * ((f2 w) * (f16 w)))))) + ((((1663 / 2500 : ℝ) * ((f2 w) * (f19 w)) + (193 / 10000 : ℝ) * ((f2 w) * ((-(cut12 w))))) + ((177 / 625 : ℝ) * ((f2 w) * (cut13 w)) + ((1367 / 10000 : ℝ) * ((f2 w) * (cut24 w)) + (77 / 10000 : ℝ) * ((f3 w) * (f20 w))))) + (((777 / 10000 : ℝ) * ((f3 w) * (cut0 w)) + (1283 / 10000 : ℝ) * ((f3 w) * (cut24 w))) + ((111 / 1250 : ℝ) * ((f4 w) * (f12 w)) + ((1493 / 10000 : ℝ) * ((f4 w) * (f19 w)) + (433 / 2000 : ℝ) * ((f4 w) * (f20 w)))))))) + ((((((929 / 10000 : ℝ) * ((f4 w) * (cut0 w)) + (2027 / 10000 : ℝ) * ((f4 w) * ((-(cut22 w))))) + ((17 / 1250 : ℝ) * ((f6 w) * (f20 w)) + ((2063 / 5000 : ℝ) * ((f8 w) * (f10 w)) + (2369 / 10000 : ℝ) * ((f8 w) * (f19 w))))) + (((1667 / 10000 : ℝ) * ((f8 w) * (cut13 w)) + (147 / 10000 : ℝ) * ((f8 w) * (cut21 w))) + ((787 / 10000 : ℝ) * ((f9 w) * (f20 w)) + ((383 / 10000 : ℝ) * ((f9 w) * (cut21 w)) + (589 / 10000 : ℝ) * ((f11 w) * (cut24 w)))))) + ((((207 / 2500 : ℝ) * ((f12 w) * (f12 w)) + (531 / 2000 : ℝ) * ((f12 w) * (f15 w))) + ((217 / 1250 : ℝ) * ((f12 w) * ((-(cut1 w)))) + ((27 / 10000 : ℝ) * ((f13 w) * (cut23 w)) + (79 / 2500 : ℝ) * ((f13 w) * (cut24 w))))) + (((3199 / 10000 : ℝ) * ((f14 w) * (cut23 w)) + (707 / 10000 : ℝ) * ((f16 w) * (f16 w))) + ((59 / 2000 : ℝ) * ((f16 w) * (cut24 w)) + ((1087 / 5000 : ℝ) * ((f17 w) * (f19 w)) + (37 / 1000 : ℝ) * ((f17 w) * (cut23 w))))))) + (((((81 / 250 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (2343 / 10000 : ℝ) * ((f19 w) * ((-(cut14 w))))) + ((118 / 625 : ℝ) * ((f19 w) * (cut21 w)) + ((163 / 2000 : ℝ) * ((f20 w) * (cut13 w)) + (181 / 2000 : ℝ) * ((f20 w) * ((-(cut20 w))))))) + (((823 / 5000 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + (109 / 10000 : ℝ) * ((cut0 w) * (cut13 w))) + ((33 / 2500 : ℝ) * (((-(cut1 w))) * ((-(cut22 w)))) + ((71 / 400 : ℝ) * ((cut13 w) * (cut13 w)) + (289 / 2500 : ℝ) * ((cut13 w) * (cut24 w)))))) + ((((2139 / 10000 : ℝ) * (((-(cut20 w))) * (cut24 w)) + (1717 / 10000 : ℝ) * ((cut23 w) * (cut24 w))) + ((47 / 160000 : ℝ) * (w 0 * w 0) + ((37 / 80000 : ℝ) * (w 0 * w 1) + (33 / 80000 : ℝ) * (w 0 * w 2)))) + (((27 / 80000 : ℝ) * (w 0 * w 3) + ((27 / 80000 : ℝ) * (w 0 * w 4) + (7 / 80000 : ℝ) * (w 0 * w 5))) + ((9 / 40000 : ℝ) * (w 0 * w 6) + ((19 / 80000 : ℝ) * (w 0 * w 7) + (7 / 20000 : ℝ) * (w 0 * w 8)))))))) + (((((((29 / 80000 : ℝ) * (w 0 * w 9) + (9 / 80000 : ℝ) * (w 0 * w 10)) + ((9 / 40000 : ℝ) * (w 0 * w 11) + ((1 / 4000 : ℝ) * (w 0 * w 12) + (27 / 160000 : ℝ) * (w 1 * w 1)))) + (((23 / 80000 : ℝ) * (w 1 * w 2) + (1 / 3200 : ℝ) * (w 1 * w 3)) + ((33 / 80000 : ℝ) * (w 1 * w 4) + ((13 / 80000 : ℝ) * (w 1 * w 5) + (3 / 10000 : ℝ) * (w 1 * w 6))))) + ((((1 / 3200 : ℝ) * (w 1 * w 7) + (17 / 40000 : ℝ) * (w 1 * w 8)) + ((27 / 80000 : ℝ) * (w 1 * w 9) + ((3 / 16000 : ℝ) * (w 1 * w 10) + (3 / 10000 : ℝ) * (w 1 * w 11)))) + (((9 / 40000 : ℝ) * (w 1 * w 12) + (19 / 160000 : ℝ) * (w 2 * w 2)) + ((21 / 80000 : ℝ) * (w 2 * w 3) + ((21 / 80000 : ℝ) * (w 2 * w 4) + (17 / 80000 : ℝ) * (w 2 * w 5)))))) + (((((7 / 20000 : ℝ) * (w 2 * w 6) + (21 / 80000 : ℝ) * (w 2 * w 7)) + ((3 / 8000 : ℝ) * (w 2 * w 8) + ((23 / 80000 : ℝ) * (w 2 * w 9) + (11 / 80000 : ℝ) * (w 2 * w 10)))) + (((7 / 20000 : ℝ) * (w 2 * w 11) + (11 / 40000 : ℝ) * (w 2 * w 12)) + ((23 / 160000 : ℝ) * (w 3 * w 3) + ((23 / 80000 : ℝ) * (w 3 * w 4) + (27 / 80000 : ℝ) * (w 3 * w 5))))) + ((((3 / 8000 : ℝ) * (w 3 * w 6) + (23 / 80000 : ℝ) * (w 3 * w 7)) + ((3 / 10000 : ℝ) * (w 3 * w 8) + ((1 / 3200 : ℝ) * (w 3 * w 9) + (29 / 80000 : ℝ) * (w 3 * w 10)))) + (((3 / 8000 : ℝ) * (w 3 * w 11) + ((1 / 5000 : ℝ) * (w 3 * w 12) + (28423 / 160000 : ℝ) * (w 4 * w 4))) + ((27 / 80000 : ℝ) * (w 4 * w 5) + ((11 / 40000 : ℝ) * (w 4 * w 6) + (23 / 80000 : ℝ) * (w 4 * w 7))))))) + ((((((3 / 10000 : ℝ) * (w 4 * w 8) + (1 / 3200 : ℝ) * (w 4 * w 9)) + ((29 / 80000 : ℝ) * (w 4 * w 10) + ((3 / 8000 : ℝ) * (w 4 * w 11) + (1 / 5000 : ℝ) * (w 4 * w 12)))) + (((31 / 160000 : ℝ) * (w 5 * w 5) + (13 / 40000 : ℝ) * (w 5 * w 6)) + ((27 / 80000 : ℝ) * (w 5 * w 7) + ((1 / 4000 : ℝ) * (w 5 * w 8) + (21 / 80000 : ℝ) * (w 5 * w 9))))) + ((((33 / 80000 : ℝ) * (w 5 * w 10) + (13 / 40000 : ℝ) * (w 5 * w 11)) + ((7 / 20000 : ℝ) * (w 5 * w 12) + ((21 / 160000 : ℝ) * (w 6 * w 6) + (11 / 40000 : ℝ) * (w 6 * w 7)))) + (((23 / 80000 : ℝ) * (w 6 * w 8) + (1 / 5000 : ℝ) * (w 6 * w 9)) + ((7 / 20000 : ℝ) * (w 6 * w 10) + ((21 / 80000 : ℝ) * (w 6 * w 11) + (23 / 80000 : ℝ) * (w 6 * w 12)))))) + (((((23 / 160000 : ℝ) * (w 7 * w 7) + (3 / 10000 : ℝ) * (w 7 * w 8)) + ((33 / 80000 : ℝ) * (w 7 * w 9) + ((21 / 80000 : ℝ) * (w 7 * w 10) + (3 / 8000 : ℝ) * (w 7 * w 11)))) + (((3 / 10000 : ℝ) * (w 7 * w 12) + (1 / 6400 : ℝ) * (w 8 * w 8)) + ((9 / 40000 : ℝ) * (w 8 * w 9) + ((11 / 40000 : ℝ) * (w 8 * w 10) + (23 / 80000 : ℝ) * (w 8 * w 11))))) + ((((1 / 3200 : ℝ) * (w 8 * w 12) + (43 / 160000 : ℝ) * (w 9 * w 9)) + ((3 / 16000 : ℝ) * (w 9 * w 10) + ((1 / 2500 : ℝ) * (w 9 * w 11) + (1 / 8000 : ℝ) * (w 9 * w 12)))) + (((7 / 32000 : ℝ) * (w 10 * w 10) + ((7 / 20000 : ℝ) * (w 10 * w 11) + (19 / 40000 : ℝ) * (w 10 * w 12))) + ((21 / 160000 : ℝ) * (w 11 * w 11) + ((23 / 80000 : ℝ) * (w 11 * w 12) + (1 / 6400 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h13)) (mul_nonneg (by norm_num) (mul_nonneg h1 h25))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h34)) (mul_nonneg (by norm_num) (mul_nonneg h1 h37))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h43)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h34)) (mul_nonneg (by norm_num) (mul_nonneg h4 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h32)) (mul_nonneg (by norm_num) (mul_nonneg h6 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h37)) (mul_nonneg (by norm_num) (mul_nonneg h6 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h28))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h32)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h17))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h34)) (mul_nonneg (by norm_num) (mul_nonneg h16 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (mul_nonneg (by norm_num) (mul_nonneg h21 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h40)) (mul_nonneg (by norm_num) (mul_nonneg h24 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h25)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h42)) (mul_nonneg (by norm_num) (mul_nonneg h26 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h42)) (mul_nonneg (by norm_num) (mul_nonneg h29 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h30 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h43)) (mul_nonneg (by norm_num) (mul_nonneg h42 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut24, take020_0, take020_1, take020_2, take020_3, take020_4, take020_5, take020_6, take020_7, take020_8, take020_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take020_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take020_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take020_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take020_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take020_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take020_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take020_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take020_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take020_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take020_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell020
end E128Session82f0.QFull
