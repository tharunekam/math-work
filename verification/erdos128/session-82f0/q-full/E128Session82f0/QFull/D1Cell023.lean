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

def take023_0 (w : W) : W := fun i => match i.val with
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

def take023_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))

def take023_2 (w : W) : W := fun i => match i.val with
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

def take023_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take023_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take023_5 (w : W) : W := fun i => match i.val with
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

def take023_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take023_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 10) + (w 11 + w 12)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => w 12

theorem cell023 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (_h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (_h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ (-(cut23 w)))
    (_h43 : 0 ≤ (-(cut25 w)))
    (h44 : 0 ≤ cut26 w) : Good w := by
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
      0 ≤ ((f0 w + (f2 w + f9 w)) + (f10 w + ((-(cut1 w)) + cut26 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi0 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap0 : ∀ i, 0 ≤ take023_0 w i ∧ take023_0 w i ≤ w i := by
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
  have mass0 : mass (take023_0 w) = mass w / 2 := by
    norm_num [mass, take023_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f4 w)) + (f9 w + ((-(cut1 w)) + cut26 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap1 : ∀ i, 0 ≤ take023_1 w i ∧ take023_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take023_1 w) = mass w / 2 := by
    norm_num [mass, take023_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f10 w)) + (f12 w + ((-(cut14 w)) + cut26 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap2 : ∀ i, 0 ≤ take023_2 w i ∧ take023_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass2 : mass (take023_2 w) = mass w / 2 := by
    norm_num [mass, take023_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (-(cut1 w))) + (cut26 w + (1 / 8 : ℝ) * (mass w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi3 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap3 : ∀ i, 0 ≤ take023_3 w i ∧ take023_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass3 : mass (take023_3 w) = mass w / 2 := by
    norm_num [mass, take023_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f10 w)) + ((f17 w + (-(cut23 w))) + (cut26 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi4 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap4 : ∀ i, 0 ≤ take023_4 w i ∧ take023_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take023_4 w) = mass w / 2 := by
    norm_num [mass, take023_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut14 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap5 : ∀ i, 0 ≤ take023_5 w i ∧ take023_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take023_5 w) = mass w / 2 := by
    norm_num [mass, take023_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f4 w)) + (f9 w + ((-(cut1 w)) + cut26 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap6 : ∀ i, 0 ≤ take023_6 w i ∧ take023_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take023_6 w) = mass w / 2 := by
    norm_num [mass, take023_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 10) + (w 11 + w 12))) := by
    calc
      0 ≤ cut26 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + ((w 8 + w 10) + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26] ; ring
  have cap7 : ∀ i, 0 ≤ take023_7 w i ∧ take023_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take023_7 w) = mass w / 2 := by
    norm_num [mass, take023_7] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((17 / 1000 : ℝ) * (energy (take023_0 w)) + (1 / 40 : ℝ) * (energy (take023_1 w))) + ((319 / 1000 : ℝ) * (energy (take023_2 w)) + (107 / 1000 : ℝ) * (energy (take023_3 w)))) + (((189 / 1000 : ℝ) * (energy (take023_4 w)) + (41 / 500 : ℝ) * (energy (take023_5 w))) + ((97 / 1000 : ℝ) * (energy (take023_6 w)) + (41 / 250 : ℝ) * (energy (take023_7 w))))) := by
    calc
      0 ≤ ((((((((41 / 250 : ℝ) * ((w 4) * (f0 w)) + (23 / 500 : ℝ) * ((w 10) * (f6 w))) + ((19 / 500 : ℝ) * ((w 10) * (f7 w)) + (19 / 500 : ℝ) * ((w 10) * (f10 w)))) + (((69 / 200 : ℝ) * ((w 10) * (f17 w)) + (61 / 500 : ℝ) * ((w 10) * ((-(cut1 w))))) + ((387 / 1000 : ℝ) * ((f0 w) * (f4 w)) + ((1 / 250 : ℝ) * ((f0 w) * (f6 w)) + (37 / 100 : ℝ) * ((f0 w) * (f10 w)))))) + ((((19 / 40 : ℝ) * ((f0 w) * (f15 w)) + (11 / 125 : ℝ) * ((f0 w) * (f17 w))) + ((59 / 1000 : ℝ) * ((f0 w) * ((-(cut1 w)))) + ((489 / 1000 : ℝ) * ((f1 w) * (f2 w)) + (61 / 250 : ℝ) * ((f1 w) * (f7 w))))) + (((41 / 500 : ℝ) * ((f2 w) * (f2 w)) + (29 / 250 : ℝ) * ((f2 w) * (f3 w))) + ((12 / 25 : ℝ) * ((f2 w) * (f4 w)) + ((117 / 500 : ℝ) * ((f2 w) * (f5 w)) + (221 / 250 : ℝ) * ((f2 w) * (f8 w))))))) + (((((381 / 1000 : ℝ) * ((f2 w) * (f9 w)) + (43 / 500 : ℝ) * ((f2 w) * (f14 w))) + ((23 / 250 : ℝ) * ((f2 w) * (f18 w)) + ((14 / 125 : ℝ) * ((f2 w) * (f19 w)) + (293 / 1000 : ℝ) * ((f2 w) * (cut21 w))))) + (((6 / 25 : ℝ) * ((f2 w) * ((-(cut22 w)))) + (83 / 1000 : ℝ) * ((f2 w) * (cut26 w))) + ((187 / 500 : ℝ) * ((f3 w) * (cut26 w)) + ((2 / 25 : ℝ) * ((f4 w) * (f4 w)) + (2 / 25 : ℝ) * ((f4 w) * (f6 w)))))) + ((((139 / 1000 : ℝ) * ((f4 w) * (f9 w)) + (111 / 200 : ℝ) * ((f4 w) * (f10 w))) + ((17 / 500 : ℝ) * ((f4 w) * (f17 w)) + ((42 / 125 : ℝ) * ((f4 w) * (cut26 w)) + (1 / 250 : ℝ) * ((f7 w) * (f14 w))))) + (((1 / 250 : ℝ) * ((f7 w) * (f18 w)) + (19 / 250 : ℝ) * ((f7 w) * (cut13 w))) + ((4 / 25 : ℝ) * ((f7 w) * ((-(cut14 w)))) + ((67 / 1000 : ℝ) * ((f7 w) * (cut26 w)) + (279 / 1000 : ℝ) * ((f8 w) * (f10 w)))))))) + ((((((279 / 1000 : ℝ) * ((f8 w) * (f12 w)) + (19 / 200 : ℝ) * ((f8 w) * (f17 w))) + ((279 / 1000 : ℝ) * ((f8 w) * (f19 w)) + ((359 / 1000 : ℝ) * ((f8 w) * (cut0 w)) + (33 / 250 : ℝ) * ((f8 w) * (cut26 w))))) + (((31 / 125 : ℝ) * ((f9 w) * (f10 w)) + (1 / 125 : ℝ) * ((f9 w) * (f14 w))) + ((59 / 1000 : ℝ) * ((f9 w) * (cut0 w)) + ((19 / 500 : ℝ) * ((f9 w) * ((-(cut1 w)))) + (107 / 500 : ℝ) * ((f9 w) * (cut21 w)))))) + ((((807 / 1000 : ℝ) * ((f9 w) * (cut26 w)) + (143 / 1000 : ℝ) * ((f10 w) * (cut21 w))) + ((13 / 1000 : ℝ) * ((f10 w) * ((-(cut23 w)))) + ((37 / 200 : ℝ) * ((f10 w) * (cut26 w)) + (17 / 1000 : ℝ) * ((f13 w) * (cut26 w))))) + (((2 / 25 : ℝ) * ((f14 w) * (f17 w)) + (22 / 125 : ℝ) * ((f14 w) * (cut26 w))) + ((21 / 1000 : ℝ) * ((f15 w) * (f17 w)) + ((41 / 250 : ℝ) * ((f17 w) * ((-(cut12 w)))) + (21 / 100 : ℝ) * ((f17 w) * ((-(cut14 w))))))))) + (((((1 / 125 : ℝ) * ((f17 w) * (cut21 w)) + (1 / 40 : ℝ) * ((f17 w) * ((-(cut23 w))))) + ((17 / 1000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + ((113 / 1000 : ℝ) * (((-(cut1 w))) * (cut21 w)) + (147 / 1000 : ℝ) * (((-(cut12 w))) * (cut26 w))))) + (((22 / 125 : ℝ) * (((-(cut14 w))) * ((-(cut14 w)))) + (387 / 1000 : ℝ) * (((-(cut14 w))) * (cut26 w))) + ((31 / 125 : ℝ) * ((cut21 w) * (cut21 w)) + ((303 / 1000 : ℝ) * ((cut21 w) * (cut26 w)) + (391 / 64000 : ℝ) * (w 0 * w 0))))) + ((((387 / 32000 : ℝ) * (w 0 * w 1) + (371 / 32000 : ℝ) * (w 0 * w 2)) + ((379 / 32000 : ℝ) * (w 0 * w 3) + ((391 / 32000 : ℝ) * (w 0 * w 4) + (423 / 32000 : ℝ) * (w 0 * w 5)))) + (((87 / 6400 : ℝ) * (w 0 * w 6) + (411 / 32000 : ℝ) * (w 0 * w 7)) + ((419 / 32000 : ℝ) * (w 0 * w 8) + ((359 / 32000 : ℝ) * (w 0 * w 9) + (403 / 32000 : ℝ) * (w 0 * w 10)))))))) + (((((((91 / 6400 : ℝ) * (w 0 * w 11) + (399 / 32000 : ℝ) * (w 0 * w 12)) + ((383 / 64000 : ℝ) * (w 1 * w 1) + ((399 / 32000 : ℝ) * (w 1 * w 2) + (407 / 32000 : ℝ) * (w 1 * w 3)))) + (((419 / 32000 : ℝ) * (w 1 * w 4) + (419 / 32000 : ℝ) * (w 1 * w 5)) + ((399 / 32000 : ℝ) * (w 1 * w 6) + ((407 / 32000 : ℝ) * (w 1 * w 7) + (383 / 32000 : ℝ) * (w 1 * w 8))))) + ((((387 / 32000 : ℝ) * (w 1 * w 9) + (399 / 32000 : ℝ) * (w 1 * w 10)) + ((419 / 32000 : ℝ) * (w 1 * w 11) + ((79 / 6400 : ℝ) * (w 1 * w 12) + (83 / 12800 : ℝ) * (w 2 * w 2)))) + (((423 / 32000 : ℝ) * (w 2 * w 3) + (403 / 32000 : ℝ) * (w 2 * w 4)) + ((403 / 32000 : ℝ) * (w 2 * w 5) + ((383 / 32000 : ℝ) * (w 2 * w 6) + (423 / 32000 : ℝ) * (w 2 * w 7)))))) + (((((367 / 32000 : ℝ) * (w 2 * w 8) + (87 / 6400 : ℝ) * (w 2 * w 9)) + ((383 / 32000 : ℝ) * (w 2 * w 10) + ((403 / 32000 : ℝ) * (w 2 * w 11) + (347 / 32000 : ℝ) * (w 2 * w 12)))) + (((431 / 64000 : ℝ) * (w 3 * w 3) + (411 / 32000 : ℝ) * (w 3 * w 4)) + ((379 / 32000 : ℝ) * (w 3 * w 5) + ((391 / 32000 : ℝ) * (w 3 * w 6) + (399 / 32000 : ℝ) * (w 3 * w 7))))) + ((((3 / 256 : ℝ) * (w 3 * w 8) + (443 / 32000 : ℝ) * (w 3 * w 9)) + ((423 / 32000 : ℝ) * (w 3 * w 10) + ((379 / 32000 : ℝ) * (w 3 * w 11) + (387 / 32000 : ℝ) * (w 3 * w 12)))) + (((391 / 64000 : ℝ) * (w 4 * w 4) + (391 / 32000 : ℝ) * (w 4 * w 5)) + ((403 / 32000 : ℝ) * (w 4 * w 6) + ((379 / 32000 : ℝ) * (w 4 * w 7) + (387 / 32000 : ℝ) * (w 4 * w 8))))))) + ((((((423 / 32000 : ℝ) * (w 4 * w 9) + (87 / 6400 : ℝ) * (w 4 * w 10)) + ((391 / 32000 : ℝ) * (w 4 * w 11) + ((399 / 32000 : ℝ) * (w 4 * w 12) + (391 / 64000 : ℝ) * (w 5 * w 5)))) + (((403 / 32000 : ℝ) * (w 5 * w 6) + (379 / 32000 : ℝ) * (w 5 * w 7)) + ((419 / 32000 : ℝ) * (w 5 * w 8) + ((423 / 32000 : ℝ) * (w 5 * w 9) + (403 / 32000 : ℝ) * (w 5 * w 10))))) + ((((391 / 32000 : ℝ) * (w 5 * w 11) + (399 / 32000 : ℝ) * (w 5 * w 12)) + ((83 / 12800 : ℝ) * (w 6 * w 6) + ((359 / 32000 : ℝ) * (w 6 * w 7) + (431 / 32000 : ℝ) * (w 6 * w 8)))) + (((371 / 32000 : ℝ) * (w 6 * w 9) + (383 / 32000 : ℝ) * (w 6 * w 10)) + ((371 / 32000 : ℝ) * (w 6 * w 11) + ((443 / 32000 : ℝ) * (w 6 * w 12) + (431 / 64000 : ℝ) * (w 7 * w 7)))))) + (((((3 / 256 : ℝ) * (w 7 * w 8) + (411 / 32000 : ℝ) * (w 7 * w 9)) + ((391 / 32000 : ℝ) * (w 7 * w 10) + ((411 / 32000 : ℝ) * (w 7 * w 11) + (387 / 32000 : ℝ) * (w 7 * w 12)))) + (((447 / 64000 : ℝ) * (w 8 * w 8) + (71 / 6400 : ℝ) * (w 8 * w 9)) + ((399 / 32000 : ℝ) * (w 8 * w 10) + ((387 / 32000 : ℝ) * (w 8 * w 11) + (459 / 32000 : ℝ) * (w 8 * w 12))))) + ((((391 / 64000 : ℝ) * (w 9 * w 9) + (403 / 32000 : ℝ) * (w 9 * w 10)) + ((391 / 32000 : ℝ) * (w 9 * w 11) + ((399 / 32000 : ℝ) * (w 9 * w 12) + (7711 / 64000 : ℝ) * (w 10 * w 10)))) + (((371 / 32000 : ℝ) * (w 10 * w 11) + (411 / 32000 : ℝ) * (w 10 * w 12)) + ((391 / 64000 : ℝ) * (w 11 * w 11) + ((399 / 32000 : ℝ) * (w 11 * w 12) + (407 / 64000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h13)) (mul_nonneg (by norm_num) (mul_nonneg h10 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h20)) (mul_nonneg (by norm_num) (mul_nonneg h10 h23)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h30)) (mul_nonneg (by norm_num) (mul_nonneg h10 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h19)) (mul_nonneg (by norm_num) (mul_nonneg h13 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h28)) (mul_nonneg (by norm_num) (mul_nonneg h13 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h14 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h17)) (mul_nonneg (by norm_num) (mul_nonneg h17 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h44)) (mul_nonneg (by norm_num) (mul_nonneg h20 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h31)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h44)) (mul_nonneg (by norm_num) (mul_nonneg h21 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h25)) (mul_nonneg (by norm_num) (mul_nonneg h21 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (mul_nonneg (by norm_num) (mul_nonneg h22 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h35)) (mul_nonneg (by norm_num) (mul_nonneg h22 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h44)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h44)) (mul_nonneg (by norm_num) (mul_nonneg h26 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (mul_nonneg (by norm_num) (mul_nonneg h27 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h40)) (mul_nonneg (by norm_num) (mul_nonneg h30 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h36 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (mul_nonneg (by norm_num) (mul_nonneg h38 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h44)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, cut26, take023_0, take023_1, take023_2, take023_3, take023_4, take023_5, take023_6, take023_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take023_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take023_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take023_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take023_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take023_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take023_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take023_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take023_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell023
end E128Session82f0.QFull
