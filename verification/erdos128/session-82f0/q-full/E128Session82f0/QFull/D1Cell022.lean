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

def take022_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9)))
  | _ => 0

def take022_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))

def take022_2 (w : W) : W := fun i => match i.val with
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

def take022_3 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take022_4 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take022_5 (w : W) : W := fun i => match i.val with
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

def take022_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take022_7 (w : W) : W := fun i => match i.val with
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

def take022_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take022_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))
  | _ => w 12

def take022_10 (w : W) : W := fun i => match i.val with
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

def take022_11 (w : W) : W := fun i => match i.val with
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

theorem cell022 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (h21 : 0 ≤ f8 w)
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
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (_h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ cut21 w)
    (_h41 : 0 ≤ (-(cut22 w)))
    (h42 : 0 ≤ (-(cut23 w)))
    (h43 : 0 ≤ cut25 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + (f19 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi0 : 0 ≤ w 11 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 9)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap0 : ∀ i, 0 ≤ take022_0 w i ∧ take022_0 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take022_0 w) = mass w / 2 := by
    norm_num [mass, take022_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + ((f10 w + (-(cut23 w))) + (cut25 w + w 6))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 5 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut21 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap1 : ∀ i, 0 ≤ take022_1 w i ∧ take022_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take022_1 w) = mass w / 2 := by
    norm_num [mass, take022_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + (f10 w + ((-(cut23 w)) + cut25 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 7 + w 10)))) := by
    calc
      0 ≤ (cut21 w + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap2 : ∀ i, 0 ≤ take022_2 w i ∧ take022_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take022_2 w) = mass w / 2 := by
    norm_num [mass, take022_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + ((f10 w + cut0 w) + (cut25 w + w 6))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + w 4) + (w 5 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap3 : ∀ i, 0 ≤ take022_3 w i ∧ take022_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take022_3 w) = mass w / 2 := by
    norm_num [mass, take022_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + (f10 w + (cut0 w + cut25 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi4 : 0 ≤ w 9 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut23 w)) + w 6) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap4 : ∀ i, 0 ≤ take022_4 w i ∧ take022_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take022_4 w) = mass w / 2 := by
    norm_num [mass, take022_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut22 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi5 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ (cut25 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap5 : ∀ i, 0 ≤ take022_5 w i ∧ take022_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take022_5 w) = mass w / 2 := by
    norm_num [mass, take022_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f17 w)) + (cut0 w + (cut13 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 3 + w 4) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut23 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap6 : ∀ i, 0 ≤ take022_6 w i ∧ take022_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take022_6 w) = mass w / 2 := by
    norm_num [mass, take022_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi7 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f4 w + f6 w)) + (f10 w + ((-(cut23 w)) + cut25 w))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap7 : ∀ i, 0 ≤ take022_7 w i ∧ take022_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
  have mass7 : mass (take022_7 w) = mass w / 2 := by
    norm_num [mass, take022_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap8 : ∀ i, 0 ≤ take022_8 w i ∧ take022_8 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass8 : mass (take022_8 w) = mass w / 2 := by
    norm_num [mass, take022_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12))) := by
    calc
      0 ≤ ((-(cut23 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi9 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 6 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap9 : ∀ i, 0 ≤ take022_9 w i ∧ take022_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take022_9 w) = mass w / 2 := by
    norm_num [mass, take022_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi10 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap10 : ∀ i, 0 ≤ take022_10 w i ∧ take022_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take022_10 w) = mass w / 2 := by
    norm_num [mass, take022_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have hi11 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((((4 / 3 : ℝ) * (f2 w) + (2 / 3 : ℝ) * (f4 w)) + (f10 w + (1 / 3 : ℝ) * (f20 w))) + (((1 / 3 : ℝ) * (cut13 w) + (2 / 3 : ℝ) * ((-(cut23 w)))) + ((2 / 3 : ℝ) * (cut25 w) + ((1 / 3 : ℝ) * (w 4) + (1 / 24 : ℝ) * (mass w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25] ; ring
  have cap11 : ∀ i, 0 ≤ take022_11 w i ∧ take022_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take022_11 w) = mass w / 2 := by
    norm_num [mass, take022_11] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((4 / 125 : ℝ) * (energy (take022_0 w)) + ((7 / 1000 : ℝ) * (energy (take022_1 w)) + (37 / 200 : ℝ) * (energy (take022_2 w)))) + ((3 / 25 : ℝ) * (energy (take022_3 w)) + ((1 / 250 : ℝ) * (energy (take022_4 w)) + (213 / 1000 : ℝ) * (energy (take022_5 w))))) + (((147 / 1000 : ℝ) * (energy (take022_6 w)) + ((73 / 1000 : ℝ) * (energy (take022_7 w)) + (9 / 125 : ℝ) * (energy (take022_8 w)))) + ((31 / 500 : ℝ) * (energy (take022_9 w)) + ((1 / 100 : ℝ) * (energy (take022_10 w)) + (3 / 40 : ℝ) * (energy (take022_11 w)))))) := by
    calc
      0 ≤ ((((((((21 / 1000 : ℝ) * ((w 1) * (f6 w)) + (203 / 1000 : ℝ) * ((w 2) * (f2 w))) + ((23 / 125 : ℝ) * ((w 2) * (f6 w)) + (279 / 1000 : ℝ) * ((w 2) * (f10 w)))) + (((109 / 1000 : ℝ) * ((w 4) * (f2 w)) + (21 / 1000 : ℝ) * ((w 4) * (f13 w))) + ((53 / 500 : ℝ) * ((w 4) * (cut25 w)) + ((37 / 250 : ℝ) * ((w 6) * (f1 w)) + (21 / 200 : ℝ) * ((w 6) * (f13 w)))))) + ((((19 / 200 : ℝ) * ((w 6) * (cut25 w)) + (1 / 5 : ℝ) * ((w 11) * (cut25 w))) + ((107 / 1000 : ℝ) * ((w 12) * (cut25 w)) + ((149 / 500 : ℝ) * ((f0 w) * (cut0 w)) + (9 / 1000 : ℝ) * ((f0 w) * ((-(cut1 w))))))) + (((163 / 1000 : ℝ) * ((f1 w) * (f2 w)) + (9 / 100 : ℝ) * ((f2 w) * (f2 w))) + ((183 / 1000 : ℝ) * ((f2 w) * (f15 w)) + ((63 / 200 : ℝ) * ((f2 w) * (f18 w)) + (183 / 500 : ℝ) * ((f2 w) * (f19 w))))))) + (((((131 / 1000 : ℝ) * ((f2 w) * (f20 w)) + (51 / 250 : ℝ) * ((f2 w) * ((-(cut1 w))))) + ((43 / 1000 : ℝ) * ((f2 w) * ((-(cut12 w)))) + ((3 / 40 : ℝ) * ((f2 w) * (cut21 w)) + (23 / 250 : ℝ) * ((f2 w) * (cut25 w))))) + (((13 / 200 : ℝ) * ((f3 w) * (f6 w)) + (8 / 125 : ℝ) * ((f4 w) * (f10 w))) + ((231 / 500 : ℝ) * ((f4 w) * (f19 w)) + ((53 / 500 : ℝ) * ((f5 w) * (cut25 w)) + (3 / 40 : ℝ) * ((f6 w) * (f6 w)))))) + ((((27 / 200 : ℝ) * ((f6 w) * (f12 w)) + (89 / 1000 : ℝ) * ((f6 w) * (f14 w))) + ((21 / 1000 : ℝ) * ((f6 w) * (f18 w)) + ((409 / 1000 : ℝ) * ((f6 w) * (f19 w)) + (3 / 1000 : ℝ) * ((f6 w) * (f20 w))))) + (((71 / 1000 : ℝ) * ((f6 w) * (cut0 w)) + (33 / 1000 : ℝ) * ((f6 w) * ((-(cut20 w))))) + ((87 / 1000 : ℝ) * ((f6 w) * (cut21 w)) + ((1 / 20 : ℝ) * ((f7 w) * (cut21 w)) + (21 / 1000 : ℝ) * ((f8 w) * (f19 w)))))))) + ((((((21 / 1000 : ℝ) * ((f8 w) * ((-(cut23 w)))) + (63 / 200 : ℝ) * ((f10 w) * (f10 w))) + ((61 / 200 : ℝ) * ((f10 w) * (f14 w)) + (21 / 1000 : ℝ) * ((f10 w) * (f15 w)))) + (((43 / 1000 : ℝ) * ((f10 w) * (f18 w)) + (683 / 1000 : ℝ) * ((f10 w) * (f19 w))) + ((8 / 125 : ℝ) * ((f10 w) * ((-(cut1 w)))) + ((43 / 1000 : ℝ) * ((f10 w) * ((-(cut12 w)))) + (91 / 500 : ℝ) * ((f10 w) * (cut21 w)))))) + ((((77 / 500 : ℝ) * ((f11 w) * (cut25 w)) + (1 / 4 : ℝ) * ((f12 w) * ((-(cut1 w))))) + ((1 / 20 : ℝ) * ((f14 w) * (f17 w)) + ((31 / 250 : ℝ) * ((f14 w) * (cut0 w)) + (547 / 1000 : ℝ) * ((f14 w) * (cut25 w))))) + (((43 / 1000 : ℝ) * ((f17 w) * (f17 w)) + (193 / 1000 : ℝ) * ((f17 w) * (cut25 w))) + ((339 / 1000 : ℝ) * ((f19 w) * (f20 w)) + ((323 / 500 : ℝ) * ((f19 w) * (cut0 w)) + (237 / 1000 : ℝ) * ((f19 w) * ((-(cut1 w))))))))) + (((((809 / 1000 : ℝ) * ((f19 w) * (cut25 w)) + (199 / 1000 : ℝ) * ((f20 w) * (cut21 w))) + ((19 / 200 : ℝ) * ((f20 w) * ((-(cut23 w)))) + ((4 / 125 : ℝ) * ((cut0 w) * (cut21 w)) + (21 / 1000 : ℝ) * ((cut13 w) * ((-(cut23 w))))))) + (((247 / 500 : ℝ) * ((cut21 w) * (cut25 w)) + (73 / 500 : ℝ) * (((-(cut23 w))) * ((-(cut23 w))))) + ((79 / 32000 : ℝ) * (w 0 * w 0) + ((17 / 3200 : ℝ) * (w 0 * w 1) + (73 / 16000 : ℝ) * (w 0 * w 2))))) + ((((81 / 16000 : ℝ) * (w 0 * w 3) + (73 / 16000 : ℝ) * (w 0 * w 4)) + ((57 / 16000 : ℝ) * (w 0 * w 5) + ((51 / 16000 : ℝ) * (w 0 * w 6) + (51 / 16000 : ℝ) * (w 0 * w 7)))) + (((73 / 16000 : ℝ) * (w 0 * w 8) + (57 / 16000 : ℝ) * (w 0 * w 9)) + ((61 / 16000 : ℝ) * (w 0 * w 10) + ((11 / 3200 : ℝ) * (w 0 * w 11) + (87 / 16000 : ℝ) * (w 0 * w 12)))))))) + (((((((91 / 32000 : ℝ) * (w 1 * w 1) + (63 / 16000 : ℝ) * (w 1 * w 2)) + ((11 / 3200 : ℝ) * (w 1 * w 3) + (63 / 16000 : ℝ) * (w 1 * w 4))) + (((63 / 16000 : ℝ) * (w 1 * w 5) + (57 / 16000 : ℝ) * (w 1 * w 6)) + ((41 / 16000 : ℝ) * (w 1 * w 7) + ((79 / 16000 : ℝ) * (w 1 * w 8) + (47 / 16000 : ℝ) * (w 1 * w 9))))) + ((((67 / 16000 : ℝ) * (w 1 * w 10) + (61 / 16000 : ℝ) * (w 1 * w 11)) + ((93 / 16000 : ℝ) * (w 1 * w 12) + ((7 / 6400 : ℝ) * (w 2 * w 2) + (43 / 16000 : ℝ) * (w 2 * w 3)))) + (((51 / 16000 : ℝ) * (w 2 * w 4) + (67 / 16000 : ℝ) * (w 2 * w 5)) + ((77 / 16000 : ℝ) * (w 2 * w 6) + ((9 / 3200 : ℝ) * (w 2 * w 7) + (83 / 16000 : ℝ) * (w 2 * w 8)))))) + (((((51 / 16000 : ℝ) * (w 2 * w 9) + (71 / 16000 : ℝ) * (w 2 * w 10)) + ((81 / 16000 : ℝ) * (w 2 * w 11) + ((81 / 16000 : ℝ) * (w 2 * w 12) + (19 / 32000 : ℝ) * (w 3 * w 3)))) + (((43 / 16000 : ℝ) * (w 3 * w 4) + (3 / 640 : ℝ) * (w 3 * w 5)) + ((101 / 16000 : ℝ) * (w 3 * w 6) + ((69 / 16000 : ℝ) * (w 3 * w 7) + (91 / 16000 : ℝ) * (w 3 * w 8))))) + ((((59 / 16000 : ℝ) * (w 3 * w 9) + (63 / 16000 : ℝ) * (w 3 * w 10)) + ((89 / 16000 : ℝ) * (w 3 * w 11) + ((57 / 16000 : ℝ) * (w 3 * w 12) + (7 / 6400 : ℝ) * (w 4 * w 4)))) + (((67 / 16000 : ℝ) * (w 4 * w 5) + (4061 / 16000 : ℝ) * (w 4 * w 6)) + ((61 / 16000 : ℝ) * (w 4 * w 7) + ((83 / 16000 : ℝ) * (w 4 * w 8) + (67 / 16000 : ℝ) * (w 4 * w 9))))))) + ((((((11 / 3200 : ℝ) * (w 4 * w 10) + (81 / 16000 : ℝ) * (w 4 * w 11)) + ((13 / 3200 : ℝ) * (w 4 * w 12) + (67 / 32000 : ℝ) * (w 5 * w 5))) + (((93 / 16000 : ℝ) * (w 5 * w 6) + (77 / 16000 : ℝ) * (w 5 * w 7)) + ((67 / 16000 : ℝ) * (w 5 * w 8) + ((67 / 16000 : ℝ) * (w 5 * w 9) + (71 / 16000 : ℝ) * (w 5 * w 10))))) + ((((81 / 16000 : ℝ) * (w 5 * w 11) + (49 / 16000 : ℝ) * (w 5 * w 12)) + ((11 / 6400 : ℝ) * (w 6 * w 6) + ((87 / 16000 : ℝ) * (w 6 * w 7) + (9 / 3200 : ℝ) * (w 6 * w 8)))) + (((61 / 16000 : ℝ) * (w 6 * w 9) + (13 / 3200 : ℝ) * (w 6 * w 10)) + ((59 / 16000 : ℝ) * (w 6 * w 11) + ((43 / 16000 : ℝ) * (w 6 * w 12) + (87 / 32000 : ℝ) * (w 7 * w 7)))))) + (((((61 / 16000 : ℝ) * (w 7 * w 8) + (61 / 16000 : ℝ) * (w 7 * w 9)) + ((13 / 3200 : ℝ) * (w 7 * w 10) + ((3 / 640 : ℝ) * (w 7 * w 11) + (59 / 16000 : ℝ) * (w 7 * w 12)))) + (((67 / 32000 : ℝ) * (w 8 * w 8) + (67 / 16000 : ℝ) * (w 8 * w 9)) + ((71 / 16000 : ℝ) * (w 8 * w 10) + ((13 / 3200 : ℝ) * (w 8 * w 11) + (13 / 3200 : ℝ) * (w 8 * w 12))))) + ((((67 / 32000 : ℝ) * (w 9 * w 9) + (71 / 16000 : ℝ) * (w 9 * w 10)) + ((13 / 3200 : ℝ) * (w 9 * w 11) + ((97 / 16000 : ℝ) * (w 9 * w 12) + (3 / 1280 : ℝ) * (w 10 * w 10)))) + (((69 / 16000 : ℝ) * (w 10 * w 11) + (69 / 16000 : ℝ) * (w 10 * w 12)) + ((63 / 32000 : ℝ) * (w 11 * w 11) + ((47 / 16000 : ℝ) * (w 11 * w 12) + (63 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h19)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (mul_nonneg (by norm_num) (mul_nonneg h4 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h43)) (mul_nonneg (by norm_num) (mul_nonneg h11 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h13 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h17 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h43)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h25)) (mul_nonneg (by norm_num) (mul_nonneg h19 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h32)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h34)) (mul_nonneg (by norm_num) (mul_nonneg h19 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (mul_nonneg (by norm_num) (mul_nonneg h21 h32)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h42)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h31)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h43)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h27 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h30)) (mul_nonneg (by norm_num) (mul_nonneg h30 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (mul_nonneg (by norm_num) (mul_nonneg h37 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h43)) (mul_nonneg (by norm_num) (mul_nonneg h42 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5)))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (mul_nonneg (by norm_num) (mul_nonneg h6 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (mul_nonneg (by norm_num) (mul_nonneg h7 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (mul_nonneg (by norm_num) (mul_nonneg h7 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h8)) (mul_nonneg (by norm_num) (mul_nonneg h8 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h11)) (mul_nonneg (by norm_num) (mul_nonneg h8 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h9)) (mul_nonneg (by norm_num) (mul_nonneg h9 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h12)) (mul_nonneg (by norm_num) (mul_nonneg h10 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, cut22, cut23, cut25, take022_0, take022_1, take022_2, take022_3, take022_4, take022_5, take022_6, take022_7, take022_8, take022_9, take022_10, take022_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take022_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take022_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take022_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take022_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take022_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take022_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take022_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take022_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take022_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take022_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take022_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take022_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell022
end E128Session82f0.QFull
