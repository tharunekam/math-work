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

def take017_0 (w : W) : W := fun i => match i.val with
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
  | 11 => 0
  | _ => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))

def take017_1 (w : W) : W := fun i => match i.val with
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

def take017_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take017_3 (w : W) : W := fun i => match i.val with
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

def take017_4 (w : W) : W := fun i => match i.val with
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

def take017_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take017_6 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take017_7 (w : W) : W := fun i => match i.val with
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

def take017_8 (w : W) : W := fun i => match i.val with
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

theorem cell017 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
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
    (h38 : 0 ≤ cut14 w)
    (h39 : 0 ≤ (-(cut15 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 3 + w 9)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap0 : ∀ i, 0 ≤ take017_0 w i ∧ take017_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take017_0 w) = mass w / 2 := by
    norm_num [mass, take017_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f18 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap1 : ∀ i, 0 ≤ take017_1 w i ∧ take017_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take017_1 w) = mass w / 2 := by
    norm_num [mass, take017_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f17 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap2 : ∀ i, 0 ≤ take017_2 w i ∧ take017_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take017_2 w) = mass w / 2 := by
    norm_num [mass, take017_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap3 : ∀ i, 0 ≤ take017_3 w i ∧ take017_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
  have mass3 : mass (take017_3 w) = mass w / 2 := by
    norm_num [mass, take017_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f1 w + (f2 w + f17 w)) + ((f19 w + cut14 w) + ((-(cut15 w)) + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi4 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap4 : ∀ i, 0 ≤ take017_4 w i ∧ take017_4 w i ≤ w i := by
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
  have mass4 : mass (take017_4 w) = mass w / 2 := by
    norm_num [mass, take017_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + 2 * (f19 w))) + ((-(cut1 w)) + (cut13 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut14 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap5 : ∀ i, 0 ≤ take017_5 w i ∧ take017_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take017_5 w) = mass w / 2 := by
    norm_num [mass, take017_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12))) := by
    calc
      0 ≤ ((2 * (f2 w) + f17 w) + (f19 w + (cut14 w + (-(cut15 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi6 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 7 + w 9) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((-(cut15 w)) + (w 10 + w 12)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap6 : ∀ i, 0 ≤ take017_6 w i ∧ take017_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take017_6 w) = mass w / 2 := by
    norm_num [mass, take017_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut15 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap7 : ∀ i, 0 ≤ take017_7 w i ∧ take017_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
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
  have mass7 : mass (take017_7 w) = mass w / 2 := by
    norm_num [mass, take017_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ ((-(cut15 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have hi8 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15] ; ring
  have cap8 : ∀ i, 0 ≤ take017_8 w i ∧ take017_8 w i ≤ w i := by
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
  have mass8 : mass (take017_8 w) = mass w / 2 := by
    norm_num [mass, take017_8] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((1 / 10 : ℝ) * (energy (take017_0 w)) + (31 / 1000 : ℝ) * (energy (take017_1 w))) + ((43 / 500 : ℝ) * (energy (take017_2 w)) + (51 / 250 : ℝ) * (energy (take017_3 w)))) + (((81 / 1000 : ℝ) * (energy (take017_4 w)) + (93 / 1000 : ℝ) * (energy (take017_5 w))) + ((19 / 1000 : ℝ) * (energy (take017_6 w)) + ((3 / 100 : ℝ) * (energy (take017_7 w)) + (89 / 250 : ℝ) * (energy (take017_8 w)))))) := by
    calc
      0 ≤ ((((((((1 / 125 : ℝ) * ((w 1) * (f6 w)) + (23 / 1000 : ℝ) * ((w 1) * (f19 w))) + ((11 / 250 : ℝ) * ((w 1) * ((-(cut15 w)))) + ((13 / 1000 : ℝ) * ((w 4) * (f1 w)) + (37 / 500 : ℝ) * ((w 4) * (f2 w))))) + (((111 / 250 : ℝ) * ((w 4) * (f9 w)) + (43 / 1000 : ℝ) * ((w 4) * (f10 w))) + ((209 / 1000 : ℝ) * ((w 4) * (f19 w)) + ((97 / 500 : ℝ) * ((w 4) * ((-(cut15 w)))) + (409 / 1000 : ℝ) * ((w 6) * (f1 w)))))) + ((((141 / 1000 : ℝ) * ((w 6) * (f4 w)) + (83 / 200 : ℝ) * ((w 8) * (f2 w))) + ((43 / 1000 : ℝ) * ((f0 w) * (f10 w)) + ((111 / 500 : ℝ) * ((f0 w) * (f17 w)) + (183 / 1000 : ℝ) * ((f0 w) * (f19 w))))) + (((1 / 100 : ℝ) * ((f0 w) * ((-(cut1 w)))) + ((22 / 125 : ℝ) * ((f0 w) * ((-(cut15 w)))) + (18 / 125 : ℝ) * ((f1 w) * (f10 w)))) + ((363 / 1000 : ℝ) * ((f1 w) * (f17 w)) + ((14 / 125 : ℝ) * ((f1 w) * (cut14 w)) + (21 / 100 : ℝ) * ((f1 w) * ((-(cut15 w))))))))) + (((((137 / 500 : ℝ) * ((f2 w) * (f2 w)) + (101 / 250 : ℝ) * ((f2 w) * (f3 w))) + ((137 / 125 : ℝ) * ((f2 w) * (f4 w)) + ((167 / 1000 : ℝ) * ((f2 w) * (f5 w)) + (1 / 100 : ℝ) * ((f2 w) * (f8 w))))) + (((71 / 250 : ℝ) * ((f2 w) * (f9 w)) + (7 / 125 : ℝ) * ((f2 w) * (f10 w))) + ((91 / 500 : ℝ) * ((f2 w) * (f11 w)) + ((93 / 100 : ℝ) * ((f2 w) * (f19 w)) + (277 / 500 : ℝ) * ((f2 w) * ((-(cut12 w)))))))) + ((((101 / 500 : ℝ) * ((f2 w) * (cut14 w)) + (53 / 250 : ℝ) * ((f3 w) * (f19 w))) + ((1 / 100 : ℝ) * ((f3 w) * ((-(cut15 w)))) + ((64 / 125 : ℝ) * ((f4 w) * (f9 w)) + (126 / 125 : ℝ) * ((f4 w) * (f17 w))))) + (((113 / 200 : ℝ) * ((f4 w) * (f19 w)) + ((373 / 1000 : ℝ) * ((f4 w) * (cut0 w)) + (11 / 125 : ℝ) * ((f4 w) * (cut13 w)))) + ((169 / 200 : ℝ) * ((f4 w) * (cut14 w)) + ((881 / 1000 : ℝ) * ((f4 w) * ((-(cut15 w)))) + (11 / 20 : ℝ) * ((f5 w) * (f17 w)))))))) + ((((((33 / 1000 : ℝ) * ((f5 w) * (f19 w)) + (13 / 1000 : ℝ) * ((f5 w) * ((-(cut1 w))))) + ((103 / 250 : ℝ) * ((f5 w) * (cut14 w)) + ((43 / 1000 : ℝ) * ((f6 w) * (f7 w)) + (1 / 200 : ℝ) * ((f6 w) * (f8 w))))) + (((11 / 250 : ℝ) * ((f6 w) * (f17 w)) + (1 / 100 : ℝ) * ((f6 w) * ((-(cut1 w))))) + ((23 / 125 : ℝ) * ((f6 w) * (cut13 w)) + ((3 / 1000 : ℝ) * ((f7 w) * (f13 w)) + (9 / 200 : ℝ) * ((f7 w) * ((-(cut15 w)))))))) + ((((39 / 250 : ℝ) * ((f8 w) * (f10 w)) + (31 / 250 : ℝ) * ((f8 w) * (f18 w))) + ((23 / 500 : ℝ) * ((f9 w) * (f10 w)) + ((23 / 200 : ℝ) * ((f10 w) * (f19 w)) + (29 / 200 : ℝ) * ((f10 w) * (cut14 w))))) + (((1 / 125 : ℝ) * ((f11 w) * ((-(cut15 w)))) + ((43 / 1000 : ℝ) * ((f14 w) * (f14 w)) + (119 / 500 : ℝ) * ((f14 w) * (f17 w)))) + ((93 / 1000 : ℝ) * ((f14 w) * (cut0 w)) + ((1 / 50 : ℝ) * ((f14 w) * ((-(cut1 w)))) + (99 / 500 : ℝ) * ((f14 w) * (cut14 w))))))) + (((((28 / 125 : ℝ) * ((f15 w) * (f18 w)) + (13 / 1000 : ℝ) * ((f15 w) * ((-(cut1 w))))) + ((83 / 500 : ℝ) * ((f15 w) * ((-(cut15 w)))) + ((23 / 1000 : ℝ) * ((f17 w) * (cut13 w)) + (1 / 100 : ℝ) * ((f17 w) * (cut14 w))))) + (((327 / 1000 : ℝ) * ((f19 w) * (f19 w)) + (37 / 250 : ℝ) * ((f19 w) * ((-(cut1 w))))) + ((97 / 500 : ℝ) * ((f19 w) * (cut14 w)) + ((141 / 1000 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + (89 / 500 : ℝ) * (((-(cut1 w))) * (cut14 w)))))) + ((((149 / 1000 : ℝ) * ((cut13 w) * (cut13 w)) + (159 / 1000 : ℝ) * ((cut13 w) * (cut14 w))) + ((33 / 250 : ℝ) * ((cut13 w) * ((-(cut15 w)))) + ((121 / 500 : ℝ) * ((cut14 w) * (cut14 w)) + (67 / 32000 : ℝ) * (w 0 * w 0)))) + (((59 / 16000 : ℝ) * (w 0 * w 1) + ((43 / 16000 : ℝ) * (w 0 * w 2) + (67 / 16000 : ℝ) * (w 0 * w 3))) + ((19 / 3200 : ℝ) * (w 0 * w 4) + ((3 / 640 : ℝ) * (w 0 * w 5) + (73 / 16000 : ℝ) * (w 0 * w 6)))))))) + (((((((79 / 16000 : ℝ) * (w 0 * w 7) + (83 / 16000 : ℝ) * (w 0 * w 8)) + ((57 / 16000 : ℝ) * (w 0 * w 9) + ((83 / 16000 : ℝ) * (w 0 * w 10) + (61 / 16000 : ℝ) * (w 0 * w 11)))) + (((77 / 16000 : ℝ) * (w 0 * w 12) + (51 / 32000 : ℝ) * (w 1 * w 1)) + ((51 / 16000 : ℝ) * (w 1 * w 2) + ((91 / 16000 : ℝ) * (w 1 * w 3) + (103 / 16000 : ℝ) * (w 1 * w 4))))) + ((((83 / 16000 : ℝ) * (w 1 * w 5) + (81 / 16000 : ℝ) * (w 1 * w 6)) + ((87 / 16000 : ℝ) * (w 1 * w 7) + ((3 / 640 : ℝ) * (w 1 * w 8) + (49 / 16000 : ℝ) * (w 1 * w 9)))) + (((91 / 16000 : ℝ) * (w 1 * w 10) + ((53 / 16000 : ℝ) * (w 1 * w 11) + (17 / 3200 : ℝ) * (w 1 * w 12))) + ((83 / 32000 : ℝ) * (w 2 * w 2) + ((91 / 16000 : ℝ) * (w 2 * w 3) + (87 / 16000 : ℝ) * (w 2 * w 4)))))) + (((((83 / 16000 : ℝ) * (w 2 * w 5) + (81 / 16000 : ℝ) * (w 2 * w 6)) + ((71 / 16000 : ℝ) * (w 2 * w 7) + ((59 / 16000 : ℝ) * (w 2 * w 8) + (81 / 16000 : ℝ) * (w 2 * w 9)))) + (((3 / 640 : ℝ) * (w 2 * w 10) + (69 / 16000 : ℝ) * (w 2 * w 11)) + ((69 / 16000 : ℝ) * (w 2 * w 12) + ((67 / 32000 : ℝ) * (w 3 * w 3) + (47 / 16000 : ℝ) * (w 3 * w 4))))) + ((((43 / 16000 : ℝ) * (w 3 * w 5) + (73 / 16000 : ℝ) * (w 3 * w 6)) + ((47 / 16000 : ℝ) * (w 3 * w 7) + ((67 / 16000 : ℝ) * (w 3 * w 8) + (89 / 16000 : ℝ) * (w 3 * w 9)))) + (((51 / 16000 : ℝ) * (w 3 * w 10) + ((93 / 16000 : ℝ) * (w 3 * w 11) + (77 / 16000 : ℝ) * (w 3 * w 12))) + ((27 / 32000 : ℝ) * (w 4 * w 4) + ((39 / 16000 : ℝ) * (w 4 * w 5) + (53 / 16000 : ℝ) * (w 4 * w 6))))))) + ((((((43 / 16000 : ℝ) * (w 4 * w 7) + (79 / 16000 : ℝ) * (w 4 * w 8)) + ((17 / 3200 : ℝ) * (w 4 * w 9) + ((31 / 16000 : ℝ) * (w 4 * w 10) + (21 / 3200 : ℝ) * (w 4 * w 11)))) + (((57 / 16000 : ℝ) * (w 4 * w 12) + (51 / 32000 : ℝ) * (w 5 * w 5)) + ((13 / 3200 : ℝ) * (w 5 * w 6) + ((71 / 16000 : ℝ) * (w 5 * w 7) + (3 / 640 : ℝ) * (w 5 * w 8))))) + ((((81 / 16000 : ℝ) * (w 5 * w 9) + (43 / 16000 : ℝ) * (w 5 * w 10)) + ((17 / 3200 : ℝ) * (w 5 * w 11) + ((69 / 16000 : ℝ) * (w 5 * w 12) + (47 / 32000 : ℝ) * (w 6 * w 6)))) + (((17 / 3200 : ℝ) * (w 6 * w 7) + ((57 / 16000 : ℝ) * (w 6 * w 8) + (79 / 16000 : ℝ) * (w 6 * w 9))) + ((57 / 16000 : ℝ) * (w 6 * w 10) + ((67 / 16000 : ℝ) * (w 6 * w 11) + (51 / 16000 : ℝ) * (w 6 * w 12)))))) + (((((59 / 32000 : ℝ) * (w 7 * w 7) + (79 / 16000 : ℝ) * (w 7 * w 8)) + ((69 / 16000 : ℝ) * (w 7 * w 9) + ((63 / 16000 : ℝ) * (w 7 * w 10) + (73 / 16000 : ℝ) * (w 7 * w 11)))) + (((57 / 16000 : ℝ) * (w 7 * w 12) + (67 / 32000 : ℝ) * (w 8 * w 8)) + ((57 / 16000 : ℝ) * (w 8 * w 9) + ((83 / 16000 : ℝ) * (w 8 * w 10) + (77 / 16000 : ℝ) * (w 8 * w 11))))) + ((((61 / 16000 : ℝ) * (w 8 * w 12) + (79 / 32000 : ℝ) * (w 9 * w 9)) + ((73 / 16000 : ℝ) * (w 9 * w 10) + ((51 / 16000 : ℝ) * (w 9 * w 11) + (51 / 16000 : ℝ) * (w 9 * w 12)))) + (((7 / 6400 : ℝ) * (w 10 * w 10) + ((109 / 16000 : ℝ) * (w 10 * w 11) + (61 / 16000 : ℝ) * (w 10 * w 12))) + ((23 / 32000 : ℝ) * (w 11 * w 11) + ((71 / 16000 : ℝ) * (w 11 * w 12) + (87 / 32000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h19)) (mul_nonneg (by norm_num) (mul_nonneg h1 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h14)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h22)) (mul_nonneg (by norm_num) (mul_nonneg h4 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h39)) (mul_nonneg (by norm_num) (mul_nonneg h6 h14)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h17)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h30)) (mul_nonneg (by norm_num) (mul_nonneg h13 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h39)) (mul_nonneg (by norm_num) (mul_nonneg h14 h23)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h39))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h24)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h36)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h38)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h22)) (mul_nonneg (by norm_num) (mul_nonneg h17 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h34)) (mul_nonneg (by norm_num) (mul_nonneg h17 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h39)) (mul_nonneg (by norm_num) (mul_nonneg h18 h30)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h30)) (mul_nonneg (by norm_num) (mul_nonneg h19 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h26)) (mul_nonneg (by norm_num) (mul_nonneg h20 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h24 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h27)) (mul_nonneg (by norm_num) (mul_nonneg h27 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (mul_nonneg (by norm_num) (mul_nonneg h28 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h37)) (mul_nonneg (by norm_num) (mul_nonneg h30 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h35 h38)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h38)) (mul_nonneg (by norm_num) (mul_nonneg h0 h0))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut15, take017_0, take017_1, take017_2, take017_3, take017_4, take017_5, take017_6, take017_7, take017_8] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take017_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take017_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take017_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take017_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take017_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take017_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take017_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take017_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take017_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8]
#print axioms cell017
end E128Session82f0.QFull
