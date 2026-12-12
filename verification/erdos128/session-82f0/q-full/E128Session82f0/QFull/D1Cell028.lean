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

def take028_0 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take028_1 (w : W) : W := fun i => match i.val with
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

def take028_2 (w : W) : W := fun i => match i.val with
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

def take028_3 (w : W) : W := fun i => match i.val with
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

def take028_4 (w : W) : W := fun i => match i.val with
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

def take028_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take028_6 (w : W) : W := fun i => match i.val with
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

def take028_7 (w : W) : W := fun i => match i.val with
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

theorem cell028 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ cut13 w)
    (h38 : 0 ≤ (-(cut14 w)))
    (h39 : 0 ≤ (-(cut20 w)))
    (h40 : 0 ≤ (-(cut21 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut21 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap0 : ∀ i, 0 ≤ take028_0 w i ∧ take028_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take028_0 w) = mass w / 2 := by
    norm_num [mass, take028_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi1 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f0 w + (f2 w + f10 w)) + (f19 w + (cut0 w + (-(cut21 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap1 : ∀ i, 0 ≤ take028_1 w i ∧ take028_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take028_1 w) = mass w / 2 := by
    norm_num [mass, take028_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut12 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap2 : ∀ i, 0 ≤ take028_2 w i ∧ take028_2 w i ≤ w i := by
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
  have mass2 : mass (take028_2 w) = mass w / 2 := by
    norm_num [mass, take028_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi3 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (cut13 w + w 4) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap3 : ∀ i, 0 ≤ take028_3 w i ∧ take028_3 w i ≤ w i := by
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
  have mass3 : mass (take028_3 w) = mass w / 2 := by
    norm_num [mass, take028_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f12 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi4 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut13 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap4 : ∀ i, 0 ≤ take028_4 w i ∧ take028_4 w i ≤ w i := by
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
  have mass4 : mass (take028_4 w) = mass w / 2 := by
    norm_num [mass, take028_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut21 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap5 : ∀ i, 0 ≤ take028_5 w i ∧ take028_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take028_5 w) = mass w / 2 := by
    norm_num [mass, take028_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi6 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f4 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap6 : ∀ i, 0 ≤ take028_6 w i ∧ take028_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take028_6 w) = mass w / 2 := by
    norm_num [mass, take028_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + (f10 w + f19 w)) + ((-(cut1 w)) + (cut13 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21] ; ring
  have cap7 : ∀ i, 0 ≤ take028_7 w i ∧ take028_7 w i ≤ w i := by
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
  have mass7 : mass (take028_7 w) = mass w / 2 := by
    norm_num [mass, take028_7] ; ring
  have square0 : 0 ≤ (12097 / 10000000 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + ((-4) * (w 3) + w 4))) + (((-(w 5)) + (2 * (w 6) + w 7)) + ((-2) * (w 8) + (w 10 + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (3263 / 5000000 : ℝ) * (((((3 * (w 0) + w 1) + (4 * (w 2) + ((-2) * (w 4) + (-5) * (w 5)))) + ((w 6 + ((-(w 7)) + w 9)) + (6 * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (257 / 400000 : ℝ) * (((((5 * (w 1) + 6 * (w 2)) + (3 * (w 3) + ((-8) * (w 4) + (-6) * (w 5)))) + (((-3) * (w 6) + ((-(w 7)) + 3 * (w 8))) + (5 * (w 10) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1017 / 5000000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + (4 * (w 2) + ((-4) * (w 3) + (-5) * (w 5)))) + (((-2) * (w 6) + 3 * (w 8)) + (6 * (w 10) + ((-6) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (2907 / 5000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (3 * (w 2) + (-3) * (w 3))) + (((-3) * (w 5) + (-2) * (w 6)) + (2 * (w 8) + (4 * (w 10) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (37 / 200000 : ℝ) * (((((8 * (w 0) + ((-2) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + ((5 * (w 6) + (w 7 + (-5) * (w 8))) + ((w 9 + 4 * (w 10)) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (3 / 125000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-2) * (w 3) + (-(w 4))))) + (((-2) * (w 5) + (3 * (w 6) + w 7)) + ((-2) * (w 8) + (2 * (w 10) + (-2) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (2507 / 10000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((4 * (w 6) + (w 7 + (-3) * (w 8))) + ((w 9 + 3 * (w 10)) + ((-4) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((329299 / 10000000 : ℝ) * (energy (take028_0 w)) + (502643 / 10000000 : ℝ) * (energy (take028_1 w))) + ((416959 / 2500000 : ℝ) * (energy (take028_2 w)) + (1264677 / 10000000 : ℝ) * (energy (take028_3 w)))) + (((228779 / 2000000 : ℝ) * (energy (take028_4 w)) + (333093 / 1250000 : ℝ) * (energy (take028_5 w))) + ((18757 / 125000 : ℝ) * (energy (take028_6 w)) + (463173 / 5000000 : ℝ) * (energy (take028_7 w))))) := by
    calc
      0 ≤ ((((((((92063 / 1000000 : ℝ) * ((w 1) * (f2 w)) + (218761 / 1250000 : ℝ) * ((w 2) * (f2 w))) + ((177151 / 1250000 : ℝ) * ((w 4) * (f2 w)) + ((2753741 / 10000000 : ℝ) * ((w 4) * (cut13 w)) + (218517 / 2000000 : ℝ) * ((w 4) * ((-(cut21 w))))))) + (((62103 / 5000000 : ℝ) * ((w 6) * (f1 w)) + (675313 / 10000000 : ℝ) * ((w 6) * (f18 w))) + ((27107 / 10000000 : ℝ) * ((w 8) * (cut0 w)) + ((2729 / 80000 : ℝ) * ((w 10) * (f20 w)) + (66059 / 2000000 : ℝ) * ((w 10) * (cut0 w)))))) + ((((46401 / 62500 : ℝ) * ((w 11) * (f10 w)) + (3089747 / 10000000 : ℝ) * ((f0 w) * (f15 w))) + ((1689987 / 10000000 : ℝ) * ((f0 w) * (f20 w)) + ((192151 / 5000000 : ℝ) * ((f0 w) * (cut0 w)) + (965737 / 10000000 : ℝ) * ((f1 w) * (f2 w))))) + (((1576231 / 5000000 : ℝ) * ((f1 w) * (f7 w)) + ((475021 / 5000000 : ℝ) * ((f1 w) * (f8 w)) + (286703 / 10000000 : ℝ) * ((f1 w) * (f14 w)))) + ((3321741 / 10000000 : ℝ) * ((f1 w) * (f19 w)) + ((35393 / 2500000 : ℝ) * ((f1 w) * (f20 w)) + (3875473 / 10000000 : ℝ) * ((f2 w) * (f5 w))))))) + (((((763631 / 5000000 : ℝ) * ((f2 w) * (f8 w)) + (429047 / 5000000 : ℝ) * ((f2 w) * (f13 w))) + ((763023 / 5000000 : ℝ) * ((f2 w) * (f14 w)) + ((562639 / 1000000 : ℝ) * ((f2 w) * (f16 w)) + (2835377 / 10000000 : ℝ) * ((f2 w) * (f17 w))))) + (((1063007 / 5000000 : ℝ) * ((f2 w) * (f18 w)) + ((777971 / 1250000 : ℝ) * ((f2 w) * ((-(cut12 w)))) + (1181 / 62500 : ℝ) * ((f4 w) * (f9 w)))) + ((17903 / 80000 : ℝ) * ((f4 w) * (f10 w)) + ((481773 / 2500000 : ℝ) * ((f4 w) * (f19 w)) + (111651 / 1250000 : ℝ) * ((f4 w) * (cut13 w)))))) + ((((219951 / 1250000 : ℝ) * ((f4 w) * ((-(cut21 w)))) + (336729 / 5000000 : ℝ) * ((f5 w) * (f19 w))) + ((6889 / 400000 : ℝ) * ((f5 w) * ((-(cut21 w)))) + ((85847 / 10000000 : ℝ) * ((f6 w) * (f7 w)) + (208119 / 5000000 : ℝ) * ((f6 w) * (f8 w))))) + (((381503 / 10000000 : ℝ) * ((f6 w) * (f20 w)) + ((275229 / 10000000 : ℝ) * ((f6 w) * (cut13 w)) + (90157 / 1250000 : ℝ) * ((f6 w) * ((-(cut14 w)))))) + ((108157 / 5000000 : ℝ) * ((f6 w) * ((-(cut21 w)))) + ((3093 / 625000 : ℝ) * ((f7 w) * (f10 w)) + (127959 / 10000000 : ℝ) * ((f7 w) * (f18 w)))))))) + ((((((1831053 / 5000000 : ℝ) * ((f8 w) * (cut0 w)) + (8063 / 625000 : ℝ) * ((f8 w) * (cut13 w))) + ((3839 / 500000 : ℝ) * ((f9 w) * (f14 w)) + ((818207 / 5000000 : ℝ) * ((f9 w) * (f20 w)) + (4196869 / 10000000 : ℝ) * ((f10 w) * (f10 w))))) + (((2810723 / 10000000 : ℝ) * ((f10 w) * (f19 w)) + ((17617 / 2500000 : ℝ) * ((f10 w) * (f20 w)) + (968391 / 2500000 : ℝ) * ((f10 w) * (cut0 w)))) + ((3674591 / 10000000 : ℝ) * ((f10 w) * ((-(cut1 w)))) + ((2292439 / 5000000 : ℝ) * ((f10 w) * ((-(cut12 w)))) + (252383 / 2500000 : ℝ) * ((f10 w) * (cut13 w)))))) + ((((1171363 / 10000000 : ℝ) * ((f10 w) * ((-(cut14 w)))) + (1447203 / 10000000 : ℝ) * ((f12 w) * ((-(cut14 w))))) + ((23531 / 5000000 : ℝ) * ((f14 w) * (f19 w)) + ((4285889 / 10000000 : ℝ) * ((f15 w) * (f19 w)) + (50761 / 500000 : ℝ) * ((f15 w) * (cut0 w))))) + (((420487 / 2500000 : ℝ) * ((f15 w) * (cut13 w)) + ((23793 / 10000000 : ℝ) * ((f15 w) * ((-(cut21 w)))) + (951393 / 2500000 : ℝ) * ((f17 w) * (f19 w)))) + ((2236053 / 5000000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + ((393339 / 1250000 : ℝ) * ((f19 w) * ((-(cut12 w)))) + (2287089 / 10000000 : ℝ) * ((f19 w) * ((-(cut14 w))))))))) + (((((282651 / 2000000 : ℝ) * ((f20 w) * (cut13 w)) + (304887 / 1000000 : ℝ) * ((cut0 w) * ((-(cut1 w))))) + ((498433 / 10000000 : ℝ) * ((cut0 w) * ((-(cut12 w)))) + ((339307 / 2000000 : ℝ) * ((cut0 w) * ((-(cut14 w)))) + (8631 / 200000 : ℝ) * ((cut0 w) * ((-(cut20 w))))))) + (((230309 / 625000 : ℝ) * ((cut0 w) * ((-(cut21 w)))) + ((1210143 / 2500000 : ℝ) * (((-(cut1 w))) * ((-(cut21 w)))) + (3212263 / 5000000 : ℝ) * (((-(cut12 w))) * ((-(cut21 w)))))) + ((380751 / 2500000 : ℝ) * ((cut13 w) * (cut13 w)) + ((31977 / 5000000 : ℝ) * (((-(cut14 w))) * ((-(cut21 w)))) + (12097 / 10000000 : ℝ) * (((((4 * (w 0) + (-2) * (w 1)) + (3 * (w 2) + ((-4) * (w 3) + w 4))) + (((-(w 5)) + (2 * (w 6) + w 7)) + ((-2) * (w 8) + (w 10 + (-(w 11))))))) ^ 2))))) + ((((3263 / 5000000 : ℝ) * (((((3 * (w 0) + w 1) + (4 * (w 2) + ((-2) * (w 4) + (-5) * (w 5)))) + ((w 6 + ((-(w 7)) + w 9)) + (6 * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2) + (257 / 400000 : ℝ) * (((((5 * (w 1) + 6 * (w 2)) + (3 * (w 3) + ((-8) * (w 4) + (-6) * (w 5)))) + (((-3) * (w 6) + ((-(w 7)) + 3 * (w 8))) + (5 * (w 10) + ((-5) * (w 11) + w 12))))) ^ 2)) + ((1017 / 5000000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + (4 * (w 2) + ((-4) * (w 3) + (-5) * (w 5)))) + (((-2) * (w 6) + 3 * (w 8)) + (6 * (w 10) + ((-6) * (w 11) + w 12))))) ^ 2) + ((2907 / 5000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + (3 * (w 2) + (-3) * (w 3))) + (((-3) * (w 5) + (-2) * (w 6)) + (2 * (w 8) + (4 * (w 10) + (-4) * (w 11)))))) ^ 2) + (37 / 200000 : ℝ) * (((((8 * (w 0) + ((-2) * (w 1) + 6 * (w 2))) + ((-5) * (w 3) + ((-(w 4)) + (-4) * (w 5)))) + ((5 * (w 6) + (w 7 + (-5) * (w 8))) + ((w 9 + 4 * (w 10)) + ((-5) * (w 11) + w 12))))) ^ 2)))) + (((3 / 125000 : ℝ) * (((((4 * (w 0) + (-(w 1))) + (3 * (w 2) + ((-2) * (w 3) + (-(w 4))))) + (((-2) * (w 5) + (3 * (w 6) + w 7)) + ((-2) * (w 8) + (2 * (w 10) + (-2) * (w 11)))))) ^ 2) + ((2507 / 10000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((4 * (w 6) + (w 7 + (-3) * (w 8))) + ((w 9 + 3 * (w 10)) + ((-4) * (w 11) + w 12))))) ^ 2) + (257 / 40000000 : ℝ) * (w 0 * w 0))) + ((761 / 80000000 : ℝ) * (w 0 * w 1) + ((1003 / 80000000 : ℝ) * (w 0 * w 2) + (663 / 80000000 : ℝ) * (w 0 * w 3)))))))) + (((((((791 / 80000000 : ℝ) * (w 0 * w 4) + (649 / 80000000 : ℝ) * (w 0 * w 5)) + ((463 / 40000000 : ℝ) * (w 0 * w 6) + ((83 / 8000000 : ℝ) * (w 0 * w 7) + (741 / 80000000 : ℝ) * (w 0 * w 8)))) + (((13 / 1250000 : ℝ) * (w 0 * w 9) + (1007 / 80000000 : ℝ) * (w 0 * w 10)) + ((131 / 16000000 : ℝ) * (w 0 * w 11) + ((169 / 16000000 : ℝ) * (w 0 * w 12) + (471 / 80000000 : ℝ) * (w 1 * w 1))))) + ((((23 / 2000000 : ℝ) * (w 1 * w 2) + (227 / 20000000 : ℝ) * (w 1 * w 3)) + ((151 / 20000000 : ℝ) * (w 1 * w 4) + ((331 / 40000000 : ℝ) * (w 1 * w 5) + (723 / 80000000 : ℝ) * (w 1 * w 6)))) + (((771 / 80000000 : ℝ) * (w 1 * w 7) + ((457 / 40000000 : ℝ) * (w 1 * w 8) + (161 / 16000000 : ℝ) * (w 1 * w 9))) + ((239 / 20000000 : ℝ) * (w 1 * w 10) + ((173 / 20000000 : ℝ) * (w 1 * w 11) + (417 / 40000000 : ℝ) * (w 1 * w 12)))))) + (((((577 / 80000000 : ℝ) * (w 2 * w 2) + (387 / 40000000 : ℝ) * (w 2 * w 3)) + ((279 / 40000000 : ℝ) * (w 2 * w 4) + ((59 / 10000000 : ℝ) * (w 2 * w 5) + (813 / 80000000 : ℝ) * (w 2 * w 6)))) + (((781 / 80000000 : ℝ) * (w 2 * w 7) + ((209 / 20000000 : ℝ) * (w 2 * w 8) + (839 / 80000000 : ℝ) * (w 2 * w 9))) + ((579 / 40000000 : ℝ) * (w 2 * w 10) + ((259 / 40000000 : ℝ) * (w 2 * w 11) + (221 / 20000000 : ℝ) * (w 2 * w 12))))) + ((((97 / 16000000 : ℝ) * (w 3 * w 3) + (69 / 8000000 : ℝ) * (w 3 * w 4)) + ((199 / 20000000 : ℝ) * (w 3 * w 5) + ((141 / 16000000 : ℝ) * (w 3 * w 6) + (769 / 80000000 : ℝ) * (w 3 * w 7)))) + (((113 / 10000000 : ℝ) * (w 3 * w 8) + ((159 / 16000000 : ℝ) * (w 3 * w 9) + (409 / 40000000 : ℝ) * (w 3 * w 10))) + ((81 / 8000000 : ℝ) * (w 3 * w 11) + ((101 / 10000000 : ℝ) * (w 3 * w 12) + (113 / 16000000 : ℝ) * (w 4 * w 4))))))) + ((((((271 / 20000000 : ℝ) * (w 4 * w 5) + (913 / 80000000 : ℝ) * (w 4 * w 6)) + ((173 / 16000000 : ℝ) * (w 4 * w 7) + ((17 / 2000000 : ℝ) * (w 4 * w 8) + (159 / 16000000 : ℝ) * (w 4 * w 9)))) + (((281 / 40000000 : ℝ) * (w 4 * w 10) + ((509 / 40000000 : ℝ) * (w 4 * w 11) + (47 / 5000000 : ℝ) * (w 4 * w 12))) + ((583 / 80000000 : ℝ) * (w 5 * w 5) + ((827 / 80000000 : ℝ) * (w 5 * w 6) + (859 / 80000000 : ℝ) * (w 5 * w 7))))) + ((((369 / 40000000 : ℝ) * (w 5 * w 8) + (773 / 80000000 : ℝ) * (w 5 * w 9)) + ((111 / 20000000 : ℝ) * (w 5 * w 10) + ((11 / 800000 : ℝ) * (w 5 * w 11) + (73 / 8000000 : ℝ) * (w 5 * w 12)))) + (((113 / 20000000 : ℝ) * (w 6 * w 6) + ((21 / 2000000 : ℝ) * (w 6 * w 7) + (711 / 80000000 : ℝ) * (w 6 * w 8))) + ((413 / 40000000 : ℝ) * (w 6 * w 9) + ((801 / 80000000 : ℝ) * (w 6 * w 10) + (33 / 3200000 : ℝ) * (w 6 * w 11)))))) + (((((807 / 80000000 : ℝ) * (w 6 * w 12) + (103 / 20000000 : ℝ) * (w 7 * w 7)) + ((767 / 80000000 : ℝ) * (w 7 * w 8) + ((401 / 40000000 : ℝ) * (w 7 * w 9) + (761 / 80000000 : ℝ) * (w 7 * w 10)))) + (((841 / 80000000 : ℝ) * (w 7 * w 11) + ((791 / 80000000 : ℝ) * (w 7 * w 12) + (451 / 80000000 : ℝ) * (w 8 * w 8))) + ((801 / 80000000 : ℝ) * (w 8 * w 9) + ((107 / 10000000 : ℝ) * (w 8 * w 10) + (97 / 10000000 : ℝ) * (w 8 * w 11))))) + ((((407 / 40000000 : ℝ) * (w 8 * w 12) + (203 / 40000000 : ℝ) * (w 9 * w 9)) + ((859 / 80000000 : ℝ) * (w 9 * w 10) + ((771 / 80000000 : ℝ) * (w 9 * w 11) + (833 / 80000000 : ℝ) * (w 9 * w 12)))) + (((589 / 80000000 : ℝ) * (w 10 * w 10) + ((257 / 40000000 : ℝ) * (w 10 * w 11) + (109 / 10000000 : ℝ) * (w 10 * w 12))) + ((533 / 80000000 : ℝ) * (w 11 * w 11) + ((93 / 10000000 : ℝ) * (w 11 * w 12) + (411 / 80000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h37)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (mul_nonneg (by norm_num) (mul_nonneg h6 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h33)) (mul_nonneg (by norm_num) (mul_nonneg h10 h34)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h23)) (mul_nonneg (by norm_num) (mul_nonneg h13 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h21)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h18))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h36)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h17 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h40)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h21))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h38)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h31)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h34)) (mul_nonneg (by norm_num) (mul_nonneg h21 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h36)) (mul_nonneg (by norm_num) (mul_nonneg h23 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (mul_nonneg (by norm_num) (mul_nonneg h25 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (mul_nonneg (by norm_num) (mul_nonneg h28 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h40)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h36)) (mul_nonneg (by norm_num) (mul_nonneg h32 h38))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h37)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h38)) (mul_nonneg (by norm_num) (mul_nonneg h34 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h40)) (mul_nonneg (by norm_num) (mul_nonneg h36 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h40)) square0)))) (add_nonneg (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5))) (add_nonneg (add_nonneg square6 (add_nonneg square7 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut14, cut20, cut21, take028_0, take028_1, take028_2, take028_3, take028_4, take028_5, take028_6, take028_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take028_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take028_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take028_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take028_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take028_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take028_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take028_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take028_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell028
end E128Session82f0.QFull
