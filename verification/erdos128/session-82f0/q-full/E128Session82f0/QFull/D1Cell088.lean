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

def take088_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take088_1 (w : W) : W := fun i => match i.val with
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

def take088_2 (w : W) : W := fun i => match i.val with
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

def take088_3 (w : W) : W := fun i => match i.val with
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

def take088_4 (w : W) : W := fun i => match i.val with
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

def take088_5 (w : W) : W := fun i => match i.val with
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

def take088_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take088_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

theorem cell088 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (_h17 : 0 ≤ f4 w)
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
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ cut89 w)
    (h41 : 0 ≤ (-(cut90 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut90 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap0 : ∀ i, 0 ≤ take088_0 w i ∧ take088_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take088_0 w) = mass w / 2 := by
    norm_num [mass, take088_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi1 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap1 : ∀ i, 0 ≤ take088_1 w i ∧ take088_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take088_1 w) = mass w / 2 := by
    norm_num [mass, take088_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap2 : ∀ i, 0 ≤ take088_2 w i ∧ take088_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take088_2 w) = mass w / 2 := by
    norm_num [mass, take088_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi3 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap3 : ∀ i, 0 ≤ take088_3 w i ∧ take088_3 w i ≤ w i := by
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
  have mass3 : mass (take088_3 w) = mass w / 2 := by
    norm_num [mass, take088_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ cut89 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi4 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap4 : ∀ i, 0 ≤ take088_4 w i ∧ take088_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take088_4 w) = mass w / 2 := by
    norm_num [mass, take088_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap5 : ∀ i, 0 ≤ take088_5 w i ∧ take088_5 w i ≤ w i := by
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
  have mass5 : mass (take088_5 w) = mass w / 2 := by
    norm_num [mass, take088_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut85 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi6 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap6 : ∀ i, 0 ≤ take088_6 w i ∧ take088_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take088_6 w) = mass w / 2 := by
    norm_num [mass, take088_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut90 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90] ; ring
  have cap7 : ∀ i, 0 ≤ take088_7 w i ∧ take088_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take088_7 w) = mass w / 2 := by
    norm_num [mass, take088_7] ; ring
  have square0 : 0 ≤ (101 / 50000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + w 6))) + ((2 * (w 7) + ((-(w 8)) + w 9)) + (2 * (w 10) + ((-2) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (2 / 3125 : ℝ) * (((((6 * (w 0) + 4 * (w 1)) + ((-(w 2)) + (w 3 + (-3) * (w 4)))) + ((7 * (w 7) + ((-5) * (w 8) + (-8) * (w 9))) + (5 * (w 10) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((1147 / 100000 : ℝ) * (energy (take088_0 w)) + (5083 / 25000 : ℝ) * (energy (take088_1 w))) + ((113 / 50000 : ℝ) * (energy (take088_2 w)) + (24533 / 100000 : ℝ) * (energy (take088_3 w)))) + (((103 / 3125 : ℝ) * (energy (take088_4 w)) + (3881 / 20000 : ℝ) * (energy (take088_5 w))) + ((9 / 250 : ℝ) * (energy (take088_6 w)) + (27461 / 100000 : ℝ) * (energy (take088_7 w))))) := by
    calc
      0 ≤ ((((((((1731 / 25000 : ℝ) * ((w 0) * (f6 w)) + (16517 / 50000 : ℝ) * ((w 0) * (f7 w))) + ((61 / 100000 : ℝ) * ((w 0) * (f13 w)) + ((853 / 100000 : ℝ) * ((w 0) * (f14 w)) + (2343 / 100000 : ℝ) * ((w 0) * ((-(cut76 w))))))) + (((109 / 2000 : ℝ) * ((w 0) * (cut89 w)) + (99 / 50000 : ℝ) * ((w 2) * (f1 w))) + ((11 / 100000 : ℝ) * ((w 2) * (f5 w)) + ((269 / 25000 : ℝ) * ((w 2) * (f9 w)) + (2771 / 100000 : ℝ) * ((w 2) * (f10 w)))))) + ((((113 / 10000 : ℝ) * ((w 2) * ((-(cut0 w)))) + (2069 / 100000 : ℝ) * ((w 2) * (cut88 w))) + ((2077 / 25000 : ℝ) * ((w 4) * (f3 w)) + ((1067 / 10000 : ℝ) * ((w 4) * (f20 w)) + (1399 / 100000 : ℝ) * ((w 4) * ((-(cut45 w))))))) + (((2047 / 100000 : ℝ) * ((w 5) * (f0 w)) + ((49 / 4000 : ℝ) * ((w 5) * (f5 w)) + (2031 / 100000 : ℝ) * ((w 5) * (f7 w)))) + ((1463 / 50000 : ℝ) * ((w 5) * (f12 w)) + ((1583 / 6250 : ℝ) * ((w 5) * (f19 w)) + (451 / 100000 : ℝ) * ((w 5) * ((-(cut0 w))))))))) + (((((8649 / 100000 : ℝ) * ((w 5) * ((-(cut85 w)))) + (1763 / 12500 : ℝ) * ((f1 w) * (f2 w))) + ((939 / 50000 : ℝ) * ((f1 w) * (f14 w)) + ((28961 / 100000 : ℝ) * ((f1 w) * (f20 w)) + (201 / 10000 : ℝ) * ((f1 w) * ((-(cut45 w))))))) + (((2689 / 100000 : ℝ) * ((f1 w) * ((-(cut85 w)))) + ((1343 / 12500 : ℝ) * ((f1 w) * (cut89 w)) + (5191 / 100000 : ℝ) * ((f1 w) * ((-(cut90 w)))))) + ((2337 / 50000 : ℝ) * ((f2 w) * (f3 w)) + ((16261 / 100000 : ℝ) * ((f2 w) * (f6 w)) + (4021 / 20000 : ℝ) * ((f2 w) * (f8 w)))))) + ((((12697 / 25000 : ℝ) * ((f2 w) * (f10 w)) + (6539 / 12500 : ℝ) * ((f2 w) * (f16 w))) + ((1673 / 50000 : ℝ) * ((f2 w) * (f17 w)) + ((161 / 1250 : ℝ) * ((f2 w) * (f19 w)) + (7963 / 50000 : ℝ) * ((f2 w) * ((-(cut0 w))))))) + (((1381 / 100000 : ℝ) * ((f3 w) * (f3 w)) + ((401 / 25000 : ℝ) * ((f3 w) * (f6 w)) + (1221 / 100000 : ℝ) * ((f3 w) * (f15 w)))) + ((703 / 25000 : ℝ) * ((f3 w) * ((-(cut45 w)))) + ((9887 / 100000 : ℝ) * ((f3 w) * ((-(cut76 w)))) + (791 / 3125 : ℝ) * ((f5 w) * (f20 w)))))))) + ((((((3377 / 100000 : ℝ) * ((f5 w) * ((-(cut76 w)))) + (629 / 50000 : ℝ) * ((f5 w) * (cut84 w))) + ((183 / 100000 : ℝ) * ((f5 w) * (cut89 w)) + ((10111 / 100000 : ℝ) * ((f6 w) * (f6 w)) + (6269 / 50000 : ℝ) * ((f6 w) * (f7 w))))) + (((361 / 25000 : ℝ) * ((f6 w) * (f9 w)) + (6867 / 50000 : ℝ) * ((f6 w) * (f20 w))) + ((1053 / 20000 : ℝ) * ((f7 w) * (f7 w)) + ((5633 / 20000 : ℝ) * ((f7 w) * (f10 w)) + (1291 / 10000 : ℝ) * ((f7 w) * (f13 w)))))) + ((((6441 / 20000 : ℝ) * ((f7 w) * (f19 w)) + (249 / 100000 : ℝ) * ((f8 w) * (f8 w))) + ((1947 / 25000 : ℝ) * ((f8 w) * (f20 w)) + ((1981 / 4000 : ℝ) * ((f10 w) * (f14 w)) + (33 / 6250 : ℝ) * ((f10 w) * (f19 w))))) + (((3557 / 100000 : ℝ) * ((f10 w) * (f20 w)) + ((4743 / 50000 : ℝ) * ((f10 w) * ((-(cut85 w)))) + (61 / 1000 : ℝ) * ((f13 w) * (f13 w)))) + ((459 / 100000 : ℝ) * ((f13 w) * (f14 w)) + ((1633 / 100000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (4461 / 25000 : ℝ) * ((f14 w) * (f16 w))))))) + (((((233 / 12500 : ℝ) * ((f14 w) * (f18 w)) + (643 / 25000 : ℝ) * ((f14 w) * (f19 w))) + ((2277 / 100000 : ℝ) * ((f15 w) * (f19 w)) + ((7791 / 100000 : ℝ) * ((f16 w) * ((-(cut76 w)))) + (2963 / 50000 : ℝ) * ((f17 w) * (f19 w))))) + (((2249 / 6250 : ℝ) * ((f19 w) * (f19 w)) + ((1819 / 100000 : ℝ) * ((f19 w) * (f20 w)) + (4459 / 20000 : ℝ) * ((f19 w) * ((-(cut0 w)))))) + ((2323 / 50000 : ℝ) * ((f19 w) * (cut84 w)) + ((6007 / 12500 : ℝ) * ((f19 w) * (cut89 w)) + (3359 / 100000 : ℝ) * ((f19 w) * ((-(cut90 w)))))))) + ((((819 / 12500 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (61 / 50000 : ℝ) * ((f20 w) * (cut88 w))) + ((67 / 20000 : ℝ) * ((cut88 w) * (cut89 w)) + ((113 / 10000 : ℝ) * ((cut88 w) * ((-(cut90 w)))) + (11743 / 100000 : ℝ) * ((cut89 w) * (cut89 w))))) + (((101 / 50000 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + w 6))) + ((2 * (w 7) + ((-(w 8)) + w 9)) + (2 * (w 10) + ((-2) * (w 11) + (-(w 12))))))) ^ 2) + ((2 / 3125 : ℝ) * (((((6 * (w 0) + 4 * (w 1)) + ((-(w 2)) + (w 3 + (-3) * (w 4)))) + ((7 * (w 7) + ((-5) * (w 8) + (-8) * (w 9))) + (5 * (w 10) + ((-5) * (w 11) + w 12))))) ^ 2) + (31 / 400000 : ℝ) * (w 0 * w 0))) + ((49 / 160000 : ℝ) * (w 0 * w 1) + ((63 / 200000 : ℝ) * (w 0 * w 2) + (3 / 8000 : ℝ) * (w 0 * w 3)))))))) + (((((((3 / 6400 : ℝ) * (w 0 * w 4) + (277 / 800000 : ℝ) * (w 0 * w 5)) + ((247 / 800000 : ℝ) * (w 0 * w 6) + ((133 / 800000 : ℝ) * (w 0 * w 7) + (357 / 800000 : ℝ) * (w 0 * w 8)))) + (((347 / 800000 : ℝ) * (w 0 * w 9) + (33 / 160000 : ℝ) * (w 0 * w 10)) + ((373 / 800000 : ℝ) * (w 0 * w 11) + ((29 / 80000 : ℝ) * (w 0 * w 12) + (111 / 800000 : ℝ) * (w 1 * w 1))))) + ((((301 / 800000 : ℝ) * (w 1 * w 2) + (261 / 800000 : ℝ) * (w 1 * w 3)) + ((9 / 25000 : ℝ) * (w 1 * w 4) + ((139 / 400000 : ℝ) * (w 1 * w 5) + (37 / 100000 : ℝ) * (w 1 * w 6)))) + (((23 / 80000 : ℝ) * (w 1 * w 7) + ((31 / 80000 : ℝ) * (w 1 * w 8) + (87 / 200000 : ℝ) * (w 1 * w 9))) + ((127 / 400000 : ℝ) * (w 1 * w 10) + ((147 / 400000 : ℝ) * (w 1 * w 11) + (259 / 800000 : ℝ) * (w 1 * w 12)))))) + (((((59 / 400000 : ℝ) * (w 2 * w 2) + (73 / 200000 : ℝ) * (w 2 * w 3)) + ((59 / 160000 : ℝ) * (w 2 * w 4) + ((277 / 800000 : ℝ) * (w 2 * w 5) + (263 / 800000 : ℝ) * (w 2 * w 6)))) + (((253 / 800000 : ℝ) * (w 2 * w 7) + ((277 / 800000 : ℝ) * (w 2 * w 8) + (259 / 800000 : ℝ) * (w 2 * w 9))) + ((253 / 800000 : ℝ) * (w 2 * w 10) + ((301 / 800000 : ℝ) * (w 2 * w 11) + (141 / 400000 : ℝ) * (w 2 * w 12))))) + ((((67 / 400000 : ℝ) * (w 3 * w 3) + (263 / 800000 : ℝ) * (w 3 * w 4)) + ((270613 / 800000 : ℝ) * (w 3 * w 5) + ((287 / 800000 : ℝ) * (w 3 * w 6) + (269 / 800000 : ℝ) * (w 3 * w 7)))) + (((277 / 800000 : ℝ) * (w 3 * w 8) + ((63 / 160000 : ℝ) * (w 3 * w 9) + (277 / 800000 : ℝ) * (w 3 * w 10))) + ((269 / 800000 : ℝ) * (w 3 * w 11) + ((129 / 400000 : ℝ) * (w 3 * w 12) + (113 / 800000 : ℝ) * (w 4 * w 4))))))) + ((((((7 / 20000 : ℝ) * (w 4 * w 5) + (29 / 80000 : ℝ) * (w 4 * w 6)) + ((43 / 100000 : ℝ) * (w 4 * w 7) + ((29 / 100000 : ℝ) * (w 4 * w 8) + (123 / 400000 : ℝ) * (w 4 * w 9)))) + (((21 / 50000 : ℝ) * (w 4 * w 10) + ((13 / 50000 : ℝ) * (w 4 * w 11) + (269 / 800000 : ℝ) * (w 4 * w 12))) + ((27 / 160000 : ℝ) * (w 5 * w 5) + ((33 / 100000 : ℝ) * (w 5 * w 6) + (143 / 400000 : ℝ) * (w 5 * w 7))))) + ((((27 / 80000 : ℝ) * (w 5 * w 8) + (69 / 200000 : ℝ) * (w 5 * w 9)) + ((139 / 400000 : ℝ) * (w 5 * w 10) + ((139 / 400000 : ℝ) * (w 5 * w 11) + (267 / 800000 : ℝ) * (w 5 * w 12)))) + (((129 / 800000 : ℝ) * (w 6 * w 6) + ((33 / 100000 : ℝ) * (w 6 * w 7) + (7 / 20000 : ℝ) * (w 6 * w 8))) + ((131 / 400000 : ℝ) * (w 6 * w 9) + ((1 / 3125 : ℝ) * (w 6 * w 10) + (37 / 100000 : ℝ) * (w 6 * w 11)))))) + (((((277 / 800000 : ℝ) * (w 6 * w 12) + (79 / 800000 : ℝ) * (w 7 * w 7)) + ((7 / 16000 : ℝ) * (w 7 * w 8) + ((19 / 40000 : ℝ) * (w 7 * w 9) + (87 / 400000 : ℝ) * (w 7 * w 10)))) + (((39 / 80000 : ℝ) * (w 7 * w 11) + ((11 / 32000 : ℝ) * (w 7 * w 12) + (111 / 800000 : ℝ) * (w 8 * w 8))) + ((47 / 200000 : ℝ) * (w 8 * w 9) + ((171 / 400000 : ℝ) * (w 8 * w 10) + (107 / 400000 : ℝ) * (w 8 * w 11))))) + ((((11 / 32000 : ℝ) * (w 8 * w 12) + (77 / 800000 : ℝ) * (w 9 * w 9)) + ((17 / 40000 : ℝ) * (w 9 * w 10) + ((49 / 200000 : ℝ) * (w 9 * w 11) + (297 / 800000 : ℝ) * (w 9 * w 12)))) + (((19 / 160000 : ℝ) * (w 10 * w 10) + ((7 / 16000 : ℝ) * (w 10 * w 11) + (283 / 800000 : ℝ) * (w 10 * w 12))) + ((19 / 160000 : ℝ) * (w 11 * w 11) + ((11 / 32000 : ℝ) * (w 11 * w 12) + (33 / 200000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h19)) (mul_nonneg (by norm_num) (mul_nonneg h0 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h27)) (mul_nonneg (by norm_num) (mul_nonneg h0 h36))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h40)) (mul_nonneg (by norm_num) (mul_nonneg h2 h14))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h22)) (mul_nonneg (by norm_num) (mul_nonneg h2 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h34)) (mul_nonneg (by norm_num) (mul_nonneg h2 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (mul_nonneg (by norm_num) (mul_nonneg h4 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h13)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h18)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h32)) (mul_nonneg (by norm_num) (mul_nonneg h5 h34))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h38)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h40)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h19)) (mul_nonneg (by norm_num) (mul_nonneg h16 h28)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (mul_nonneg (by norm_num) (mul_nonneg h19 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h26)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h21 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h38)) (mul_nonneg (by norm_num) (mul_nonneg h26 h26)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h31)) (mul_nonneg (by norm_num) (mul_nonneg h27 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h36)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h41)) (mul_nonneg (by norm_num) (mul_nonneg h40 h40))))) (add_nonneg (add_nonneg square0 (add_nonneg square1 (mul_nonneg (by norm_num) (mul_nonneg h0 h0)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (mul_nonneg (by norm_num) (mul_nonneg h0 h3))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (mul_nonneg (by norm_num) (mul_nonneg h1 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut90, take088_0, take088_1, take088_2, take088_3, take088_4, take088_5, take088_6, take088_7] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take088_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take088_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take088_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take088_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take088_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take088_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take088_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take088_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7]
#print axioms cell088
end E128Session82f0.QFull
