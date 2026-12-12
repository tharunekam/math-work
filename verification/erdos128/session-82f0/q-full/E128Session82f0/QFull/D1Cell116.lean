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

def take116_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take116_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take116_2 (w : W) : W := fun i => match i.val with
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

def take116_3 (w : W) : W := fun i => match i.val with
  | 0 => w 0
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
  | _ => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))

def take116_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | 11 => 0
  | _ => w 12

def take116_5 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take116_6 (w : W) : W := fun i => match i.val with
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

def take116_7 (w : W) : W := fun i => match i.val with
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

def take116_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - ((w 0 + (w 2 + w 3)) + (w 8 + (w 10 + w 12)))
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take116_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

theorem cell116 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (_h19 : 0 ≤ f6 w)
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
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ (-(cut107 w)))
    (_h41 : 0 ≤ cut115 w)
    (h42 : 0 ≤ (-(cut116 w)))
    (h43 : 0 ≤ cut118 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi0 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap0 : ∀ i, 0 ≤ take116_0 w i ∧ take116_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take116_0 w) = mass w / 2 := by
    norm_num [mass, take116_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut116 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap1 : ∀ i, 0 ≤ take116_1 w i ∧ take116_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take116_1 w) = mass w / 2 := by
    norm_num [mass, take116_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi2 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap2 : ∀ i, 0 ≤ take116_2 w i ∧ take116_2 w i ≤ w i := by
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
  have mass2 : mass (take116_2 w) = mass w / 2 := by
    norm_num [mass, take116_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi3 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + f2 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap3 : ∀ i, 0 ≤ take116_3 w i ∧ take116_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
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
  have mass3 : mass (take116_3 w) = mass w / 2 := by
    norm_num [mass, take116_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi4 : 0 ≤ w 10 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ cut118 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap4 : ∀ i, 0 ≤ take116_4 w i ∧ take116_4 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass4 : mass (take116_4 w) = mass w / 2 := by
    norm_num [mass, take116_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (cut84 w + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap5 : ∀ i, 0 ≤ take116_5 w i ∧ take116_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take116_5 w) = mass w / 2 := by
    norm_num [mass, take116_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap6 : ∀ i, 0 ≤ take116_6 w i ∧ take116_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take116_6 w) = mass w / 2 := by
    norm_num [mass, take116_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut116 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi7 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap7 : ∀ i, 0 ≤ take116_7 w i ∧ take116_7 w i ≤ w i := by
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
  have mass7 : mass (take116_7 w) = mass w / 2 := by
    norm_num [mass, take116_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 2 + w 3)) + (w 8 + (w 10 + w 12))) := by
    calc
      0 ≤ ((f2 w + (f10 w + f16 w)) + (f19 w + ((-(cut76 w)) + (-(cut107 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi8 : 0 ≤ w 1 - (mass w / 2 - ((w 0 + (w 2 + w 3)) + (w 8 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut118 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap8 : ∀ i, 0 ≤ take116_8 w i ∧ take116_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take116_8 w) = mass w / 2 := by
    norm_num [mass, take116_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi9 : 0 ≤ w 2 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap9 : ∀ i, 0 ≤ take116_9 w i ∧ take116_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take116_9 w) = mass w / 2 := by
    norm_num [mass, take116_9] ; ring
  have square0 : 0 ≤ (17 / 1000000 : ℝ) * (((((5 * (w 0) + ((-7) * (w 1) + 6 * (w 2))) + ((-8) * (w 3) + (6 * (w 4) + (-8) * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + (-2) * (w 8))) + (((-4) * (w 9) + (-2) * (w 10)) + (w 11 + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (443 / 500000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + 3 * (w 2))) + ((-4) * (w 3) + (3 * (w 4) + (-4) * (w 5)))) + ((2 * (w 6) + ((-(w 8)) + (-2) * (w 9))) + ((-(w 10)) + (w 11 + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (361 / 250000 : ℝ) * (((((4 * (w 0) + (5 * (w 1) + 3 * (w 2))) + (w 3 + ((-2) * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + ((-4) * (w 9) + ((-4) * (w 10) + (-4) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (81 / 100000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-8) * (w 3) + (w 4 + (-4) * (w 5)))) + ((2 * (w 6) + ((-(w 7)) + w 8)) + ((5 * (w 9) + w 10) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (1087 / 500000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (w 2 + (3 * (w 4) + w 5))) + ((w 7 + ((-2) * (w 8) + (-4) * (w 9))) + (w 10 + (w 11 + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((9583 / 1000000 : ℝ) * (energy (take116_0 w)) + (125967 / 1000000 : ℝ) * (energy (take116_1 w))) + ((69469 / 1000000 : ℝ) * (energy (take116_2 w)) + ((49209 / 500000 : ℝ) * (energy (take116_3 w)) + (198143 / 1000000 : ℝ) * (energy (take116_4 w))))) + (((31293 / 250000 : ℝ) * (energy (take116_5 w)) + (61259 / 500000 : ℝ) * (energy (take116_6 w))) + ((44491 / 200000 : ℝ) * (energy (take116_7 w)) + ((5851 / 250000 : ℝ) * (energy (take116_8 w)) + (4871 / 1000000 : ℝ) * (energy (take116_9 w)))))) := by
    calc
      0 ≤ ((((((((3577 / 40000 : ℝ) * ((w 0) * (f10 w)) + (185181 / 1000000 : ℝ) * ((w 0) * (f19 w))) + ((16381 / 500000 : ℝ) * ((w 0) * ((-(cut0 w)))) + ((9187 / 125000 : ℝ) * ((w 0) * (cut84 w)) + (2723 / 200000 : ℝ) * ((w 0) * ((-(cut107 w))))))) + (((237617 / 1000000 : ℝ) * ((w 0) * (cut118 w)) + (80679 / 500000 : ℝ) * ((w 2) * (f2 w))) + ((48027 / 250000 : ℝ) * ((w 3) * (f8 w)) + ((88187 / 1000000 : ℝ) * ((w 3) * (cut84 w)) + (71291 / 1000000 : ℝ) * ((w 3) * ((-(cut88 w)))))))) + ((((6311 / 62500 : ℝ) * ((w 3) * ((-(cut107 w)))) + (222 / 3125 : ℝ) * ((w 5) * (f7 w))) + ((30043 / 500000 : ℝ) * ((w 5) * ((-(cut0 w)))) + ((11387 / 1000000 : ℝ) * ((w 5) * ((-(cut45 w)))) + (2193 / 1000000 : ℝ) * ((w 5) * (cut118 w))))) + (((74107 / 1000000 : ℝ) * ((w 6) * (f2 w)) + ((12057 / 125000 : ℝ) * ((f0 w) * (f2 w)) + (39343 / 500000 : ℝ) * ((f0 w) * (f14 w)))) + ((51723 / 1000000 : ℝ) * ((f0 w) * (f20 w)) + ((796 / 15625 : ℝ) * ((f1 w) * (f14 w)) + (3789 / 50000 : ℝ) * ((f1 w) * (f19 w))))))) + (((((114801 / 1000000 : ℝ) * ((f1 w) * (f20 w)) + (272807 / 500000 : ℝ) * ((f2 w) * (f3 w))) + ((353489 / 1000000 : ℝ) * ((f2 w) * (f5 w)) + ((196269 / 500000 : ℝ) * ((f2 w) * (f7 w)) + (141429 / 500000 : ℝ) * ((f2 w) * (f9 w))))) + (((392077 / 1000000 : ℝ) * ((f2 w) * (f10 w)) + (19223 / 250000 : ℝ) * ((f2 w) * (f18 w))) + ((10291 / 250000 : ℝ) * ((f2 w) * ((-(cut88 w)))) + ((16691 / 250000 : ℝ) * ((f2 w) * ((-(cut107 w)))) + (238099 / 1000000 : ℝ) * ((f2 w) * (cut118 w)))))) + ((((31599 / 500000 : ℝ) * ((f3 w) * (f13 w)) + (19947 / 62500 : ℝ) * ((f3 w) * (f19 w))) + ((9021 / 125000 : ℝ) * ((f3 w) * (f20 w)) + ((15611 / 100000 : ℝ) * ((f3 w) * ((-(cut107 w)))) + (27199 / 500000 : ℝ) * ((f4 w) * (f19 w))))) + (((91829 / 1000000 : ℝ) * ((f5 w) * (f13 w)) + ((282929 / 1000000 : ℝ) * ((f5 w) * (f19 w)) + (12739 / 500000 : ℝ) * ((f5 w) * (f20 w)))) + ((1149 / 125000 : ℝ) * ((f5 w) * ((-(cut76 w)))) + ((57473 / 500000 : ℝ) * ((f5 w) * (cut84 w)) + (47201 / 100000 : ℝ) * ((f7 w) * (f7 w)))))))) + ((((((497217 / 1000000 : ℝ) * ((f7 w) * (f19 w)) + (99103 / 1000000 : ℝ) * ((f7 w) * (f20 w))) + ((11179 / 100000 : ℝ) * ((f7 w) * ((-(cut107 w)))) + ((59017 / 500000 : ℝ) * ((f7 w) * (cut118 w)) + (30081 / 1000000 : ℝ) * ((f8 w) * (f14 w))))) + (((973 / 31250 : ℝ) * ((f8 w) * (f20 w)) + (20291 / 1000000 : ℝ) * ((f8 w) * ((-(cut85 w))))) + ((58189 / 500000 : ℝ) * ((f9 w) * (f20 w)) + ((35921 / 1000000 : ℝ) * ((f9 w) * ((-(cut88 w)))) + (158069 / 1000000 : ℝ) * ((f9 w) * ((-(cut116 w)))))))) + ((((2539 / 500000 : ℝ) * ((f12 w) * (f19 w)) + (1273 / 15625 : ℝ) * ((f12 w) * ((-(cut88 w))))) + ((8111 / 250000 : ℝ) * ((f13 w) * ((-(cut0 w)))) + ((1053 / 500000 : ℝ) * ((f13 w) * ((-(cut45 w)))) + (6643 / 500000 : ℝ) * ((f13 w) * ((-(cut88 w))))))) + (((24601 / 1000000 : ℝ) * ((f14 w) * (f16 w)) + ((52021 / 1000000 : ℝ) * ((f14 w) * ((-(cut88 w)))) + (2343 / 25000 : ℝ) * ((f16 w) * ((-(cut107 w)))))) + ((50921 / 1000000 : ℝ) * ((f16 w) * ((-(cut116 w)))) + ((20701 / 125000 : ℝ) * ((f16 w) * (cut118 w)) + (5461 / 125000 : ℝ) * ((f18 w) * (f19 w))))))) + (((((14413 / 1000000 : ℝ) * ((f18 w) * (f20 w)) + (32809 / 1000000 : ℝ) * ((f19 w) * (f20 w))) + ((21611 / 125000 : ℝ) * ((f19 w) * ((-(cut88 w)))) + ((146227 / 1000000 : ℝ) * ((f19 w) * ((-(cut107 w)))) + (32873 / 500000 : ℝ) * ((f19 w) * ((-(cut116 w))))))) + (((276503 / 1000000 : ℝ) * ((f19 w) * (cut118 w)) + ((309 / 500000 : ℝ) * ((f20 w) * ((-(cut88 w)))) + (58947 / 500000 : ℝ) * ((f20 w) * ((-(cut107 w)))))) + ((51741 / 500000 : ℝ) * (((-(cut88 w))) * (cut118 w)) + ((2299 / 20000 : ℝ) * (((-(cut107 w))) * ((-(cut107 w)))) + (224419 / 500000 : ℝ) * (((-(cut107 w))) * (cut118 w)))))) + ((((39799 / 250000 : ℝ) * ((cut118 w) * (cut118 w)) + (17 / 1000000 : ℝ) * (((((5 * (w 0) + ((-7) * (w 1) + 6 * (w 2))) + ((-8) * (w 3) + (6 * (w 4) + (-8) * (w 5)))) + ((4 * (w 6) + ((-(w 7)) + (-2) * (w 8))) + (((-4) * (w 9) + (-2) * (w 10)) + (w 11 + 6 * (w 12)))))) ^ 2)) + ((443 / 500000 : ℝ) * (((((2 * (w 0) + ((-4) * (w 1) + 3 * (w 2))) + ((-4) * (w 3) + (3 * (w 4) + (-4) * (w 5)))) + ((2 * (w 6) + ((-(w 8)) + (-2) * (w 9))) + ((-(w 10)) + (w 11 + 3 * (w 12)))))) ^ 2) + ((361 / 250000 : ℝ) * (((((4 * (w 0) + (5 * (w 1) + 3 * (w 2))) + (w 3 + ((-2) * (w 4) + 3 * (w 5)))) + ((5 * (w 6) + (4 * (w 7) + (-6) * (w 8))) + ((-4) * (w 9) + ((-4) * (w 10) + (-4) * (w 11)))))) ^ 2) + (81 / 100000 : ℝ) * (((((6 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-8) * (w 3) + (w 4 + (-4) * (w 5)))) + ((2 * (w 6) + ((-(w 7)) + w 8)) + ((5 * (w 9) + w 10) + ((-5) * (w 11) + w 12))))) ^ 2)))) + (((1087 / 500000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + (w 2 + (3 * (w 4) + w 5))) + ((w 7 + ((-2) * (w 8) + (-4) * (w 9))) + (w 10 + (w 11 + 2 * (w 12)))))) ^ 2) + ((6561 / 64000000 : ℝ) * (w 0 * w 0) + (5321 / 32000000 : ℝ) * (w 0 * w 1))) + ((6053 / 32000000 : ℝ) * (w 0 * w 2) + ((3813 / 32000000 : ℝ) * (w 0 * w 3) + (5153 / 32000000 : ℝ) * (w 0 * w 4)))))))) + (((((((4697 / 32000000 : ℝ) * (w 0 * w 5) + (6017 / 32000000 : ℝ) * (w 0 * w 6)) + ((5393 / 32000000 : ℝ) * (w 0 * w 7) + ((4821 / 32000000 : ℝ) * (w 0 * w 8) + (5717 / 32000000 : ℝ) * (w 0 * w 9)))) + (((5001 / 32000000 : ℝ) * (w 0 * w 10) + (3921 / 32000000 : ℝ) * (w 0 * w 11)) + ((1081 / 6400000 : ℝ) * (w 0 * w 12) + ((1149 / 12800000 : ℝ) * (w 1 * w 1) + (5421 / 32000000 : ℝ) * (w 1 * w 2))))) + ((((5709 / 32000000 : ℝ) * (w 1 * w 3) + (5001 / 32000000 : ℝ) * (w 1 * w 4)) + ((5761 / 32000000 : ℝ) * (w 1 * w 5) + ((1141 / 6400000 : ℝ) * (w 1 * w 6) + (5849 / 32000000 : ℝ) * (w 1 * w 7)))) + (((4381 / 32000000 : ℝ) * (w 1 * w 8) + ((857 / 6400000 : ℝ) * (w 1 * w 9) + (4689 / 32000000 : ℝ) * (w 1 * w 10))) + ((1029 / 6400000 : ℝ) * (w 1 * w 11) + ((5221 / 32000000 : ℝ) * (w 1 * w 12) + (5673 / 64000000 : ℝ) * (w 2 * w 2)))))) + (((((4553 / 32000000 : ℝ) * (w 2 * w 3) + (41 / 256000 : ℝ) * (w 2 * w 4)) + ((5053 / 32000000 : ℝ) * (w 2 * w 5) + ((5733 / 32000000 : ℝ) * (w 2 * w 6) + (1073 / 6400000 : ℝ) * (w 2 * w 7)))) + (((193 / 1280000 : ℝ) * (w 2 * w 8) + ((5369 / 32000000 : ℝ) * (w 2 * w 9) + (1001 / 6400000 : ℝ) * (w 2 * w 10))) + ((4437 / 32000000 : ℝ) * (w 2 * w 11) + ((5281 / 32000000 : ℝ) * (w 2 * w 12) + (7081 / 64000000 : ℝ) * (w 3 * w 3))))) + ((((4901 / 32000000 : ℝ) * (w 3 * w 4) + (437849 / 6400000 : ℝ) * (w 3 * w 5)) + ((4837 / 32000000 : ℝ) * (w 3 * w 6) + ((5621 / 32000000 : ℝ) * (w 3 * w 7) + (4793 / 32000000 : ℝ) * (w 3 * w 8)))) + (((3929 / 32000000 : ℝ) * (w 3 * w 9) + ((4877 / 32000000 : ℝ) * (w 3 * w 10) + (6357 / 32000000 : ℝ) * (w 3 * w 11))) + ((4961 / 32000000 : ℝ) * (w 3 * w 12) + ((5281 / 64000000 : ℝ) * (w 4 * w 4) + (4953 / 32000000 : ℝ) * (w 4 * w 5))))))) + ((((((5057 / 32000000 : ℝ) * (w 4 * w 6) + (989 / 6400000 : ℝ) * (w 4 * w 7)) + ((5557 / 32000000 : ℝ) * (w 4 * w 8) + ((5621 / 32000000 : ℝ) * (w 4 * w 9) + (1077 / 6400000 : ℝ) * (w 4 * w 10)))) + (((5169 / 32000000 : ℝ) * (w 4 * w 11) + (5181 / 32000000 : ℝ) * (w 4 * w 12)) + ((5969 / 64000000 : ℝ) * (w 5 * w 5) + ((5369 / 32000000 : ℝ) * (w 5 * w 6) + (5673 / 32000000 : ℝ) * (w 5 * w 7))))) + ((((4653 / 32000000 : ℝ) * (w 5 * w 8) + (4333 / 32000000 : ℝ) * (w 5 * w 9)) + ((4801 / 32000000 : ℝ) * (w 5 * w 10) + ((5481 / 32000000 : ℝ) * (w 5 * w 11) + (1009 / 6400000 : ℝ) * (w 5 * w 12)))) + (((1197 / 12800000 : ℝ) * (w 6 * w 6) + ((5617 / 32000000 : ℝ) * (w 6 * w 7) + (4501 / 32000000 : ℝ) * (w 6 * w 8))) + ((5013 / 32000000 : ℝ) * (w 6 * w 9) + ((4777 / 32000000 : ℝ) * (w 6 * w 10) + (4337 / 32000000 : ℝ) * (w 6 * w 11)))))) + (((((1049 / 6400000 : ℝ) * (w 6 * w 12) + (5633 / 64000000 : ℝ) * (w 7 * w 7)) + ((4613 / 32000000 : ℝ) * (w 7 * w 8) + ((4741 / 32000000 : ℝ) * (w 7 * w 9) + (4761 / 32000000 : ℝ) * (w 7 * w 10)))) + (((4897 / 32000000 : ℝ) * (w 7 * w 11) + ((5069 / 32000000 : ℝ) * (w 7 * w 12) + (6089 / 64000000 : ℝ) * (w 8 * w 8))) + ((1173 / 6400000 : ℝ) * (w 8 * w 9) + ((5853 / 32000000 : ℝ) * (w 8 * w 10) + (5669 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((1053 / 6400000 : ℝ) * (w 8 * w 12) + (6217 / 64000000 : ℝ) * (w 9 * w 9)) + ((5757 / 32000000 : ℝ) * (w 9 * w 10) + ((4933 / 32000000 : ℝ) * (w 9 * w 11) + (5457 / 32000000 : ℝ) * (w 9 * w 12)))) + (((5617 / 64000000 : ℝ) * (w 10 * w 10) + ((5433 / 32000000 : ℝ) * (w 10 * w 11) + (5189 / 32000000 : ℝ) * (w 10 * w 12))) + ((6273 / 64000000 : ℝ) * (w 11 * w 11) + ((1001 / 6400000 : ℝ) * (w 11 * w 12) + (5209 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (mul_nonneg (by norm_num) (mul_nonneg h0 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h37)) (mul_nonneg (by norm_num) (mul_nonneg h0 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h43)) (mul_nonneg (by norm_num) (mul_nonneg h2 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h37)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h40)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h5 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h26)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h40)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h36)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h43)) (mul_nonneg (by norm_num) (mul_nonneg h21 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h39)) (mul_nonneg (by norm_num) (mul_nonneg h22 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h32)) (mul_nonneg (by norm_num) (mul_nonneg h25 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h35)) (mul_nonneg (by norm_num) (mul_nonneg h26 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h39)) (mul_nonneg (by norm_num) (mul_nonneg h29 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h43)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (mul_nonneg (by norm_num) (mul_nonneg h40 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h43)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (mul_nonneg (by norm_num) (mul_nonneg h0 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (mul_nonneg (by norm_num) (mul_nonneg h0 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (mul_nonneg (by norm_num) (mul_nonneg h1 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118, take116_0, take116_1, take116_2, take116_3, take116_4, take116_5, take116_6, take116_7, take116_8, take116_9] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take116_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take116_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take116_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take116_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take116_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take116_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take116_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take116_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take116_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take116_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9]
#print axioms cell116
end E128Session82f0.QFull
