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

def take117_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take117_1 (w : W) : W := fun i => match i.val with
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

def take117_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take117_3 (w : W) : W := fun i => match i.val with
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

def take117_4 (w : W) : W := fun i => match i.val with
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

def take117_5 (w : W) : W := fun i => match i.val with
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

def take117_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take117_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))
  | 10 => w 10
  | 11 => w 11
  | _ => 0

def take117_8 (w : W) : W := fun i => match i.val with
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

def take117_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take117_10 (w : W) : W := fun i => match i.val with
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

def take117_11 (w : W) : W := fun i => match i.val with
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

def take117_12 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take117_13 (w : W) : W := fun i => match i.val with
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
  | 10 => w 10
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | _ => w 12

def take117_14 (w : W) : W := fun i => match i.val with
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

theorem cell117 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ (-(cut0 w)))
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ (-(cut107 w)))
    (_h41 : 0 ≤ cut115 w)
    (h42 : 0 ≤ (-(cut116 w)))
    (h43 : 0 ≤ (-(cut118 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ (-(cut118 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap0 : ∀ i, 0 ≤ take117_0 w i ∧ take117_0 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take117_0 w) = mass w / 2 := by
    norm_num [mass, take117_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi1 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap1 : ∀ i, 0 ≤ take117_1 w i ∧ take117_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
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
  have mass1 : mass (take117_1 w) = mass w / 2 := by
    norm_num [mass, take117_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut118 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap2 : ∀ i, 0 ≤ take117_2 w i ∧ take117_2 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take117_2 w) = mass w / 2 := by
    norm_num [mass, take117_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut116 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap3 : ∀ i, 0 ≤ take117_3 w i ∧ take117_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take117_3 w) = mass w / 2 := by
    norm_num [mass, take117_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap4 : ∀ i, 0 ≤ take117_4 w i ∧ take117_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take117_4 w) = mass w / 2 := by
    norm_num [mass, take117_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap5 : ∀ i, 0 ≤ take117_5 w i ∧ take117_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take117_5 w) = mass w / 2 := by
    norm_num [mass, take117_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (cut84 w + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap6 : ∀ i, 0 ≤ take117_6 w i ∧ take117_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass6 : mass (take117_6 w) = mass w / 2 := by
    norm_num [mass, take117_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi7 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap7 : ∀ i, 0 ≤ take117_7 w i ∧ take117_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass7 : mass (take117_7 w) = mass w / 2 := by
    norm_num [mass, take117_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi8 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + f2 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap8 : ∀ i, 0 ≤ take117_8 w i ∧ take117_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
  have mass8 : mass (take117_8 w) = mass w / 2 := by
    norm_num [mass, take117_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi9 : 0 ≤ w 9 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap9 : ∀ i, 0 ≤ take117_9 w i ∧ take117_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take117_9 w) = mass w / 2 := by
    norm_num [mass, take117_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap10 : ∀ i, 0 ≤ take117_10 w i ∧ take117_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take117_10 w) = mass w / 2 := by
    norm_num [mass, take117_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut116 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi11 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap11 : ∀ i, 0 ≤ take117_11 w i ∧ take117_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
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
  have mass11 : mass (take117_11 w) = mass w / 2 := by
    norm_num [mass, take117_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut118 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi12 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap12 : ∀ i, 0 ≤ take117_12 w i ∧ take117_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take117_12 w) = mass w / 2 := by
    norm_num [mass, take117_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut118 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi13 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + (f19 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap13 : ∀ i, 0 ≤ take117_13 w i ∧ take117_13 w i ≤ w i := by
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take117_13 w) = mass w / 2 := by
    norm_num [mass, take117_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have hi14 : 0 ≤ w 2 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118] ; ring
  have cap14 : ∀ i, 0 ≤ take117_14 w i ∧ take117_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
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
  have mass14 : mass (take117_14 w) = mass w / 2 := by
    norm_num [mass, take117_14] ; ring
  have square0 : 0 ≤ (2081 / 20000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + ((-4) * (w 3) + (4 * (w 4) + 2 * (w 6)))) + (((-3) * (w 7) + (3 * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1591 / 1250000 : ℝ) * (((((4 * (w 0) + ((-(w 2)) + (-2) * (w 3))) + (4 * (w 4) + (3 * (w 5) + 3 * (w 6)))) + (((-(w 7)) + ((-6) * (w 8) + w 9)) + (w 10 + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (7761 / 100000000 : ℝ) * (((((w 0 + (-4) * (w 1)) + ((-(w 2)) + (w 3 + 2 * (w 4)))) + (((-(w 5)) + ((-2) * (w 7) + 6 * (w 8))) + ((-4) * (w 10) + (2 * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (10773 / 20000000 : ℝ) * (((((4 * (w 0) + (-2) * (w 3)) + (w 4 + (-(w 5)))) + ((w 6 + w 7) + ((-(w 8)) + ((-(w 10)) + (-(w 11))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (18659 / 20000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + 6 * (w 2))) + (5 * (w 3) + (2 * (w 4) + w 5))) + ((w 6 + ((-3) * (w 7) + (-(w 8)))) + ((-6) * (w 9) + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (145357 / 100000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (4 * (w 2) + (3 * (w 3) + 2 * (w 4)))) + ((w 5 + ((-3) * (w 7) + (-(w 8)))) + ((-5) * (w 9) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (32709 / 100000000 : ℝ) * (((((w 0 + (-(w 2))) + ((-2) * (w 3) + w 4)) + (((-3) * (w 7) + 2 * (w 8)) + (4 * (w 9) + ((-3) * (w 10) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (5857 / 50000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-4) * (w 5)))) + (((-2) * (w 6) + ((-(w 7)) + 2 * (w 9))) + (3 * (w 10) + ((-2) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (3977 / 20000000 : ℝ) * (((((3 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + ((-4) * (w 3) + (-3) * (w 5)))) + (((-(w 6)) + (2 * (w 7) + 6 * (w 8))) + ((-(w 10)) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (46067 / 50000000 : ℝ) * (((((w 0 + ((-(w 1)) + w 2)) + ((-3) * (w 3) + ((-2) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (2 * (w 7) + 6 * (w 8))) + ((-3) * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (20533 / 10000000 : ℝ) * (((((2 * (w 1) + w 3) + ((-(w 5)) + ((-2) * (w 6) + (-3) * (w 7)))) + ((3 * (w 8) + 2 * (w 9)) + (w 10 + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (2043 / 6250000 : ℝ) * (((((4 * (w 0) + (-5) * (w 1)) + ((-3) * (w 2) + ((-6) * (w 3) + 5 * (w 4)))) + ((5 * (w 6) + (2 * (w 8) + 3 * (w 9))) + ((-6) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (41849 / 50000000 : ℝ) * (((((2 * (w 2) + (-(w 3))) + ((-(w 4)) + (w 6 + 2 * (w 7)))) + (((-2) * (w 8) + (-2) * (w 9)) + (w 10 + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (2349 / 10000000 : ℝ) * (((((2 * (w 1) + (-(w 2))) + (2 * (w 3) + (2 * (w 4) + (-(w 6))))) + (((-4) * (w 7) + (6 * (w 8) + w 9)) + ((-4) * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square14 : 0 ≤ (2319 / 100000000 : ℝ) * (((((3 * (w 1) + (-2) * (w 2)) + (2 * (w 3) + (3 * (w 4) + (-(w 6))))) + (((-5) * (w 7) + (8 * (w 8) + w 9)) + ((-5) * (w 10) + ((-4) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square15 : 0 ≤ (16891 / 12500000 : ℝ) * (((((8 * (w 0) + (w 1 + 2 * (w 2))) + ((-2) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-2) * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (w 10 + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square16 : 0 ≤ (453167 / 100000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + w 3)) + (w 4 + ((-2) * (w 5) + (-(w 6))))) + (((-3) * (w 7) + ((-3) * (w 8) + w 9)) + (w 10 + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square17 : 0 ≤ (1481 / 10000000 : ℝ) * (((((4 * (w 0) + (8 * (w 1) + w 2)) + (2 * (w 3) + (w 4 + (-4) * (w 5)))) + (((-(w 6)) + ((-5) * (w 7) + (-7) * (w 8))) + ((2 * (w 9) + 2 * (w 10)) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square18 : 0 ≤ (5489 / 50000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-5) * (w 2) + ((-2) * (w 3) + 4 * (w 4)))) + (((-2) * (w 5) + ((-8) * (w 7) + 5 * (w 8))) + (7 * (w 9) + ((-8) * (w 10) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square19 : 0 ≤ (72129 / 100000000 : ℝ) * (((((6 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((w 6 + (5 * (w 7) + w 8)) + ((-2) * (w 9) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square20 : 0 ≤ (10191 / 100000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + 2 * (w 7)) + ((-(w 9)) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square21 : 0 ≤ (16353 / 100000000 : ℝ) * (((((w 0 + 5 * (w 2)) + (2 * (w 3) + (6 * (w 5) + 3 * (w 6)))) + ((3 * (w 7) + (-6) * (w 9)) + (2 * (w 10) + ((-8) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square22 : 0 ≤ (75287 / 100000000 : ℝ) * (((((3 * (w 0) + (-(w 2))) + ((-3) * (w 3) + ((-5) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (8 * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + (2 * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square23 : 0 ≤ (46829 / 50000000 : ℝ) * (((((w 0 + (5 * (w 1) + 4 * (w 2))) + (4 * (w 3) + ((-(w 4)) + (-5) * (w 5)))) + (((-5) * (w 6) + ((-5) * (w 7) + 4 * (w 8))) + (((-(w 9)) + 3 * (w 10)) + ((-6) * (w 11) + 5 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square24 : 0 ≤ (3469 / 20000000 : ℝ) * (((((6 * (w 0) + (-5) * (w 1)) + ((-7) * (w 3) + ((-2) * (w 4) + (-5) * (w 5)))) + (((-2) * (w 6) + (3 * (w 8) + 8 * (w 9))) + ((-(w 10)) + (4 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square25 : 0 ≤ (639 / 4000000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + ((-4) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-(w 6)) + w 8) + (4 * (w 9) + (2 * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square26 : 0 ≤ (2387 / 20000000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + (-7) * (w 2))) + (2 * (w 3) + (8 * (w 4) + 7 * (w 5)))) + ((6 * (w 6) + ((-5) * (w 7) + 5 * (w 8))) + ((7 * (w 9) + (-3) * (w 10)) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((2596127 / 100000000 : ℝ) * (energy (take117_0 w)) + ((508953 / 25000000 : ℝ) * (energy (take117_1 w)) + (309763 / 5000000 : ℝ) * (energy (take117_2 w)))) + (((6437101 / 50000000 : ℝ) * (energy (take117_3 w)) + (14804899 / 100000000 : ℝ) * (energy (take117_4 w))) + ((629083 / 20000000 : ℝ) * (energy (take117_5 w)) + (6294769 / 100000000 : ℝ) * (energy (take117_6 w))))) + ((((469173 / 50000000 : ℝ) * (energy (take117_7 w)) + (87587 / 3125000 : ℝ) * (energy (take117_8 w))) + ((241711 / 5000000 : ℝ) * (energy (take117_9 w)) + (1793839 / 20000000 : ℝ) * (energy (take117_10 w)))) + (((6172937 / 50000000 : ℝ) * (energy (take117_11 w)) + (6249459 / 100000000 : ℝ) * (energy (take117_12 w))) + ((6556111 / 100000000 : ℝ) * (energy (take117_13 w)) + (9357527 / 100000000 : ℝ) * (energy (take117_14 w)))))) := by
    calc
      0 ≤ ((((((((482597 / 100000000 : ℝ) * ((w 0) * (f1 w)) + (14478497 / 50000000 : ℝ) * ((w 0) * (f10 w))) + ((651421 / 3125000 : ℝ) * ((w 0) * ((-(cut0 w)))) + ((1393997 / 10000000 : ℝ) * ((w 0) * ((-(cut88 w)))) + (474229 / 25000000 : ℝ) * ((w 0) * ((-(cut107 w))))))) + (((487943 / 50000000 : ℝ) * ((w 0) * ((-(cut118 w)))) + (3385803 / 25000000 : ℝ) * ((w 3) * (f2 w))) + ((9096487 / 100000000 : ℝ) * ((w 3) * (f8 w)) + ((12210631 / 100000000 : ℝ) * ((w 3) * (f10 w)) + (2925437 / 25000000 : ℝ) * ((w 3) * ((-(cut88 w)))))))) + ((((674343 / 100000000 : ℝ) * ((w 3) * ((-(cut107 w)))) + (1274861 / 100000000 : ℝ) * ((w 5) * (f10 w))) + ((316739 / 100000000 : ℝ) * ((w 5) * ((-(cut0 w)))) + ((775081 / 12500000 : ℝ) * ((w 5) * ((-(cut45 w)))) + (22936649 / 50000000 : ℝ) * ((w 8) * (f2 w))))) + (((421333 / 25000000 : ℝ) * ((w 10) * (f5 w)) + (686501 / 100000000 : ℝ) * ((w 10) * (f18 w))) + ((19023003 / 100000000 : ℝ) * ((w 12) * (f2 w)) + ((222117 / 3125000 : ℝ) * ((f1 w) * (f14 w)) + (1355071 / 12500000 : ℝ) * ((f1 w) * (f20 w))))))) + (((((1066137 / 3125000 : ℝ) * ((f2 w) * (f3 w)) + (2799363 / 100000000 : ℝ) * ((f2 w) * (f6 w))) + ((2275243 / 50000000 : ℝ) * ((f2 w) * (f7 w)) + ((16080379 / 100000000 : ℝ) * ((f2 w) * (f10 w)) + (8872989 / 100000000 : ℝ) * ((f2 w) * (f13 w))))) + (((5508291 / 100000000 : ℝ) * ((f2 w) * (f17 w)) + (2661737 / 10000000 : ℝ) * ((f2 w) * (f18 w))) + ((2274763 / 100000000 : ℝ) * ((f2 w) * ((-(cut45 w)))) + ((223663 / 50000000 : ℝ) * ((f2 w) * ((-(cut107 w)))) + (2794157 / 20000000 : ℝ) * ((f2 w) * ((-(cut116 w)))))))) + ((((4284059 / 10000000 : ℝ) * ((f3 w) * (f19 w)) + (642107 / 20000000 : ℝ) * ((f5 w) * (f13 w))) + ((99487 / 3125000 : ℝ) * ((f5 w) * (f19 w)) + ((13859813 / 50000000 : ℝ) * ((f6 w) * (f18 w)) + (2520347 / 25000000 : ℝ) * ((f7 w) * (f19 w))))) + (((4487169 / 100000000 : ℝ) * ((f7 w) * (f20 w)) + ((6922113 / 100000000 : ℝ) * ((f9 w) * (f14 w)) + (1066567 / 50000000 : ℝ) * ((f9 w) * (f20 w)))) + ((16386069 / 100000000 : ℝ) * ((f9 w) * ((-(cut116 w)))) + ((40259 / 100000000 : ℝ) * ((f10 w) * (f20 w)) + (117263 / 5000000 : ℝ) * ((f14 w) * (f16 w)))))))) + ((((((658551 / 100000000 : ℝ) * ((f14 w) * ((-(cut0 w)))) + (18559741 / 50000000 : ℝ) * ((f18 w) * (f19 w))) + ((649241 / 50000000 : ℝ) * ((f18 w) * (cut84 w)) + ((220731 / 10000000 : ℝ) * ((f19 w) * ((-(cut0 w)))) + (5816501 / 100000000 : ℝ) * ((f19 w) * ((-(cut88 w))))))) + (((62799 / 50000000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + (37191 / 100000000 : ℝ) * (((-(cut0 w))) * ((-(cut116 w))))) + ((2081 / 20000000 : ℝ) * (((((3 * (w 0) + 2 * (w 1)) + ((-4) * (w 3) + (4 * (w 4) + 2 * (w 6)))) + (((-3) * (w 7) + (3 * (w 8) + 2 * (w 9))) + ((-3) * (w 10) + ((-6) * (w 11) + (-(w 12))))))) ^ 2) + ((1591 / 1250000 : ℝ) * (((((4 * (w 0) + ((-(w 2)) + (-2) * (w 3))) + (4 * (w 4) + (3 * (w 5) + 3 * (w 6)))) + (((-(w 7)) + ((-6) * (w 8) + w 9)) + (w 10 + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) + (7761 / 100000000 : ℝ) * (((((w 0 + (-4) * (w 1)) + ((-(w 2)) + (w 3 + 2 * (w 4)))) + (((-(w 5)) + ((-2) * (w 7) + 6 * (w 8))) + ((-4) * (w 10) + (2 * (w 11) + (-(w 12))))))) ^ 2))))) + ((((10773 / 20000000 : ℝ) * (((((4 * (w 0) + (-2) * (w 3)) + (w 4 + (-(w 5)))) + ((w 6 + w 7) + ((-(w 8)) + ((-(w 10)) + (-(w 11))))))) ^ 2) + (18659 / 20000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + 6 * (w 2))) + (5 * (w 3) + (2 * (w 4) + w 5))) + ((w 6 + ((-3) * (w 7) + (-(w 8)))) + ((-6) * (w 9) + ((-8) * (w 11) + 8 * (w 12)))))) ^ 2)) + ((145357 / 100000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (4 * (w 2) + (3 * (w 3) + 2 * (w 4)))) + ((w 5 + ((-3) * (w 7) + (-(w 8)))) + ((-5) * (w 9) + ((-6) * (w 11) + 6 * (w 12)))))) ^ 2) + ((32709 / 100000000 : ℝ) * (((((w 0 + (-(w 2))) + ((-2) * (w 3) + w 4)) + (((-3) * (w 7) + 2 * (w 8)) + (4 * (w 9) + ((-3) * (w 10) + (-(w 12))))))) ^ 2) + (5857 / 50000000 : ℝ) * (((((2 * (w 0) + (2 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-2) * (w 4) + (-4) * (w 5)))) + (((-2) * (w 6) + ((-(w 7)) + 2 * (w 9))) + (3 * (w 10) + ((-2) * (w 11) + w 12))))) ^ 2)))) + (((3977 / 20000000 : ℝ) * (((((3 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + ((-4) * (w 3) + (-3) * (w 5)))) + (((-(w 6)) + (2 * (w 7) + 6 * (w 8))) + ((-(w 10)) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) + ((46067 / 50000000 : ℝ) * (((((w 0 + ((-(w 1)) + w 2)) + ((-3) * (w 3) + ((-2) * (w 4) + (-(w 5))))) + ((2 * (w 6) + (2 * (w 7) + 6 * (w 8))) + ((-3) * (w 10) + ((-(w 11)) + (-4) * (w 12)))))) ^ 2) + (20533 / 10000000 : ℝ) * (((((2 * (w 1) + w 3) + ((-(w 5)) + ((-2) * (w 6) + (-3) * (w 7)))) + ((3 * (w 8) + 2 * (w 9)) + (w 10 + ((-3) * (w 11) + w 12))))) ^ 2))) + ((2043 / 6250000 : ℝ) * (((((4 * (w 0) + (-5) * (w 1)) + ((-3) * (w 2) + ((-6) * (w 3) + 5 * (w 4)))) + ((5 * (w 6) + (2 * (w 8) + 3 * (w 9))) + ((-6) * (w 10) + (w 11 + (-3) * (w 12)))))) ^ 2) + ((41849 / 50000000 : ℝ) * (((((2 * (w 2) + (-(w 3))) + ((-(w 4)) + (w 6 + 2 * (w 7)))) + (((-2) * (w 8) + (-2) * (w 9)) + (w 10 + ((-(w 11)) + w 12))))) ^ 2) + (2349 / 10000000 : ℝ) * (((((2 * (w 1) + (-(w 2))) + (2 * (w 3) + (2 * (w 4) + (-(w 6))))) + (((-4) * (w 7) + (6 * (w 8) + w 9)) + ((-4) * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2)))))) + (((((2319 / 100000000 : ℝ) * (((((3 * (w 1) + (-2) * (w 2)) + (2 * (w 3) + (3 * (w 4) + (-(w 6))))) + (((-5) * (w 7) + (8 * (w 8) + w 9)) + ((-5) * (w 10) + ((-4) * (w 11) + (-(w 12))))))) ^ 2) + (16891 / 12500000 : ℝ) * (((((8 * (w 0) + (w 1 + 2 * (w 2))) + ((-2) * (w 3) + (w 4 + (-3) * (w 5)))) + (((-2) * (w 7) + ((-2) * (w 8) + 2 * (w 9))) + (w 10 + ((-5) * (w 11) + 4 * (w 12)))))) ^ 2)) + ((453167 / 100000000 : ℝ) * (((((2 * (w 0) + (4 * (w 1) + w 3)) + (w 4 + ((-2) * (w 5) + (-(w 6))))) + (((-3) * (w 7) + ((-3) * (w 8) + w 9)) + (w 10 + ((-3) * (w 11) + 3 * (w 12)))))) ^ 2) + ((1481 / 10000000 : ℝ) * (((((4 * (w 0) + (8 * (w 1) + w 2)) + (2 * (w 3) + (w 4 + (-4) * (w 5)))) + (((-(w 6)) + ((-5) * (w 7) + (-7) * (w 8))) + ((2 * (w 9) + 2 * (w 10)) + ((-7) * (w 11) + 6 * (w 12)))))) ^ 2) + (5489 / 50000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-5) * (w 2) + ((-2) * (w 3) + 4 * (w 4)))) + (((-2) * (w 5) + ((-8) * (w 7) + 5 * (w 8))) + (7 * (w 9) + ((-8) * (w 10) + (-3) * (w 12)))))) ^ 2)))) + (((72129 / 100000000 : ℝ) * (((((6 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((w 6 + (5 * (w 7) + w 8)) + ((-2) * (w 9) + (2 * (w 11) + (-3) * (w 12)))))) ^ 2) + (10191 / 100000000 : ℝ) * (((((2 * (w 0) + (-(w 1))) + (w 2 + (-(w 3)))) + (((-(w 5)) + 2 * (w 7)) + ((-(w 9)) + (w 11 + (-(w 12))))))) ^ 2)) + ((16353 / 100000000 : ℝ) * (((((w 0 + 5 * (w 2)) + (2 * (w 3) + (6 * (w 5) + 3 * (w 6)))) + ((3 * (w 7) + (-6) * (w 9)) + (2 * (w 10) + ((-8) * (w 11) + 3 * (w 12)))))) ^ 2) + ((75287 / 100000000 : ℝ) * (((((3 * (w 0) + (-(w 2))) + ((-3) * (w 3) + ((-5) * (w 5) + (-2) * (w 6)))) + (((-(w 7)) + (8 * (w 8) + 3 * (w 9))) + ((-4) * (w 10) + (2 * (w 11) + (-5) * (w 12)))))) ^ 2) + (46829 / 50000000 : ℝ) * (((((w 0 + (5 * (w 1) + 4 * (w 2))) + (4 * (w 3) + ((-(w 4)) + (-5) * (w 5)))) + (((-5) * (w 6) + ((-5) * (w 7) + 4 * (w 8))) + (((-(w 9)) + 3 * (w 10)) + ((-6) * (w 11) + 5 * (w 12)))))) ^ 2))))) + ((((3469 / 20000000 : ℝ) * (((((6 * (w 0) + (-5) * (w 1)) + ((-7) * (w 3) + ((-2) * (w 4) + (-5) * (w 5)))) + (((-2) * (w 6) + (3 * (w 8) + 8 * (w 9))) + ((-(w 10)) + (4 * (w 11) + (-2) * (w 12)))))) ^ 2) + (639 / 4000000 : ℝ) * (((((3 * (w 0) + (-2) * (w 1)) + ((-4) * (w 3) + ((-(w 4)) + (-2) * (w 5)))) + (((-(w 6)) + w 8) + (4 * (w 9) + (2 * (w 11) + (-(w 12))))))) ^ 2)) + ((2387 / 20000000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + (-7) * (w 2))) + (2 * (w 3) + (8 * (w 4) + 7 * (w 5)))) + ((6 * (w 6) + ((-5) * (w 7) + 5 * (w 8))) + ((7 * (w 9) + (-3) * (w 10)) + ((-8) * (w 11) + (-2) * (w 12)))))) ^ 2) + ((1221 / 1600000000 : ℝ) * (w 0 * w 0) + (77 / 32000000 : ℝ) * (w 0 * w 1)))) + (((1711 / 800000000 : ℝ) * (w 0 * w 2) + ((1987 / 800000000 : ℝ) * (w 0 * w 3) + (161 / 80000000 : ℝ) * (w 0 * w 4))) + ((1887 / 800000000 : ℝ) * (w 0 * w 5) + ((1701 / 800000000 : ℝ) * (w 0 * w 6) + (1459 / 800000000 : ℝ) * (w 0 * w 7)))))))) + (((((((79 / 50000000 : ℝ) * (w 0 * w 8) + (1111 / 800000000 : ℝ) * (w 0 * w 9)) + ((1773 / 800000000 : ℝ) * (w 0 * w 10) + ((519 / 400000000 : ℝ) * (w 0 * w 11) + (47 / 20000000 : ℝ) * (w 0 * w 12)))) + (((337 / 320000000 : ℝ) * (w 1 * w 1) + (1783 / 800000000 : ℝ) * (w 1 * w 2)) + ((319 / 160000000 : ℝ) * (w 1 * w 3) + ((157 / 80000000 : ℝ) * (w 1 * w 4) + (1047 / 800000000 : ℝ) * (w 1 * w 5))))) + ((((1213 / 800000000 : ℝ) * (w 1 * w 6) + (1083 / 800000000 : ℝ) * (w 1 * w 7)) + ((133 / 50000000 : ℝ) * (w 1 * w 8) + ((1791 / 800000000 : ℝ) * (w 1 * w 9) + (1509 / 800000000 : ℝ) * (w 1 * w 10)))) + (((579 / 400000000 : ℝ) * (w 1 * w 11) + (9 / 4000000 : ℝ) * (w 1 * w 12)) + ((1961 / 1600000000 : ℝ) * (w 2 * w 2) + ((361 / 160000000 : ℝ) * (w 2 * w 3) + (77 / 40000000 : ℝ) * (w 2 * w 4)))))) + (((((1401 / 800000000 : ℝ) * (w 2 * w 5) + (1479 / 800000000 : ℝ) * (w 2 * w 6)) + ((1309 / 800000000 : ℝ) * (w 2 * w 7) + ((169 / 80000000 : ℝ) * (w 2 * w 8) + (1321 / 800000000 : ℝ) * (w 2 * w 9)))) + (((1607 / 800000000 : ℝ) * (w 2 * w 10) + (1 / 800000 : ℝ) * (w 2 * w 11)) + ((981 / 400000000 : ℝ) * (w 2 * w 12) + ((1553 / 1600000000 : ℝ) * (w 3 * w 3) + (189 / 100000000 : ℝ) * (w 3 * w 4))))) + ((((179146773 / 800000000 : ℝ) * (w 3 * w 5) + (247 / 160000000 : ℝ) * (w 3 * w 6)) + ((1241 / 800000000 : ℝ) * (w 3 * w 7) + ((979 / 400000000 : ℝ) * (w 3 * w 8) + (353 / 160000000 : ℝ) * (w 3 * w 9)))) + (((303 / 160000000 : ℝ) * (w 3 * w 10) + ((329 / 200000000 : ℝ) * (w 3 * w 11) + (903 / 400000000 : ℝ) * (w 3 * w 12))) + ((1679 / 1600000000 : ℝ) * (w 4 * w 4) + ((419 / 200000000 : ℝ) * (w 4 * w 5) + (809 / 400000000 : ℝ) * (w 4 * w 6))))))) + ((((((189 / 100000000 : ℝ) * (w 4 * w 7) + (313 / 160000000 : ℝ) * (w 4 * w 8)) + ((399 / 200000000 : ℝ) * (w 4 * w 9) + ((749 / 400000000 : ℝ) * (w 4 * w 10) + (1379 / 800000000 : ℝ) * (w 4 * w 11)))) + (((1581 / 800000000 : ℝ) * (w 4 * w 12) + (1689 / 1600000000 : ℝ) * (w 5 * w 5)) + ((1783 / 800000000 : ℝ) * (w 5 * w 6) + ((1757 / 800000000 : ℝ) * (w 5 * w 7) + (961 / 400000000 : ℝ) * (w 5 * w 8))))) + ((((1761 / 800000000 : ℝ) * (w 5 * w 9) + (1119 / 800000000 : ℝ) * (w 5 * w 10)) + ((57 / 25000000 : ℝ) * (w 5 * w 11) + ((569 / 400000000 : ℝ) * (w 5 * w 12) + (1861 / 1600000000 : ℝ) * (w 6 * w 6)))) + (((1827 / 800000000 : ℝ) * (w 6 * w 7) + ((49 / 25000000 : ℝ) * (w 6 * w 8) + (63 / 32000000 : ℝ) * (w 6 * w 9))) + ((1317 / 800000000 : ℝ) * (w 6 * w 10) + ((171 / 80000000 : ℝ) * (w 6 * w 11) + (159 / 100000000 : ℝ) * (w 6 * w 12)))))) + (((((1937 / 1600000000 : ℝ) * (w 7 * w 7) + (667 / 400000000 : ℝ) * (w 7 * w 8)) + ((1597 / 800000000 : ℝ) * (w 7 * w 9) + ((1331 / 800000000 : ℝ) * (w 7 * w 10) + (543 / 200000000 : ℝ) * (w 7 * w 11)))) + (((567 / 400000000 : ℝ) * (w 7 * w 12) + (1611 / 1600000000 : ℝ) * (w 8 * w 8)) + ((613 / 400000000 : ℝ) * (w 8 * w 9) + ((7 / 3125000 : ℝ) * (w 8 * w 10) + (141 / 160000000 : ℝ) * (w 8 * w 11))))) + ((((1907 / 800000000 : ℝ) * (w 8 * w 12) + (1401 / 1600000000 : ℝ) * (w 9 * w 9)) + ((1743 / 800000000 : ℝ) * (w 9 * w 10) + ((199 / 100000000 : ℝ) * (w 9 * w 11) + (749 / 400000000 : ℝ) * (w 9 * w 12)))) + (((1541 / 1600000000 : ℝ) * (w 10 * w 10) + ((167 / 80000000 : ℝ) * (w 10 * w 11) + (197 / 100000000 : ℝ) * (w 10 * w 12))) + ((2743 / 1600000000 : ℝ) * (w 11 * w 11) + ((1057 / 800000000 : ℝ) * (w 11 * w 12) + (1979 / 1600000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h14)) (mul_nonneg (by norm_num) (mul_nonneg h0 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h43)) (mul_nonneg (by norm_num) (mul_nonneg h3 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h23)) (mul_nonneg (by norm_num) (mul_nonneg h3 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h40)) (mul_nonneg (by norm_num) (mul_nonneg h5 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h35)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h18)) (mul_nonneg (by norm_num) (mul_nonneg h10 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h12 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h26))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h27)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h34)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h34)) (mul_nonneg (by norm_num) (mul_nonneg h32 h39))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (mul_nonneg (by norm_num) (mul_nonneg h34 h42))) (add_nonneg square0 (add_nonneg square1 square2)))) (add_nonneg (add_nonneg (add_nonneg square3 square4) (add_nonneg square5 (add_nonneg square6 square7))) (add_nonneg (add_nonneg square8 (add_nonneg square9 square10)) (add_nonneg square11 (add_nonneg square12 square13))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg square14 square15) (add_nonneg square16 (add_nonneg square17 square18))) (add_nonneg (add_nonneg square19 square20) (add_nonneg square21 (add_nonneg square22 square23)))) (add_nonneg (add_nonneg (add_nonneg square24 square25) (add_nonneg square26 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut118, take117_0, take117_1, take117_2, take117_3, take117_4, take117_5, take117_6, take117_7, take117_8, take117_9, take117_10, take117_11, take117_12, take117_13, take117_14] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take117_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take117_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take117_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take117_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take117_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take117_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take117_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take117_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take117_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take117_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take117_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take117_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take117_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take117_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take117_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14]
#print axioms cell117
end E128Session82f0.QFull
