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

def take101_0 (w : W) : W := fun i => match i.val with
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

def take101_1 (w : W) : W := fun i => match i.val with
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

def take101_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => mass w / 2 - ((w 6 + w 7) + (w 9 + w 11))
  | 5 => 0
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take101_3 (w : W) : W := fun i => match i.val with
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

def take101_4 (w : W) : W := fun i => match i.val with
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

def take101_5 (w : W) : W := fun i => match i.val with
  | 0 => mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))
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
  | _ => 0

def take101_6 (w : W) : W := fun i => match i.val with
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

def take101_7 (w : W) : W := fun i => match i.val with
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

def take101_8 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take101_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => w 2
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take101_10 (w : W) : W := fun i => match i.val with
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

theorem cell101 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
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
    (_h24 : 0 ≤ f11 w)
    (_h25 : 0 ≤ f12 w)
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
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ (-(cut101 w)))
    (h44 : 0 ≤ (-(cut102 w)))
    (_h45 : 0 ≤ cut103 w)
    (h46 : 0 ≤ cut104 w)
    (h47 : 0 ≤ cut105 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap0 : ∀ i, 0 ≤ take101_0 w i ∧ take101_0 w i ≤ w i := by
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
  have mass0 : mass (take101_0 w) = mass w / 2 := by
    norm_num [mass, take101_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap1 : ∀ i, 0 ≤ take101_1 w i ∧ take101_1 w i ≤ w i := by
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
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take101_1 w) = mass w / 2 := by
    norm_num [mass, take101_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 6 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + (f19 w + w 5))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi2 : 0 ≤ w 4 - (mass w / 2 - ((w 6 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap2 : ∀ i, 0 ≤ take101_2 w i ∧ take101_2 w i ≤ w i := by
    intro i
    fin_cases i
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
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take101_2 w) = mass w / 2 := by
    norm_num [mass, take101_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap3 : ∀ i, 0 ≤ take101_3 w i ∧ take101_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take101_3 w) = mass w / 2 := by
    norm_num [mass, take101_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut104 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap4 : ∀ i, 0 ≤ take101_4 w i ∧ take101_4 w i ≤ w i := by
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
  have mass4 : mass (take101_4 w) = mass w / 2 := by
    norm_num [mass, take101_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (cut105 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap5 : ∀ i, 0 ≤ take101_5 w i ∧ take101_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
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
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take101_5 w) = mass w / 2 := by
    norm_num [mass, take101_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ (cut105 w + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap6 : ∀ i, 0 ≤ take101_6 w i ∧ take101_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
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
  have mass6 : mass (take101_6 w) = mass w / 2 := by
    norm_num [mass, take101_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi7 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut104 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap7 : ∀ i, 0 ≤ take101_7 w i ∧ take101_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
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
  have mass7 : mass (take101_7 w) = mass w / 2 := by
    norm_num [mass, take101_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut102 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi8 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut104 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap8 : ∀ i, 0 ≤ take101_8 w i ∧ take101_8 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take101_8 w) = mass w / 2 := by
    norm_num [mass, take101_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut103 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap9 : ∀ i, 0 ≤ take101_9 w i ∧ take101_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take101_9 w) = mass w / 2 := by
    norm_num [mass, take101_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have hi10 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f18 w + ((-(cut89 w)) + (-(cut92 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105] ; ring
  have cap10 : ∀ i, 0 ≤ take101_10 w i ∧ take101_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take101_10 w) = mass w / 2 := by
    norm_num [mass, take101_10] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((83 / 5000 : ℝ) * (energy (take101_0 w)) + (797 / 10000 : ℝ) * (energy (take101_1 w))) + ((17 / 1000 : ℝ) * (energy (take101_2 w)) + ((19 / 5000 : ℝ) * (energy (take101_3 w)) + (699 / 10000 : ℝ) * (energy (take101_4 w))))) + (((199 / 1000 : ℝ) * (energy (take101_5 w)) + ((1373 / 10000 : ℝ) * (energy (take101_6 w)) + (141 / 2500 : ℝ) * (energy (take101_7 w)))) + ((327 / 2500 : ℝ) * (energy (take101_8 w)) + ((27 / 1000 : ℝ) * (energy (take101_9 w)) + (21 / 80 : ℝ) * (energy (take101_10 w)))))) := by
    calc
      0 ≤ ((((((((47 / 625 : ℝ) * ((w 2) * (f1 w)) + (2107 / 10000 : ℝ) * ((w 2) * (cut105 w))) + ((1133 / 10000 : ℝ) * ((w 5) * (f13 w)) + ((351 / 2500 : ℝ) * ((w 5) * (f14 w)) + (158 / 625 : ℝ) * ((w 5) * (f15 w))))) + (((1701 / 10000 : ℝ) * ((w 5) * (f18 w)) + (3 / 250 : ℝ) * ((w 5) * (f19 w))) + ((443 / 1250 : ℝ) * ((w 5) * ((-(cut91 w)))) + ((109 / 5000 : ℝ) * ((w 5) * ((-(cut92 w)))) + (121 / 2500 : ℝ) * ((w 5) * ((-(cut102 w)))))))) + ((((2387 / 10000 : ℝ) * ((w 5) * (cut105 w)) + (6 / 125 : ℝ) * ((w 8) * (f2 w))) + ((329 / 2500 : ℝ) * ((f1 w) * (f7 w)) + ((13 / 50 : ℝ) * ((f1 w) * (f20 w)) + (349 / 1000 : ℝ) * ((f2 w) * (f2 w))))) + (((931 / 10000 : ℝ) * ((f2 w) * (f5 w)) + (1501 / 5000 : ℝ) * ((f2 w) * (f8 w))) + ((3411 / 10000 : ℝ) * ((f2 w) * (f10 w)) + ((58 / 125 : ℝ) * ((f2 w) * (f16 w)) + (2389 / 10000 : ℝ) * ((f2 w) * (f19 w))))))) + (((((521 / 5000 : ℝ) * ((f2 w) * (f20 w)) + (3 / 500 : ℝ) * ((f2 w) * ((-(cut0 w))))) + ((349 / 1250 : ℝ) * ((f2 w) * (cut84 w)) + ((1289 / 10000 : ℝ) * ((f2 w) * ((-(cut89 w)))) + (267 / 5000 : ℝ) * ((f2 w) * ((-(cut101 w))))))) + (((47 / 10000 : ℝ) * ((f3 w) * (cut84 w)) + (1373 / 10000 : ℝ) * ((f4 w) * (f19 w))) + ((81 / 1250 : ℝ) * ((f5 w) * (f6 w)) + ((341 / 1250 : ℝ) * ((f5 w) * (f20 w)) + (1199 / 10000 : ℝ) * ((f6 w) * (f6 w)))))) + ((((213 / 10000 : ℝ) * ((f6 w) * (f13 w)) + (237 / 10000 : ℝ) * ((f6 w) * (f14 w))) + ((291 / 5000 : ℝ) * ((f6 w) * (f15 w)) + ((407 / 10000 : ℝ) * ((f6 w) * (cut84 w)) + (219 / 10000 : ℝ) * ((f6 w) * ((-(cut92 w))))))) + (((79 / 5000 : ℝ) * ((f6 w) * ((-(cut101 w)))) + ((881 / 10000 : ℝ) * ((f6 w) * ((-(cut102 w)))) + (479 / 10000 : ℝ) * ((f7 w) * (f19 w)))) + ((27 / 5000 : ℝ) * ((f7 w) * (cut88 w)) + ((19 / 1250 : ℝ) * ((f7 w) * (cut105 w)) + (201 / 1250 : ℝ) * ((f8 w) * (f10 w)))))))) + ((((((3 / 80 : ℝ) * ((f8 w) * (f18 w)) + (533 / 5000 : ℝ) * ((f8 w) * (f20 w))) + ((69 / 10000 : ℝ) * ((f8 w) * (cut84 w)) + ((79 / 5000 : ℝ) * ((f8 w) * ((-(cut102 w)))) + (142 / 625 : ℝ) * ((f8 w) * (cut105 w))))) + (((1319 / 5000 : ℝ) * ((f10 w) * (f14 w)) + (139 / 2500 : ℝ) * ((f10 w) * (f15 w))) + ((571 / 2500 : ℝ) * ((f10 w) * (f20 w)) + ((481 / 10000 : ℝ) * ((f10 w) * (cut104 w)) + (307 / 2500 : ℝ) * ((f13 w) * ((-(cut92 w)))))))) + ((((77 / 10000 : ℝ) * ((f13 w) * (cut105 w)) + (179 / 2000 : ℝ) * ((f14 w) * ((-(cut92 w))))) + ((1877 / 10000 : ℝ) * ((f15 w) * (f18 w)) + ((113 / 1250 : ℝ) * ((f15 w) * ((-(cut92 w)))) + (111 / 10000 : ℝ) * ((f15 w) * ((-(cut101 w))))))) + (((79 / 5000 : ℝ) * ((f16 w) * (f16 w)) + ((377 / 5000 : ℝ) * ((f16 w) * (f18 w)) + (961 / 10000 : ℝ) * ((f16 w) * (cut84 w)))) + ((79 / 2500 : ℝ) * ((f17 w) * (cut105 w)) + ((599 / 5000 : ℝ) * ((f18 w) * (cut84 w)) + (233 / 2500 : ℝ) * ((f19 w) * (f20 w))))))) + (((((23 / 250 : ℝ) * ((f19 w) * ((-(cut85 w)))) + (71 / 500 : ℝ) * ((f19 w) * ((-(cut101 w))))) + ((229 / 1250 : ℝ) * ((f20 w) * ((-(cut89 w)))) + ((383 / 2500 : ℝ) * ((f20 w) * ((-(cut92 w)))) + (41 / 2500 : ℝ) * ((f20 w) * (cut104 w))))) + (((39 / 1250 : ℝ) * (((-(cut45 w))) * ((-(cut92 w)))) + (39 / 5000 : ℝ) * (((-(cut76 w))) * ((-(cut92 w))))) + ((107 / 10000 : ℝ) * ((cut84 w) * ((-(cut101 w)))) + ((517 / 5000 : ℝ) * (((-(cut89 w))) * ((-(cut92 w)))) + (4 / 125 : ℝ) * (((-(cut91 w))) * ((-(cut92 w)))))))) + ((((53 / 400 : ℝ) * (((-(cut91 w))) * (cut105 w)) + (129 / 2000 : ℝ) * (((-(cut92 w))) * (cut104 w))) + ((164 / 625 : ℝ) * ((cut105 w) * (cut105 w)) + ((1 / 10000 : ℝ) * (w 0 * w 0) + (3 / 16000 : ℝ) * (w 0 * w 1)))) + (((3 / 20000 : ℝ) * (w 0 * w 2) + ((21 / 80000 : ℝ) * (w 0 * w 3) + (3 / 16000 : ℝ) * (w 0 * w 4))) + ((13 / 40000 : ℝ) * (w 0 * w 5) + ((3 / 10000 : ℝ) * (w 0 * w 6) + (7 / 40000 : ℝ) * (w 0 * w 7)))))))) + (((((((17 / 80000 : ℝ) * (w 0 * w 8) + (3 / 80000 : ℝ) * (w 0 * w 9)) + ((17 / 80000 : ℝ) * (w 0 * w 10) + ((3 / 10000 : ℝ) * (w 0 * w 11) + (3 / 20000 : ℝ) * (w 0 * w 12)))) + (((7 / 80000 : ℝ) * (w 1 * w 1) + (19 / 80000 : ℝ) * (w 1 * w 2)) + ((7 / 20000 : ℝ) * (w 1 * w 3) + ((11 / 40000 : ℝ) * (w 1 * w 4) + (1 / 3200 : ℝ) * (w 1 * w 5))))) + ((((23 / 80000 : ℝ) * (w 1 * w 6) + (13 / 80000 : ℝ) * (w 1 * w 7)) + ((1 / 5000 : ℝ) * (w 1 * w 8) + ((1 / 40000 : ℝ) * (w 1 * w 9) + (1 / 5000 : ℝ) * (w 1 * w 10)))) + (((3 / 16000 : ℝ) * (w 1 * w 11) + (27 / 80000 : ℝ) * (w 1 * w 12)) + ((1 / 20000 : ℝ) * (w 2 * w 2) + ((9 / 80000 : ℝ) * (w 2 * w 3) + (27 / 80000 : ℝ) * (w 2 * w 4)))))) + (((((1727 / 40000 : ℝ) * (w 2 * w 5) + (7 / 20000 : ℝ) * (w 2 * w 6)) + ((9 / 40000 : ℝ) * (w 2 * w 7) + ((21 / 80000 : ℝ) * (w 2 * w 8) + (23 / 80000 : ℝ) * (w 2 * w 9)))) + (((13 / 80000 : ℝ) * (w 2 * w 10) + (1 / 4000 : ℝ) * (w 2 * w 11)) + ((1 / 10000 : ℝ) * (w 2 * w 12) + ((1 / 16000 : ℝ) * (w 3 * w 3) + (7 / 20000 : ℝ) * (w 3 * w 4))))) + ((((3 / 16000 : ℝ) * (w 3 * w 5) + (21 / 80000 : ℝ) * (w 3 * w 6)) + ((11 / 80000 : ℝ) * (w 3 * w 7) + ((11 / 40000 : ℝ) * (w 3 * w 8) + (3 / 10000 : ℝ) * (w 3 * w 9)))) + (((3 / 40000 : ℝ) * (w 3 * w 10) + ((21 / 80000 : ℝ) * (w 3 * w 11) + (9 / 80000 : ℝ) * (w 3 * w 12))) + ((3 / 16000 : ℝ) * (w 4 * w 4) + ((9 / 80000 : ℝ) * (w 4 * w 5) + (7 / 80000 : ℝ) * (w 4 * w 6))))))) + ((((((21 / 80000 : ℝ) * (w 4 * w 7) + (1 / 10000 : ℝ) * (w 4 * w 8)) + ((17 / 40000 : ℝ) * (w 4 * w 9) + ((1 / 10000 : ℝ) * (w 4 * w 10) + (7 / 80000 : ℝ) * (w 4 * w 11)))) + (((11 / 80000 : ℝ) * (w 4 * w 12) + (1 / 8000 : ℝ) * (w 5 * w 5)) + ((1 / 8000 : ℝ) * (w 5 * w 6) + ((1 / 5000 : ℝ) * (w 5 * w 7) + (19 / 80000 : ℝ) * (w 5 * w 8))))) + ((((21 / 80000 : ℝ) * (w 5 * w 9) + (19 / 80000 : ℝ) * (w 5 * w 10)) + ((1 / 40000 : ℝ) * (w 5 * w 11) + ((3 / 8000 : ℝ) * (w 5 * w 12) + (1 / 10000 : ℝ) * (w 6 * w 6)))) + (((7 / 40000 : ℝ) * (w 6 * w 7) + ((17 / 80000 : ℝ) * (w 6 * w 8) + (19 / 80000 : ℝ) * (w 6 * w 9))) + ((17 / 80000 : ℝ) * (w 6 * w 10) + ((1 / 5000 : ℝ) * (w 6 * w 11) + (7 / 20000 : ℝ) * (w 6 * w 12)))))) + (((((7 / 40000 : ℝ) * (w 7 * w 7) + (3 / 16000 : ℝ) * (w 7 * w 8)) + ((1 / 3200 : ℝ) * (w 7 * w 9) + ((31 / 80000 : ℝ) * (w 7 * w 10) + (7 / 40000 : ℝ) * (w 7 * w 11)))) + (((13 / 40000 : ℝ) * (w 7 * w 12) + (9 / 80000 : ℝ) * (w 8 * w 8)) + ((1 / 4000 : ℝ) * (w 8 * w 9) + ((9 / 40000 : ℝ) * (w 8 * w 10) + (1 / 3200 : ℝ) * (w 8 * w 11))))) + ((((13 / 80000 : ℝ) * (w 8 * w 12) + (3 / 80000 : ℝ) * (w 9 * w 9)) + ((7 / 20000 : ℝ) * (w 9 * w 10) + ((19 / 80000 : ℝ) * (w 9 * w 11) + (3 / 16000 : ℝ) * (w 9 * w 12)))) + (((9 / 80000 : ℝ) * (w 10 * w 10) + ((17 / 80000 : ℝ) * (w 10 * w 11) + (1 / 16000 : ℝ) * (w 10 * w 12))) + ((1 / 10000 : ℝ) * (w 11 * w 11) + ((1 / 4000 : ℝ) * (w 11 * w 12) + (1 / 20000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h14)) (mul_nonneg (by norm_num) (mul_nonneg h2 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h26)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h28))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h31)) (mul_nonneg (by norm_num) (mul_nonneg h5 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h42)) (mul_nonneg (by norm_num) (mul_nonneg h5 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h47)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h20)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h37)) (mul_nonneg (by norm_num) (mul_nonneg h17 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h26)) (mul_nonneg (by norm_num) (mul_nonneg h19 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h44)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h47)) (mul_nonneg (by norm_num) (mul_nonneg h21 h23)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h31)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h44)) (mul_nonneg (by norm_num) (mul_nonneg h21 h47))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h27)) (mul_nonneg (by norm_num) (mul_nonneg h23 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h46)) (mul_nonneg (by norm_num) (mul_nonneg h26 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h47)) (mul_nonneg (by norm_num) (mul_nonneg h27 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h28 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h31)) (mul_nonneg (by norm_num) (mul_nonneg h29 h37)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (mul_nonneg (by norm_num) (mul_nonneg h32 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h42)) (mul_nonneg (by norm_num) (mul_nonneg h33 h46))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h42)) (mul_nonneg (by norm_num) (mul_nonneg h36 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h42)) (mul_nonneg (by norm_num) (mul_nonneg h41 h42)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h47)) (mul_nonneg (by norm_num) (mul_nonneg h42 h46))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h47 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, take101_0, take101_1, take101_2, take101_3, take101_4, take101_5, take101_6, take101_7, take101_8, take101_9, take101_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take101_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take101_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take101_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take101_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take101_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take101_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take101_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take101_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take101_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take101_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take101_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell101
end E128Session82f0.QFull
