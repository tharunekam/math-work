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

def take102_0 (w : W) : W := fun i => match i.val with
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

def take102_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 1 + w 3) + (w 9 + w 11))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take102_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => 0
  | 3 => mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take102_3 (w : W) : W := fun i => match i.val with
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

def take102_4 (w : W) : W := fun i => match i.val with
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

def take102_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take102_6 (w : W) : W := fun i => match i.val with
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

def take102_7 (w : W) : W := fun i => match i.val with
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

def take102_8 (w : W) : W := fun i => match i.val with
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

def take102_9 (w : W) : W := fun i => match i.val with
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

def take102_10 (w : W) : W := fun i => match i.val with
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

def take102_11 (w : W) : W := fun i => match i.val with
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

def take102_12 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => w 5
  | 6 => mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take102_13 (w : W) : W := fun i => match i.val with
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

def take102_14 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => w 2
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take102_15 (w : W) : W := fun i => match i.val with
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

def take102_16 (w : W) : W := fun i => match i.val with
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

theorem cell102 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h25 : 0 ≤ f12 w)
    (h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (h28 : 0 ≤ f15 w)
    (h29 : 0 ≤ f16 w)
    (_h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (_h34 : 0 ≤ (-(cut0 w)))
    (_h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ (-(cut101 w)))
    (h44 : 0 ≤ (-(cut102 w)))
    (h45 : 0 ≤ cut103 w)
    (h46 : 0 ≤ cut104 w)
    (h47 : 0 ≤ (-(cut105 w)))
    (h48 : 0 ≤ cut106 w) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi0 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap0 : ∀ i, 0 ≤ take102_0 w i ∧ take102_0 w i ≤ w i := by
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
  have mass0 : mass (take102_0 w) = mass w / 2 := by
    norm_num [mass, take102_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + w 3) + (w 9 + w 11)) := by
    calc
      0 ≤ cut103 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi1 : 0 ≤ w 7 - (mass w / 2 - ((w 1 + w 3) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap1 : ∀ i, 0 ≤ take102_1 w i ∧ take102_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take102_1 w) = mass w / 2 := by
    norm_num [mass, take102_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ (cut88 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi2 : 0 ≤ w 3 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap2 : ∀ i, 0 ≤ take102_2 w i ∧ take102_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take102_2 w) = mass w / 2 := by
    norm_num [mass, take102_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi3 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap3 : ∀ i, 0 ≤ take102_3 w i ∧ take102_3 w i ≤ w i := by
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
  have mass3 : mass (take102_3 w) = mass w / 2 := by
    norm_num [mass, take102_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut104 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi4 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap4 : ∀ i, 0 ≤ take102_4 w i ∧ take102_4 w i ≤ w i := by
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
  have mass4 : mass (take102_4 w) = mass w / 2 := by
    norm_num [mass, take102_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut104 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi5 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut102 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap5 : ∀ i, 0 ≤ take102_5 w i ∧ take102_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take102_5 w) = mass w / 2 := by
    norm_num [mass, take102_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (cut106 w + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap6 : ∀ i, 0 ≤ take102_6 w i ∧ take102_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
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
  have mass6 : mass (take102_6 w) = mass w / 2 := by
    norm_num [mass, take102_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ cut106 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi7 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ ((f1 w + f2 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap7 : ∀ i, 0 ≤ take102_7 w i ∧ take102_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
  have mass7 : mass (take102_7 w) = mass w / 2 := by
    norm_num [mass, take102_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi8 : 0 ≤ w 9 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut106 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap8 : ∀ i, 0 ≤ take102_8 w i ∧ take102_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take102_8 w) = mass w / 2 := by
    norm_num [mass, take102_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ ((f2 w + f10 w) + (f13 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut106 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap9 : ∀ i, 0 ≤ take102_9 w i ∧ take102_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take102_9 w) = mass w / 2 := by
    norm_num [mass, take102_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi10 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap10 : ∀ i, 0 ≤ take102_10 w i ∧ take102_10 w i ≤ w i := by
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
  have mass10 : mass (take102_10 w) = mass w / 2 := by
    norm_num [mass, take102_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut102 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi11 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut104 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap11 : ∀ i, 0 ≤ take102_11 w i ∧ take102_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take102_11 w) = mass w / 2 := by
    norm_num [mass, take102_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut92 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi12 : 0 ≤ w 6 - (mass w / 2 - (((w 0 + w 1) + (w 2 + w 3)) + ((w 5 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ (((3 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f6 w) + f7 w)) + ((f18 w + (1 / 2 : ℝ) * (f20 w)) + ((1 / 2 : ℝ) * (cut104 w) + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap12 : ∀ i, 0 ≤ take102_12 w i ∧ take102_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take102_12 w) = mass w / 2 := by
    norm_num [mass, take102_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ ((-(cut101 w)) + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi13 : 0 ≤ w 3 - (mass w / 2 - ((w 0 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut88 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap13 : ∀ i, 0 ≤ take102_13 w i ∧ take102_13 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo13, sub_nonneg.mp hi13⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass13 : mass (take102_13 w) = mass w / 2 := by
    norm_num [mass, take102_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi14 : 0 ≤ w 1 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + ((1 / 2 : ℝ) * (f6 w) + (1 / 2 : ℝ) * (f8 w))) + (((1 / 2 : ℝ) * (f20 w) + (1 / 2 : ℝ) * ((-(cut92 w)))) + ((1 / 2 : ℝ) * (cut103 w) + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap14 : ∀ i, 0 ≤ take102_14 w i ∧ take102_14 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo14, sub_nonneg.mp hi14⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass14 : mass (take102_14 w) = mass w / 2 := by
    norm_num [mass, take102_14] ; ring
  have lo15 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi15 : 0 ≤ w 7 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut103 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap15 : ∀ i, 0 ≤ take102_15 w i ∧ take102_15 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo15, sub_nonneg.mp hi15⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass15 : mass (take102_15 w) = mass w / 2 := by
    norm_num [mass, take102_15] ; ring
  have lo16 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi16 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (-(cut0 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap16 : ∀ i, 0 ≤ take102_16 w i ∧ take102_16 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo16, sub_nonneg.mp hi16⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass16 : mass (take102_16 w) = mass w / 2 := by
    norm_num [mass, take102_16] ; ring
  have square0 : 0 ≤ (77 / 250000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-3) * (w 3) + ((-2) * (w 5) + (-3) * (w 6)))) + (((-(w 7)) + (4 * (w 8) + 6 * (w 9))) + (6 * (w 10) + (w 11 + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1373 / 500000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-(w 3)) + (2 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (w 7 + (-3) * (w 8))) + ((-(w 9)) + (2 * (w 10) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (459 / 250000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + (w 3 + (3 * (w 4) + (-2) * (w 5)))) + (((-4) * (w 7) + (w 8 + w 9)) + ((-2) * (w 10) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (51 / 8000 : ℝ) * (((((2 * (w 0) + w 1) + (w 3 + (w 4 + (-(w 5))))) + (((-2) * (w 7) + w 8) + ((-(w 10)) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (501 / 1000000 : ℝ) * (((((3 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-5) * (w 3) + (6 * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-3) * (w 9) + (-5) * (w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (4583 / 1000000 : ℝ) * (((((w 0 + (-5) * (w 1)) + ((-3) * (w 2) + ((-2) * (w 3) + 3 * (w 6)))) + ((5 * (w 7) + 4 * (w 8)) + ((-2) * (w 10) + (4 * (w 11) + (-6) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (779 / 1000000 : ℝ) * (((((3 * (w 0) + (w 1 + w 2)) + ((-3) * (w 3) + (w 4 + (-(w 5))))) + (((-2) * (w 6) + ((-3) * (w 7) + 5 * (w 8))) + ((6 * (w 9) + 3 * (w 10)) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (799 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (8 * (w 2) + (3 * (w 3) + (-5) * (w 4)))) + (((-4) * (w 6) + 2 * (w 7)) + (7 * (w 8) + ((-6) * (w 9) + w 11))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - (((((701 / 8000 : ℝ) * (energy (take102_0 w)) + (1009 / 200000 : ℝ) * (energy (take102_1 w))) + ((19949 / 500000 : ℝ) * (energy (take102_2 w)) + (64857 / 1000000 : ℝ) * (energy (take102_3 w)))) + (((57011 / 500000 : ℝ) * (energy (take102_4 w)) + (10149 / 250000 : ℝ) * (energy (take102_5 w))) + ((12523 / 1000000 : ℝ) * (energy (take102_6 w)) + (62343 / 1000000 : ℝ) * (energy (take102_7 w))))) + ((((5473 / 50000 : ℝ) * (energy (take102_8 w)) + (1012 / 15625 : ℝ) * (energy (take102_9 w))) + ((30437 / 1000000 : ℝ) * (energy (take102_10 w)) + (3073 / 20000 : ℝ) * (energy (take102_11 w)))) + (((9021 / 250000 : ℝ) * (energy (take102_12 w)) + (1971 / 31250 : ℝ) * (energy (take102_13 w))) + ((24701 / 1000000 : ℝ) * (energy (take102_14 w)) + ((521 / 100000 : ℝ) * (energy (take102_15 w)) + (85709 / 1000000 : ℝ) * (energy (take102_16 w))))))) := by
    calc
      0 ≤ ((((((((15771 / 500000 : ℝ) * ((w 0) * (f6 w)) + (51559 / 1000000 : ℝ) * ((w 0) * (f10 w))) + ((2557 / 31250 : ℝ) * ((w 0) * ((-(cut92 w)))) + ((403 / 500000 : ℝ) * ((w 0) * (cut106 w)) + (100353 / 1000000 : ℝ) * ((w 1) * (f2 w))))) + (((168 / 15625 : ℝ) * ((w 2) * (f6 w)) + (2993 / 200000 : ℝ) * ((w 2) * (f13 w))) + ((31391 / 1000000 : ℝ) * ((w 2) * (cut88 w)) + ((5489 / 125000 : ℝ) * ((w 2) * (cut104 w)) + (859 / 125000 : ℝ) * ((w 5) * (f3 w)))))) + ((((16429 / 500000 : ℝ) * ((w 5) * (f5 w)) + (3859 / 40000 : ℝ) * ((w 5) * (f10 w))) + ((11761 / 125000 : ℝ) * ((w 5) * (f14 w)) + ((18637 / 500000 : ℝ) * ((w 5) * (f20 w)) + (157263 / 1000000 : ℝ) * ((w 5) * ((-(cut92 w))))))) + (((13549 / 200000 : ℝ) * ((w 5) * ((-(cut101 w)))) + (99159 / 1000000 : ℝ) * ((w 5) * ((-(cut102 w))))) + ((28709 / 1000000 : ℝ) * ((w 5) * (cut106 w)) + ((28363 / 500000 : ℝ) * ((w 10) * ((-(cut92 w)))) + (49869 / 250000 : ℝ) * ((f0 w) * (f2 w))))))) + (((((57733 / 1000000 : ℝ) * ((f1 w) * (f14 w)) + (76807 / 500000 : ℝ) * ((f1 w) * (f20 w))) + ((31041 / 500000 : ℝ) * ((f1 w) * ((-(cut91 w)))) + ((3529 / 15625 : ℝ) * ((f2 w) * (f3 w)) + (28471 / 500000 : ℝ) * ((f2 w) * (f6 w))))) + (((21907 / 500000 : ℝ) * ((f2 w) * (f10 w)) + (51983 / 1000000 : ℝ) * ((f2 w) * (f11 w))) + ((20941 / 200000 : ℝ) * ((f2 w) * (f16 w)) + ((368363 / 1000000 : ℝ) * ((f2 w) * (f18 w)) + (9173 / 250000 : ℝ) * ((f2 w) * (cut84 w)))))) + ((((29501 / 500000 : ℝ) * ((f2 w) * ((-(cut91 w)))) + (16883 / 500000 : ℝ) * ((f2 w) * ((-(cut92 w))))) + ((6817 / 40000 : ℝ) * ((f2 w) * (cut103 w)) + ((11753 / 125000 : ℝ) * ((f2 w) * ((-(cut105 w)))) + (49121 / 200000 : ℝ) * ((f3 w) * (f19 w))))) + (((611 / 31250 : ℝ) * ((f4 w) * (f19 w)) + (921 / 500000 : ℝ) * ((f5 w) * (f6 w))) + ((14413 / 500000 : ℝ) * ((f5 w) * (f8 w)) + ((4653 / 500000 : ℝ) * ((f5 w) * (f10 w)) + (1219 / 40000 : ℝ) * ((f5 w) * (f20 w)))))))) + ((((((6977 / 125000 : ℝ) * ((f5 w) * (cut84 w)) + (251 / 10000 : ℝ) * ((f6 w) * (f6 w))) + ((180539 / 1000000 : ℝ) * ((f6 w) * (f18 w)) + ((16637 / 100000 : ℝ) * ((f7 w) * (f10 w)) + (215659 / 1000000 : ℝ) * ((f7 w) * (f19 w))))) + (((13831 / 250000 : ℝ) * ((f7 w) * (f20 w)) + (2343 / 15625 : ℝ) * ((f7 w) * (cut84 w))) + ((14401 / 250000 : ℝ) * ((f8 w) * (f14 w)) + ((34149 / 1000000 : ℝ) * ((f8 w) * (f20 w)) + (100947 / 1000000 : ℝ) * ((f8 w) * ((-(cut102 w)))))))) + ((((11987 / 500000 : ℝ) * ((f10 w) * (f10 w)) + (1057 / 500000 : ℝ) * ((f10 w) * (f14 w))) + ((14391 / 200000 : ℝ) * ((f10 w) * (f19 w)) + ((45591 / 1000000 : ℝ) * ((f10 w) * (f20 w)) + (391 / 31250 : ℝ) * ((f10 w) * ((-(cut89 w))))))) + (((25559 / 500000 : ℝ) * ((f10 w) * (cut104 w)) + (42069 / 1000000 : ℝ) * ((f14 w) * (f16 w))) + ((9979 / 1000000 : ℝ) * ((f14 w) * ((-(cut92 w)))) + ((131 / 200000 : ℝ) * ((f14 w) * (cut103 w)) + (76367 / 1000000 : ℝ) * ((f15 w) * (f18 w))))))) + (((((31863 / 1000000 : ℝ) * ((f15 w) * ((-(cut92 w)))) + (3803 / 200000 : ℝ) * ((f16 w) * (f19 w))) + ((345079 / 1000000 : ℝ) * ((f18 w) * (f19 w)) + ((5807 / 500000 : ℝ) * ((f18 w) * (f20 w)) + (77 / 250000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-3) * (w 3) + ((-2) * (w 5) + (-3) * (w 6)))) + (((-(w 7)) + (4 * (w 8) + 6 * (w 9))) + (6 * (w 10) + (w 11 + (-(w 12))))))) ^ 2)))) + (((1373 / 500000 : ℝ) * (((((2 * (w 0) + (-3) * (w 1)) + ((-(w 3)) + (2 * (w 4) + (-(w 5))))) + ((3 * (w 6) + (w 7 + (-3) * (w 8))) + ((-(w 9)) + (2 * (w 10) + w 12))))) ^ 2) + (459 / 250000 : ℝ) * (((((4 * (w 0) + 2 * (w 1)) + (w 3 + (3 * (w 4) + (-2) * (w 5)))) + (((-4) * (w 7) + (w 8 + w 9)) + ((-2) * (w 10) + ((-6) * (w 11) + 4 * (w 12)))))) ^ 2)) + ((51 / 8000 : ℝ) * (((((2 * (w 0) + w 1) + (w 3 + (w 4 + (-(w 5))))) + (((-2) * (w 7) + w 8) + ((-(w 10)) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) + ((501 / 1000000 : ℝ) * (((((3 * (w 0) + ((-3) * (w 1) + 2 * (w 2))) + ((-5) * (w 3) + (6 * (w 4) + (-2) * (w 5)))) + ((8 * (w 6) + ((-(w 7)) + (-5) * (w 8))) + (((-3) * (w 9) + (-5) * (w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) + (4583 / 1000000 : ℝ) * (((((w 0 + (-5) * (w 1)) + ((-3) * (w 2) + ((-2) * (w 3) + 3 * (w 6)))) + ((5 * (w 7) + 4 * (w 8)) + ((-2) * (w 10) + (4 * (w 11) + (-6) * (w 12)))))) ^ 2))))) + ((((779 / 1000000 : ℝ) * (((((3 * (w 0) + (w 1 + w 2)) + ((-3) * (w 3) + (w 4 + (-(w 5))))) + (((-2) * (w 6) + ((-3) * (w 7) + 5 * (w 8))) + ((6 * (w 9) + 3 * (w 10)) + ((-(w 11)) + (-3) * (w 12)))))) ^ 2) + (799 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (8 * (w 2) + (3 * (w 3) + (-5) * (w 4)))) + (((-4) * (w 6) + 2 * (w 7)) + (7 * (w 8) + ((-6) * (w 9) + w 11))))) ^ 2)) + ((93 / 1600000 : ℝ) * (w 0 * w 0) + ((509 / 4000000 : ℝ) * (w 0 * w 1) + (1442949 / 8000000 : ℝ) * (w 0 * w 2)))) + (((517 / 4000000 : ℝ) * (w 0 * w 3) + ((17 / 160000 : ℝ) * (w 0 * w 4) + (243 / 2000000 : ℝ) * (w 0 * w 5))) + ((399 / 4000000 : ℝ) * (w 0 * w 6) + ((97 / 800000 : ℝ) * (w 0 * w 7) + (219 / 1600000 : ℝ) * (w 0 * w 8)))))))) + (((((((1001 / 8000000 : ℝ) * (w 0 * w 9) + (1037 / 8000000 : ℝ) * (w 0 * w 10)) + ((963 / 8000000 : ℝ) * (w 0 * w 11) + ((881 / 8000000 : ℝ) * (w 0 * w 12) + (457 / 8000000 : ℝ) * (w 1 * w 1)))) + (((1093 / 8000000 : ℝ) * (w 1 * w 2) + (469 / 4000000 : ℝ) * (w 1 * w 3)) + ((477 / 4000000 : ℝ) * (w 1 * w 4) + ((231 / 2000000 : ℝ) * (w 1 * w 5) + (507 / 4000000 : ℝ) * (w 1 * w 6))))) + ((((101 / 800000 : ℝ) * (w 1 * w 7) + (203 / 1600000 : ℝ) * (w 1 * w 8)) + ((833 / 8000000 : ℝ) * (w 1 * w 9) + ((177 / 1600000 : ℝ) * (w 1 * w 10) + (971 / 8000000 : ℝ) * (w 1 * w 11)))) + (((953 / 8000000 : ℝ) * (w 1 * w 12) + (177 / 2000000 : ℝ) * (w 2 * w 2)) + ((1157 / 8000000 : ℝ) * (w 2 * w 3) + ((597 / 8000000 : ℝ) * (w 2 * w 4) + (967 / 8000000 : ℝ) * (w 2 * w 5)))))) + (((((133 / 1600000 : ℝ) * (w 2 * w 6) + (217 / 1600000 : ℝ) * (w 2 * w 7)) + ((29 / 160000 : ℝ) * (w 2 * w 8) + ((157 / 2000000 : ℝ) * (w 2 * w 9) + (123 / 1000000 : ℝ) * (w 2 * w 10)))) + (((519 / 4000000 : ℝ) * (w 2 * w 11) + (9 / 80000 : ℝ) * (w 2 * w 12)) + ((473 / 8000000 : ℝ) * (w 3 * w 3) + ((469 / 4000000 : ℝ) * (w 3 * w 4) + (231 / 2000000 : ℝ) * (w 3 * w 5))))) + ((((523 / 4000000 : ℝ) * (w 3 * w 6) + (501 / 4000000 : ℝ) * (w 3 * w 7)) + ((991 / 8000000 : ℝ) * (w 3 * w 8) + ((141 / 1600000 : ℝ) * (w 3 * w 9) + (821 / 8000000 : ℝ) * (w 3 * w 10)))) + (((979 / 8000000 : ℝ) * (w 3 * w 11) + ((41 / 320000 : ℝ) * (w 3 * w 12) + (489 / 8000000 : ℝ) * (w 4 * w 4))) + ((251 / 2000000 : ℝ) * (w 4 * w 5) + ((451 / 4000000 : ℝ) * (w 4 * w 6) + (449 / 4000000 : ℝ) * (w 4 * w 7))))))) + ((((((831 / 8000000 : ℝ) * (w 4 * w 8) + (253 / 1600000 : ℝ) * (w 4 * w 9)) + ((1069 / 8000000 : ℝ) * (w 4 * w 10) + ((963 / 8000000 : ℝ) * (w 4 * w 11) + (173 / 1600000 : ℝ) * (w 4 * w 12)))) + (((210643 / 8000000 : ℝ) * (w 5 * w 5) + (2 / 15625 : ℝ) * (w 5 * w 6)) + ((239 / 2000000 : ℝ) * (w 5 * w 7) + ((889 / 8000000 : ℝ) * (w 5 * w 8) + (907 / 8000000 : ℝ) * (w 5 * w 9))))) + ((((911 / 8000000 : ℝ) * (w 5 * w 10) + (949 / 8000000 : ℝ) * (w 5 * w 11)) + ((987 / 8000000 : ℝ) * (w 5 * w 12) + ((81 / 1600000 : ℝ) * (w 6 * w 6) + (459 / 4000000 : ℝ) * (w 6 * w 7)))) + (((867 / 8000000 : ℝ) * (w 6 * w 8) + (1189 / 8000000 : ℝ) * (w 6 * w 9)) + ((1081 / 8000000 : ℝ) * (w 6 * w 10) + ((951 / 8000000 : ℝ) * (w 6 * w 11) + (893 / 8000000 : ℝ) * (w 6 * w 12)))))) + (((((481 / 8000000 : ℝ) * (w 7 * w 7) + (991 / 8000000 : ℝ) * (w 7 * w 8)) + ((809 / 8000000 : ℝ) * (w 7 * w 9) + ((917 / 8000000 : ℝ) * (w 7 * w 10) + (947 / 8000000 : ℝ) * (w 7 * w 11)))) + (((41 / 320000 : ℝ) * (w 7 * w 12) + (63 / 800000 : ℝ) * (w 8 * w 8)) + ((331 / 4000000 : ℝ) * (w 8 * w 9) + ((461 / 4000000 : ℝ) * (w 8 * w 10) + (119 / 1000000 : ℝ) * (w 8 * w 11))))) + ((((499 / 4000000 : ℝ) * (w 8 * w 12) + (81 / 1000000 : ℝ) * (w 9 * w 9)) + ((239 / 2000000 : ℝ) * (w 9 * w 10) + ((89 / 800000 : ℝ) * (w 9 * w 11) + (117 / 1000000 : ℝ) * (w 9 * w 12)))) + (((113 / 2000000 : ℝ) * (w 10 * w 10) + ((471 / 4000000 : ℝ) * (w 10 * w 11) + (243 / 2000000 : ℝ) * (w 10 * w 12))) + ((229 / 4000000 : ℝ) * (w 11 * w 11) + ((101 / 800000 : ℝ) * (w 11 * w 12) + (7 / 125000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h19)) (mul_nonneg (by norm_num) (mul_nonneg h0 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h48)) (mul_nonneg (by norm_num) (mul_nonneg h1 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h19)) (mul_nonneg (by norm_num) (mul_nonneg h2 h26))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h46)) (mul_nonneg (by norm_num) (mul_nonneg h5 h16)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h18)) (mul_nonneg (by norm_num) (mul_nonneg h5 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h33)) (mul_nonneg (by norm_num) (mul_nonneg h5 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (mul_nonneg (by norm_num) (mul_nonneg h5 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h48)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h42)) (mul_nonneg (by norm_num) (mul_nonneg h13 h15))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h27)) (mul_nonneg (by norm_num) (mul_nonneg h14 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (mul_nonneg (by norm_num) (mul_nonneg h15 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h24))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h47)) (mul_nonneg (by norm_num) (mul_nonneg h16 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h21)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h23)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h37)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h46)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h45)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (mul_nonneg (by norm_num) (mul_nonneg h29 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h33)) square0))) (add_nonneg (add_nonneg square1 square2) (add_nonneg square3 (add_nonneg square4 square5)))) (add_nonneg (add_nonneg (add_nonneg square6 square7) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h7)) (mul_nonneg (by norm_num) (mul_nonneg h0 h8))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h12)) (mul_nonneg (by norm_num) (mul_nonneg h1 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h5)) (mul_nonneg (by norm_num) (mul_nonneg h1 h6)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (mul_nonneg (by norm_num) (mul_nonneg h2 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (mul_nonneg (by norm_num) (mul_nonneg h2 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (mul_nonneg (by norm_num) (mul_nonneg h2 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (mul_nonneg (by norm_num) (mul_nonneg h3 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (mul_nonneg (by norm_num) (mul_nonneg h3 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (mul_nonneg (by norm_num) (mul_nonneg h4 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (mul_nonneg (by norm_num) (mul_nonneg h4 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (mul_nonneg (by norm_num) (mul_nonneg h5 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (mul_nonneg (by norm_num) (mul_nonneg h5 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (mul_nonneg (by norm_num) (mul_nonneg h6 h7))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106, take102_0, take102_1, take102_2, take102_3, take102_4, take102_5, take102_6, take102_7, take102_8, take102_9, take102_10, take102_11, take102_12, take102_13, take102_14, take102_15, take102_16] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take102_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take102_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take102_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take102_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take102_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take102_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take102_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take102_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take102_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take102_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take102_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take102_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take102_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take102_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take102_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  have bad15 : (mass w)^2 / 25 < energy (take102_15 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap15, mass15, h⟩)
  have bad16 : (mass w)^2 / 25 < energy (take102_16 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap16, mass16, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14, bad15, bad16]
#print axioms cell102
end E128Session82f0.QFull
