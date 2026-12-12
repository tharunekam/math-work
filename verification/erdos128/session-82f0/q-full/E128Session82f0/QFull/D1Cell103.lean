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

def take103_0 (w : W) : W := fun i => match i.val with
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

def take103_1 (w : W) : W := fun i => match i.val with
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

def take103_2 (w : W) : W := fun i => match i.val with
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

def take103_3 (w : W) : W := fun i => match i.val with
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

def take103_4 (w : W) : W := fun i => match i.val with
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

def take103_5 (w : W) : W := fun i => match i.val with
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

def take103_6 (w : W) : W := fun i => match i.val with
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

def take103_7 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take103_8 (w : W) : W := fun i => match i.val with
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

def take103_9 (w : W) : W := fun i => match i.val with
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

def take103_10 (w : W) : W := fun i => match i.val with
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

def take103_11 (w : W) : W := fun i => match i.val with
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

theorem cell103 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (_h16 : 0 ≤ f3 w)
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
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ cut88 w)
    (h40 : 0 ≤ (-(cut89 w)))
    (h41 : 0 ≤ (-(cut91 w)))
    (h42 : 0 ≤ (-(cut92 w)))
    (h43 : 0 ≤ (-(cut101 w)))
    (h44 : 0 ≤ (-(cut102 w)))
    (h45 : 0 ≤ cut103 w)
    (h46 : 0 ≤ cut104 w)
    (h47 : 0 ≤ (-(cut105 w)))
    (h48 : 0 ≤ (-(cut106 w))) : Good w := by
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
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi0 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap0 : ∀ i, 0 ≤ take103_0 w i ∧ take103_0 w i ≤ w i := by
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
  have mass0 : mass (take103_0 w) = mass w / 2 := by
    norm_num [mass, take103_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ ((-(cut92 w)) + w 5) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap1 : ∀ i, 0 ≤ take103_1 w i ∧ take103_1 w i ≤ w i := by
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
  have mass1 : mass (take103_1 w) = mass w / 2 := by
    norm_num [mass, take103_1] ; ring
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
  have cap2 : ∀ i, 0 ≤ take103_2 w i ∧ take103_2 w i ≤ w i := by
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
  have mass2 : mass (take103_2 w) = mass w / 2 := by
    norm_num [mass, take103_2] ; ring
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
  have cap3 : ∀ i, 0 ≤ take103_3 w i ∧ take103_3 w i ≤ w i := by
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
  have mass3 : mass (take103_3 w) = mass w / 2 := by
    norm_num [mass, take103_3] ; ring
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
  have cap4 : ∀ i, 0 ≤ take103_4 w i ∧ take103_4 w i ≤ w i := by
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
  have mass4 : mass (take103_4 w) = mass w / 2 := by
    norm_num [mass, take103_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi5 : 0 ≤ w 0 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut106 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap5 : ∀ i, 0 ≤ take103_5 w i ∧ take103_5 w i ≤ w i := by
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
  have mass5 : mass (take103_5 w) = mass w / 2 := by
    norm_num [mass, take103_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut106 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi6 : 0 ≤ w 0 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut89 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap6 : ∀ i, 0 ≤ take103_6 w i ∧ take103_6 w i ≤ w i := by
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
  have mass6 : mass (take103_6 w) = mass w / 2 := by
    norm_num [mass, take103_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut106 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi7 : 0 ≤ w 5 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + (w 4 + (w 9 + w 12)))) := by
    calc
      0 ≤ (-(cut105 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap7 : ∀ i, 0 ≤ take103_7 w i ∧ take103_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take103_7 w) = mass w / 2 := by
    norm_num [mass, take103_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi8 : 0 ≤ w 6 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ (cut104 w + w 2) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap8 : ∀ i, 0 ≤ take103_8 w i ∧ take103_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take103_8 w) = mass w / 2 := by
    norm_num [mass, take103_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut102 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi9 : 0 ≤ w 3 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 10 + w 12)))) := by
    calc
      0 ≤ cut104 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap9 : ∀ i, 0 ≤ take103_9 w i ∧ take103_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take103_9 w) = mass w / 2 := by
    norm_num [mass, take103_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut101 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi10 : 0 ≤ w 7 - (mass w / 2 - (((w 0 + w 2) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut103 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap10 : ∀ i, 0 ≤ take103_10 w i ∧ take103_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take103_10 w) = mass w / 2 := by
    norm_num [mass, take103_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (-(cut91 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have hi11 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((2 * (f2 w) + f10 w) + (f18 w + ((-(cut89 w)) + (-(cut92 w))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106] ; ring
  have cap11 : ∀ i, 0 ≤ take103_11 w i ∧ take103_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take103_11 w) = mass w / 2 := by
    norm_num [mass, take103_11] ; ring
  have average : 0 ≤ (mass w)^2 / 25 - ((((369 / 10000 : ℝ) * (energy (take103_0 w)) + ((58 / 625 : ℝ) * (energy (take103_1 w)) + (871 / 100000 : ℝ) * (energy (take103_2 w)))) + ((51 / 4000 : ℝ) * (energy (take103_3 w)) + ((179 / 4000 : ℝ) * (energy (take103_4 w)) + (1229 / 6250 : ℝ) * (energy (take103_5 w))))) + (((10811 / 100000 : ℝ) * (energy (take103_6 w)) + ((41 / 800 : ℝ) * (energy (take103_7 w)) + (1621 / 50000 : ℝ) * (energy (take103_8 w)))) + ((7613 / 50000 : ℝ) * (energy (take103_9 w)) + ((1003 / 100000 : ℝ) * (energy (take103_10 w)) + (12669 / 50000 : ℝ) * (energy (take103_11 w)))))) := by
    calc
      0 ≤ ((((((((127 / 5000 : ℝ) * ((w 2) * (f1 w)) + (101 / 50000 : ℝ) * ((w 2) * (f6 w))) + ((2049 / 50000 : ℝ) * ((w 5) * ((-(cut101 w)))) + ((367 / 12500 : ℝ) * ((w 6) * ((-(cut92 w)))) + (1569 / 50000 : ℝ) * ((w 12) * (f20 w))))) + (((24383 / 100000 : ℝ) * ((f1 w) * (f20 w)) + (3027 / 100000 : ℝ) * ((f1 w) * ((-(cut91 w))))) + ((9069 / 20000 : ℝ) * ((f2 w) * (f2 w)) + ((14951 / 100000 : ℝ) * ((f2 w) * (f8 w)) + (7567 / 50000 : ℝ) * ((f2 w) * (f9 w)))))) + ((((16967 / 20000 : ℝ) * ((f2 w) * (f10 w)) + (42637 / 100000 : ℝ) * ((f2 w) * (f16 w))) + ((5229 / 100000 : ℝ) * ((f2 w) * (f17 w)) + ((2541 / 100000 : ℝ) * ((f2 w) * (f18 w)) + (6211 / 20000 : ℝ) * ((f2 w) * (f19 w))))) + (((1693 / 12500 : ℝ) * ((f2 w) * (cut84 w)) + (16201 / 100000 : ℝ) * ((f2 w) * ((-(cut92 w))))) + ((3149 / 50000 : ℝ) * ((f2 w) * ((-(cut101 w)))) + ((1887 / 100000 : ℝ) * ((f5 w) * (f15 w)) + (21641 / 100000 : ℝ) * ((f5 w) * (f20 w))))))) + (((((11543 / 100000 : ℝ) * ((f6 w) * (f6 w)) + (2181 / 50000 : ℝ) * ((f6 w) * (f14 w))) + ((79 / 6250 : ℝ) * ((f6 w) * (f15 w)) + ((8701 / 100000 : ℝ) * ((f6 w) * ((-(cut102 w)))) + (1181 / 20000 : ℝ) * ((f6 w) * ((-(cut105 w))))))) + (((9567 / 50000 : ℝ) * ((f7 w) * (f19 w)) + (299 / 6250 : ℝ) * ((f7 w) * ((-(cut92 w))))) + ((23 / 3125 : ℝ) * ((f7 w) * (cut104 w)) + ((8479 / 50000 : ℝ) * ((f8 w) * (f10 w)) + (1653 / 100000 : ℝ) * ((f8 w) * (f20 w)))))) + ((((9013 / 100000 : ℝ) * ((f8 w) * ((-(cut45 w)))) + (3483 / 100000 : ℝ) * ((f8 w) * ((-(cut102 w))))) + ((20669 / 100000 : ℝ) * ((f10 w) * (f10 w)) + ((20669 / 100000 : ℝ) * ((f10 w) * (f19 w)) + (347 / 800 : ℝ) * ((f10 w) * ((-(cut91 w))))))) + (((2027 / 25000 : ℝ) * ((f10 w) * ((-(cut92 w)))) + ((83 / 25000 : ℝ) * ((f10 w) * (cut104 w)) + (9229 / 100000 : ℝ) * ((f10 w) * ((-(cut106 w)))))) + ((317 / 6250 : ℝ) * ((f12 w) * ((-(cut105 w)))) + ((3417 / 100000 : ℝ) * ((f13 w) * (f14 w)) + (5463 / 50000 : ℝ) * ((f13 w) * ((-(cut92 w)))))))))) + ((((((206 / 3125 : ℝ) * ((f13 w) * ((-(cut106 w)))) + (29879 / 100000 : ℝ) * ((f14 w) * ((-(cut105 w))))) + ((363 / 2500 : ℝ) * ((f14 w) * ((-(cut106 w)))) + ((3767 / 50000 : ℝ) * ((f15 w) * (f16 w)) + (10403 / 100000 : ℝ) * ((f15 w) * (f18 w))))) + (((6439 / 50000 : ℝ) * ((f15 w) * ((-(cut106 w)))) + (4491 / 100000 : ℝ) * ((f16 w) * (f18 w))) + ((6261 / 50000 : ℝ) * ((f17 w) * (f19 w)) + ((2009 / 50000 : ℝ) * ((f18 w) * (f18 w)) + (2267 / 12500 : ℝ) * ((f18 w) * (cut84 w)))))) + ((((1519 / 50000 : ℝ) * ((f18 w) * ((-(cut106 w)))) + (3419 / 100000 : ℝ) * ((f19 w) * (f20 w))) + ((549 / 4000 : ℝ) * ((f19 w) * ((-(cut85 w)))) + ((1349 / 20000 : ℝ) * ((f19 w) * ((-(cut101 w)))) + (223 / 4000 : ℝ) * ((f19 w) * (cut104 w))))) + (((3827 / 100000 : ℝ) * ((f20 w) * ((-(cut0 w)))) + ((1501 / 12500 : ℝ) * ((f20 w) * ((-(cut89 w)))) + (11111 / 100000 : ℝ) * ((f20 w) * ((-(cut92 w)))))) + ((741 / 100000 : ℝ) * ((f20 w) * (cut104 w)) + ((12923 / 100000 : ℝ) * ((f20 w) * ((-(cut105 w)))) + (46 / 3125 : ℝ) * ((cut84 w) * ((-(cut101 w))))))))) + (((((887 / 20000 : ℝ) * ((cut84 w) * ((-(cut102 w)))) + (5177 / 50000 : ℝ) * ((cut84 w) * ((-(cut105 w))))) + ((1039 / 25000 : ℝ) * ((cut84 w) * ((-(cut106 w)))) + ((253 / 50000 : ℝ) * ((cut88 w) * ((-(cut92 w)))) + (567 / 12500 : ℝ) * (((-(cut89 w))) * ((-(cut92 w))))))) + (((2199 / 20000 : ℝ) * (((-(cut91 w))) * ((-(cut92 w)))) + (32177 / 100000 : ℝ) * (((-(cut91 w))) * ((-(cut106 w))))) + ((6077 / 100000 : ℝ) * (((-(cut92 w))) * ((-(cut92 w)))) + ((1511 / 50000 : ℝ) * (((-(cut92 w))) * (cut103 w)) + (112 / 3125 : ℝ) * (((-(cut92 w))) * (cut104 w)))))) + ((((5761 / 100000 : ℝ) * (((-(cut101 w))) * ((-(cut105 w)))) + (417 / 100000 : ℝ) * (((-(cut105 w))) * ((-(cut106 w))))) + ((13199 / 100000 : ℝ) * (((-(cut106 w))) * ((-(cut106 w)))) + ((117 / 640000 : ℝ) * (w 0 * w 0) + (591 / 1600000 : ℝ) * (w 0 * w 1)))) + (((621 / 1600000 : ℝ) * (w 0 * w 2) + ((107 / 320000 : ℝ) * (w 0 * w 3) + (531 / 1600000 : ℝ) * (w 0 * w 4))) + ((559 / 1600000 : ℝ) * (w 0 * w 5) + ((587 / 1600000 : ℝ) * (w 0 * w 6) + (597 / 1600000 : ℝ) * (w 0 * w 7)))))))) + (((((((589 / 1600000 : ℝ) * (w 0 * w 8) + (121 / 320000 : ℝ) * (w 0 * w 9)) + ((583 / 1600000 : ℝ) * (w 0 * w 10) + ((593 / 1600000 : ℝ) * (w 0 * w 11) + (23 / 64000 : ℝ) * (w 0 * w 12)))) + (((113 / 640000 : ℝ) * (w 1 * w 1) + (563 / 1600000 : ℝ) * (w 1 * w 2)) + ((557 / 1600000 : ℝ) * (w 1 * w 3) + ((553 / 1600000 : ℝ) * (w 1 * w 4) + (113 / 320000 : ℝ) * (w 1 * w 5))))) + ((((577 / 1600000 : ℝ) * (w 1 * w 6) + (603 / 1600000 : ℝ) * (w 1 * w 7)) + ((579 / 1600000 : ℝ) * (w 1 * w 8) + ((611 / 1600000 : ℝ) * (w 1 * w 9) + (589 / 1600000 : ℝ) * (w 1 * w 10)))) + (((647 / 1600000 : ℝ) * (w 1 * w 11) + (549 / 1600000 : ℝ) * (w 1 * w 12)) + ((593 / 3200000 : ℝ) * (w 2 * w 2) + ((603 / 1600000 : ℝ) * (w 2 * w 3) + (631 / 1600000 : ℝ) * (w 2 * w 4)))))) + (((((611 / 1600000 : ℝ) * (w 2 * w 5) + (639 / 1600000 : ℝ) * (w 2 * w 6)) + ((601 / 1600000 : ℝ) * (w 2 * w 7) + ((1 / 2560 : ℝ) * (w 2 * w 8) + (529 / 1600000 : ℝ) * (w 2 * w 9)))) + (((571 / 1600000 : ℝ) * (w 2 * w 10) + (597 / 1600000 : ℝ) * (w 2 * w 11)) + ((531 / 1600000 : ℝ) * (w 2 * w 12) + ((613 / 3200000 : ℝ) * (w 3 * w 3) + (641 / 1600000 : ℝ) * (w 3 * w 4))))) + ((((541 / 1600000 : ℝ) * (w 3 * w 5) + (553 / 1600000 : ℝ) * (w 3 * w 6)) + ((611 / 1600000 : ℝ) * (w 3 * w 7) + ((539 / 1600000 : ℝ) * (w 3 * w 8) + (619 / 1600000 : ℝ) * (w 3 * w 9)))) + (((113 / 320000 : ℝ) * (w 3 * w 10) + ((591 / 1600000 : ℝ) * (w 3 * w 11) + (121 / 320000 : ℝ) * (w 3 * w 12))) + ((669 / 3200000 : ℝ) * (w 4 * w 4) + ((569 / 1600000 : ℝ) * (w 4 * w 5) + (581 / 1600000 : ℝ) * (w 4 * w 6))))))) + ((((((23 / 64000 : ℝ) * (w 4 * w 7) + (551 / 1600000 : ℝ) * (w 4 * w 8)) + ((123 / 320000 : ℝ) * (w 4 * w 9) + ((561 / 1600000 : ℝ) * (w 4 * w 10) + (111 / 320000 : ℝ) * (w 4 * w 11)))) + (((117 / 320000 : ℝ) * (w 4 * w 12) + (113 / 640000 : ℝ) * (w 5 * w 5)) + ((593 / 1600000 : ℝ) * (w 5 * w 6) + ((603 / 1600000 : ℝ) * (w 5 * w 7) + (579 / 1600000 : ℝ) * (w 5 * w 8))))) + ((((119 / 320000 : ℝ) * (w 5 * w 9) + (121 / 320000 : ℝ) * (w 5 * w 10)) + ((599 / 1600000 : ℝ) * (w 5 * w 11) + ((597 / 1600000 : ℝ) * (w 5 * w 12) + (621 / 3200000 : ℝ) * (w 6 * w 6)))) + (((583 / 1600000 : ℝ) * (w 6 * w 7) + ((607 / 1600000 : ℝ) * (w 6 * w 8) + (559 / 1600000 : ℝ) * (w 6 * w 9))) + ((117 / 320000 : ℝ) * (w 6 * w 10) + ((579 / 1600000 : ℝ) * (w 6 * w 11) + (577 / 1600000 : ℝ) * (w 6 * w 12)))))) + (((((577 / 3200000 : ℝ) * (w 7 * w 7) + (117 / 320000 : ℝ) * (w 7 * w 8)) + ((569 / 1600000 : ℝ) * (w 7 * w 9) + ((579 / 1600000 : ℝ) * (w 7 * w 10) + (557 / 1600000 : ℝ) * (w 7 * w 11)))) + (((603 / 1600000 : ℝ) * (w 7 * w 12) + (593 / 3200000 : ℝ) * (w 8 * w 8)) + ((593 / 1600000 : ℝ) * (w 8 * w 9) + ((587 / 1600000 : ℝ) * (w 8 * w 10) + (581 / 1600000 : ℝ) * (w 8 * w 11))))) + ((((579 / 1600000 : ℝ) * (w 8 * w 12) + (561 / 3200000 : ℝ) * (w 9 * w 9)) + ((571 / 1600000 : ℝ) * (w 9 * w 10) + ((597 / 1600000 : ℝ) * (w 9 * w 11) + (563 / 1600000 : ℝ) * (w 9 * w 12)))) + (((613 / 3200000 : ℝ) * (w 10 * w 10) + ((543 / 1600000 : ℝ) * (w 10 * w 11) + (637 / 1600000 : ℝ) * (w 10 * w 12))) + ((569 / 3200000 : ℝ) * (w 11 * w 11) + ((583 / 1600000 : ℝ) * (w 11 * w 12) + (597 / 3200000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h14)) (mul_nonneg (by norm_num) (mul_nonneg h2 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h42)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h21)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (mul_nonneg (by norm_num) (mul_nonneg h15 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h37)) (mul_nonneg (by norm_num) (mul_nonneg h15 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h28)) (mul_nonneg (by norm_num) (mul_nonneg h18 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (mul_nonneg (by norm_num) (mul_nonneg h19 h27))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h28)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h44)) (mul_nonneg (by norm_num) (mul_nonneg h19 h47))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h32)) (mul_nonneg (by norm_num) (mul_nonneg h20 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h23)) (mul_nonneg (by norm_num) (mul_nonneg h21 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h35)) (mul_nonneg (by norm_num) (mul_nonneg h21 h44))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (mul_nonneg (by norm_num) (mul_nonneg h23 h41))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h46)) (mul_nonneg (by norm_num) (mul_nonneg h23 h48)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h47)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (mul_nonneg (by norm_num) (mul_nonneg h26 h42)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h48)) (mul_nonneg (by norm_num) (mul_nonneg h27 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h48)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h29)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h48)) (mul_nonneg (by norm_num) (mul_nonneg h29 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h31)) (mul_nonneg (by norm_num) (mul_nonneg h31 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h48)) (mul_nonneg (by norm_num) (mul_nonneg h32 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h43)) (mul_nonneg (by norm_num) (mul_nonneg h32 h46))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h40)) (mul_nonneg (by norm_num) (mul_nonneg h33 h42)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h46)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h47)) (mul_nonneg (by norm_num) (mul_nonneg h37 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h44)) (mul_nonneg (by norm_num) (mul_nonneg h37 h47))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h48)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h39 h42)) (mul_nonneg (by norm_num) (mul_nonneg h40 h42))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h42)) (mul_nonneg (by norm_num) (mul_nonneg h41 h48))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h45)) (mul_nonneg (by norm_num) (mul_nonneg h42 h46)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h43 h47)) (mul_nonneg (by norm_num) (mul_nonneg h47 h48))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h48 h48)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut89, cut91, cut92, cut101, cut102, cut103, cut104, cut105, cut106, take103_0, take103_1, take103_2, take103_3, take103_4, take103_5, take103_6, take103_7, take103_8, take103_9, take103_10, take103_11] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take103_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take103_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take103_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take103_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take103_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take103_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take103_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take103_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take103_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take103_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take103_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take103_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11]
#print axioms cell103
end E128Session82f0.QFull
