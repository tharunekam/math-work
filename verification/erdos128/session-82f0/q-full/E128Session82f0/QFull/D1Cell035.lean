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

def take035_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take035_1 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => w 5
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))

def take035_2 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take035_3 (w : W) : W := fun i => match i.val with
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

def take035_4 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take035_5 (w : W) : W := fun i => match i.val with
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

def take035_6 (w : W) : W := fun i => match i.val with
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

def take035_7 (w : W) : W := fun i => match i.val with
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

def take035_8 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take035_9 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take035_10 (w : W) : W := fun i => match i.val with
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

def take035_11 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))
  | 2 => 0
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

def take035_12 (w : W) : W := fun i => match i.val with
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

theorem cell035 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ cut35 w)
    (h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ cut37 w)
    (h44 : 0 ≤ (-(cut38 w)))
    (h45 : 0 ≤ cut39 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (cut0 w + ((-(cut36 w)) + cut37 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap0 : ∀ i, 0 ≤ take035_0 w i ∧ take035_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
  have mass0 : mass (take035_0 w) = mass w / 2 := by
    norm_num [mass, take035_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap1 : ∀ i, 0 ≤ take035_1 w i ∧ take035_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take035_1 w) = mass w / 2 := by
    norm_num [mass, take035_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ cut39 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi2 : 0 ≤ w 8 - (mass w / 2 - ((w 4 + (w 5 + w 6)) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut1 w)) + ((-(cut13 w)) + cut35 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap2 : ∀ i, 0 ≤ take035_2 w i ∧ take035_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take035_2 w) = mass w / 2 := by
    norm_num [mass, take035_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap3 : ∀ i, 0 ≤ take035_3 w i ∧ take035_3 w i ≤ w i := by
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
  have mass3 : mass (take035_3 w) = mass w / 2 := by
    norm_num [mass, take035_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi4 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut38 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap4 : ∀ i, 0 ≤ take035_4 w i ∧ take035_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take035_4 w) = mass w / 2 := by
    norm_num [mass, take035_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi5 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap5 : ∀ i, 0 ≤ take035_5 w i ∧ take035_5 w i ≤ w i := by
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
  have mass5 : mass (take035_5 w) = mass w / 2 := by
    norm_num [mass, take035_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi6 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap6 : ∀ i, 0 ≤ take035_6 w i ∧ take035_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take035_6 w) = mass w / 2 := by
    norm_num [mass, take035_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap7 : ∀ i, 0 ≤ take035_7 w i ∧ take035_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take035_7 w) = mass w / 2 := by
    norm_num [mass, take035_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi8 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut1 w)) + (cut35 w + cut39 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap8 : ∀ i, 0 ≤ take035_8 w i ∧ take035_8 w i ≤ w i := by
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
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass8 : mass (take035_8 w) = mass w / 2 := by
    norm_num [mass, take035_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut38 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi9 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap9 : ∀ i, 0 ≤ take035_9 w i ∧ take035_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take035_9 w) = mass w / 2 := by
    norm_num [mass, take035_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi10 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap10 : ∀ i, 0 ≤ take035_10 w i ∧ take035_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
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
  have mass10 : mass (take035_10 w) = mass w / 2 := by
    norm_num [mass, take035_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut36 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi11 : 0 ≤ w 1 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut37 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap11 : ∀ i, 0 ≤ take035_11 w i ∧ take035_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass11 : mass (take035_11 w) = mass w / 2 := by
    norm_num [mass, take035_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi12 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (cut34 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap12 : ∀ i, 0 ≤ take035_12 w i ∧ take035_12 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo12, sub_nonneg.mp hi12⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass12 : mass (take035_12 w) = mass w / 2 := by
    norm_num [mass, take035_12] ; ring
  have square0 : 0 ≤ (7877 / 10000000 : ℝ) * (((((5 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + 4 * (w 4)))) + (((-3) * (w 5) + (3 * (w 6) + 2 * (w 9))) + (2 * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (439 / 200000 : ℝ) * (((((w 0 + 4 * (w 1)) + ((-2) * (w 2) + ((-(w 3)) + 2 * (w 5)))) + ((w 7 + ((-2) * (w 8) + 2 * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (131 / 250000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + w 5))) + ((3 * (w 6) + ((-(w 7)) + (-4) * (w 8))) + ((-5) * (w 9) + ((-6) * (w 10) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1423 / 5000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-8) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((6 * (w 6) + (5 * (w 7) + (-2) * (w 8))) + (2 * (w 9) + ((-5) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (48697 / 5000000 : ℝ) * (((((w 0 + (w 1 + w 3)) + (w 4 + (w 5 + w 6))) + (((-(w 7)) + ((-3) * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((177983 / 10000000 : ℝ) * (energy (take035_0 w)) + ((407099 / 5000000 : ℝ) * (energy (take035_1 w)) + (525759 / 10000000 : ℝ) * (energy (take035_2 w)))) + ((100727 / 5000000 : ℝ) * (energy (take035_3 w)) + ((2404 / 78125 : ℝ) * (energy (take035_4 w)) + (312131 / 10000000 : ℝ) * (energy (take035_5 w))))) + (((68237 / 625000 : ℝ) * (energy (take035_6 w)) + ((1485641 / 10000000 : ℝ) * (energy (take035_7 w)) + (16291 / 2000000 : ℝ) * (energy (take035_8 w)))) + (((109711 / 5000000 : ℝ) * (energy (take035_9 w)) + (497541 / 2500000 : ℝ) * (energy (take035_10 w))) + ((442659 / 5000000 : ℝ) * (energy (take035_11 w)) + (1906971 / 10000000 : ℝ) * (energy (take035_12 w)))))) := by
    calc
      0 ≤ ((((((((31653 / 1000000 : ℝ) * ((w 1) * (f2 w)) + (510279 / 2500000 : ℝ) * ((w 3) * (f8 w))) + ((403651 / 10000000 : ℝ) * ((w 3) * ((-(cut13 w)))) + ((521329 / 10000000 : ℝ) * ((w 3) * ((-(cut30 w)))) + (230449 / 2500000 : ℝ) * ((w 6) * (f2 w))))) + (((1092199 / 10000000 : ℝ) * ((w 6) * (f7 w)) + (146101 / 10000000 : ℝ) * ((w 6) * (f8 w))) + ((300723 / 1250000 : ℝ) * ((w 6) * (f9 w)) + ((476783 / 10000000 : ℝ) * ((w 6) * (cut0 w)) + (75629 / 500000 : ℝ) * ((w 6) * ((-(cut13 w)))))))) + ((((1335309 / 5000000 : ℝ) * ((w 6) * (cut34 w)) + (180139 / 10000000 : ℝ) * ((w 6) * ((-(cut36 w))))) + ((3151 / 500000 : ℝ) * ((w 6) * ((-(cut38 w)))) + ((2082989 / 10000000 : ℝ) * ((f0 w) * (f2 w)) + (357319 / 10000000 : ℝ) * ((f0 w) * (f14 w))))) + (((371197 / 2000000 : ℝ) * ((f0 w) * (f20 w)) + ((32977 / 200000 : ℝ) * ((f0 w) * (cut0 w)) + (1056299 / 10000000 : ℝ) * ((f1 w) * (f2 w)))) + ((57497 / 1000000 : ℝ) * ((f2 w) * (f4 w)) + ((414021 / 2500000 : ℝ) * ((f2 w) * (f16 w)) + (163111 / 2000000 : ℝ) * ((f2 w) * (f18 w))))))) + (((((6893 / 312500 : ℝ) * ((f2 w) * (f20 w)) + (25117 / 5000000 : ℝ) * ((f2 w) * ((-(cut30 w))))) + ((729327 / 5000000 : ℝ) * ((f2 w) * (cut35 w)) + ((490991 / 10000000 : ℝ) * ((f2 w) * (cut37 w)) + (36033 / 2500000 : ℝ) * ((f2 w) * ((-(cut38 w))))))) + (((577679 / 2000000 : ℝ) * ((f2 w) * (cut39 w)) + (130381 / 1250000 : ℝ) * ((f4 w) * (f9 w))) + ((232937 / 5000000 : ℝ) * ((f4 w) * (f12 w)) + ((103571 / 1250000 : ℝ) * ((f4 w) * (f13 w)) + (274277 / 2500000 : ℝ) * ((f4 w) * (f20 w)))))) + ((((515721 / 10000000 : ℝ) * ((f4 w) * (cut39 w)) + (818041 / 10000000 : ℝ) * ((f5 w) * (f19 w))) + ((1313 / 312500 : ℝ) * ((f5 w) * (f20 w)) + ((224591 / 5000000 : ℝ) * ((f5 w) * (cut39 w)) + (92291 / 2000000 : ℝ) * ((f6 w) * (cut37 w))))) + (((2476 / 78125 : ℝ) * ((f7 w) * (f10 w)) + ((8067 / 2000000 : ℝ) * ((f7 w) * (f20 w)) + (1420269 / 10000000 : ℝ) * ((f7 w) * (cut0 w)))) + ((370329 / 2500000 : ℝ) * ((f7 w) * ((-(cut13 w)))) + ((140967 / 1250000 : ℝ) * ((f7 w) * (cut37 w)) + (136741 / 5000000 : ℝ) * ((f8 w) * (f12 w)))))))) + ((((((108443 / 5000000 : ℝ) * ((f8 w) * (f20 w)) + (22857 / 1250000 : ℝ) * ((f8 w) * (cut37 w))) + ((6323 / 62500 : ℝ) * ((f8 w) * (cut39 w)) + ((241673 / 2500000 : ℝ) * ((f9 w) * (cut35 w)) + (235953 / 10000000 : ℝ) * ((f9 w) * (cut37 w))))) + (((99553 / 1250000 : ℝ) * ((f10 w) * (cut39 w)) + (218407 / 5000000 : ℝ) * ((f12 w) * (f15 w))) + ((819033 / 5000000 : ℝ) * ((f12 w) * ((-(cut13 w)))) + ((37861 / 1250000 : ℝ) * ((f12 w) * ((-(cut30 w)))) + (116171 / 10000000 : ℝ) * ((f14 w) * ((-(cut13 w)))))))) + ((((92803 / 5000000 : ℝ) * ((f14 w) * (cut34 w)) + (409001 / 10000000 : ℝ) * ((f16 w) * (f17 w))) + ((20937 / 5000000 : ℝ) * ((f16 w) * ((-(cut36 w)))) + ((36633 / 2500000 : ℝ) * ((f17 w) * ((-(cut38 w)))) + (843959 / 5000000 : ℝ) * ((f19 w) * ((-(cut1 w))))))) + (((21669 / 500000 : ℝ) * ((f19 w) * ((-(cut30 w)))) + ((2829 / 156250 : ℝ) * ((f19 w) * ((-(cut36 w)))) + (1263363 / 10000000 : ℝ) * ((f19 w) * ((-(cut38 w)))))) + ((120189 / 1000000 : ℝ) * ((f19 w) * (cut39 w)) + ((323653 / 2000000 : ℝ) * ((f20 w) * ((-(cut33 w)))) + (634017 / 10000000 : ℝ) * ((f20 w) * (cut34 w))))))) + (((((19249 / 2000000 : ℝ) * ((f20 w) * ((-(cut38 w)))) + (35229 / 2000000 : ℝ) * ((cut0 w) * ((-(cut1 w))))) + ((4483 / 156250 : ℝ) * ((cut0 w) * (cut37 w)) + ((263317 / 10000000 : ℝ) * (((-(cut1 w))) * ((-(cut13 w)))) + (817967 / 10000000 : ℝ) * (((-(cut13 w))) * (cut34 w))))) + (((831341 / 10000000 : ℝ) * (((-(cut30 w))) * (cut39 w)) + (1058717 / 10000000 : ℝ) * ((cut34 w) * (cut37 w))) + ((235823 / 10000000 : ℝ) * ((cut34 w) * (cut39 w)) + ((828919 / 10000000 : ℝ) * (((-(cut36 w))) * (cut39 w)) + (533057 / 10000000 : ℝ) * (((-(cut38 w))) * (cut39 w)))))) + ((((7877 / 10000000 : ℝ) * (((((5 * (w 0) + (-4) * (w 1)) + (2 * (w 2) + ((-6) * (w 3) + 4 * (w 4)))) + (((-3) * (w 5) + (3 * (w 6) + 2 * (w 9))) + (2 * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2) + (439 / 200000 : ℝ) * (((((w 0 + 4 * (w 1)) + ((-2) * (w 2) + ((-(w 3)) + 2 * (w 5)))) + ((w 7 + ((-2) * (w 8) + 2 * (w 9))) + ((-2) * (w 10) + ((-3) * (w 11) + w 12))))) ^ 2)) + ((131 / 250000 : ℝ) * (((((4 * (w 0) + ((-3) * (w 1) + 4 * (w 2))) + ((-3) * (w 3) + (4 * (w 4) + w 5))) + ((3 * (w 6) + ((-(w 7)) + (-4) * (w 8))) + ((-5) * (w 9) + ((-6) * (w 10) + 4 * (w 12)))))) ^ 2) + ((1423 / 5000000 : ℝ) * (((((6 * (w 0) + ((-(w 1)) + 4 * (w 2))) + ((-8) * (w 3) + ((-2) * (w 4) + (-3) * (w 5)))) + ((6 * (w 6) + (5 * (w 7) + (-2) * (w 8))) + (2 * (w 9) + ((-5) * (w 11) + w 12))))) ^ 2) + (48697 / 5000000 : ℝ) * (((((w 0 + (w 1 + w 3)) + (w 4 + (w 5 + w 6))) + (((-(w 7)) + ((-3) * (w 8) + (-(w 9)))) + ((-(w 10)) + ((-(w 11)) + 3 * (w 12)))))) ^ 2)))) + (((1391 / 160000000 : ℝ) * (w 0 * w 0) + ((1127 / 80000000 : ℝ) * (w 0 * w 1) + (1263 / 80000000 : ℝ) * (w 0 * w 2))) + ((943 / 80000000 : ℝ) * (w 0 * w 3) + ((1231 / 80000000 : ℝ) * (w 0 * w 4) + (533 / 40000000 : ℝ) * (w 0 * w 5)))))))) + (((((((169 / 10000000 : ℝ) * (w 0 * w 6) + (327 / 20000000 : ℝ) * (w 0 * w 7)) + ((631 / 40000000 : ℝ) * (w 0 * w 8) + ((1397 / 80000000 : ℝ) * (w 0 * w 9) + (1391 / 80000000 : ℝ) * (w 0 * w 10)))) + (((1037 / 80000000 : ℝ) * (w 0 * w 11) + (237 / 16000000 : ℝ) * (w 0 * w 12)) + ((1279 / 160000000 : ℝ) * (w 1 * w 1) + ((243 / 16000000 : ℝ) * (w 1 * w 2) + (267 / 16000000 : ℝ) * (w 1 * w 3))))) + ((((1159 / 80000000 : ℝ) * (w 1 * w 4) + (653 / 40000000 : ℝ) * (w 1 * w 5)) + ((73 / 5000000 : ℝ) * (w 1 * w 6) + ((293 / 20000000 : ℝ) * (w 1 * w 7) + (591 / 40000000 : ℝ) * (w 1 * w 8)))) + (((217 / 16000000 : ℝ) * (w 1 * w 9) + ((1087 / 80000000 : ℝ) * (w 1 * w 10) + (1317 / 80000000 : ℝ) * (w 1 * w 11))) + ((1233 / 80000000 : ℝ) * (w 1 * w 12) + ((243 / 32000000 : ℝ) * (w 2 * w 2) + (1111 / 80000000 : ℝ) * (w 2 * w 3)))))) + (((((1183 / 80000000 : ℝ) * (w 2 * w 4) + (569 / 40000000 : ℝ) * (w 2 * w 5)) + ((159 / 10000000 : ℝ) * (w 2 * w 6) + ((321 / 20000000 : ℝ) * (w 2 * w 7) + (631 / 40000000 : ℝ) * (w 2 * w 8)))) + (((1349 / 80000000 : ℝ) * (w 2 * w 9) + (1351 / 80000000 : ℝ) * (w 2 * w 10)) + ((1117 / 80000000 : ℝ) * (w 2 * w 11) + ((1169 / 80000000 : ℝ) * (w 2 * w 12) + (1567 / 160000000 : ℝ) * (w 3 * w 3))))) + ((((1167 / 80000000 : ℝ) * (w 3 * w 4) + (141 / 8000000 : ℝ) * (w 3 * w 5)) + ((1 / 78125 : ℝ) * (w 3 * w 6) + ((11 / 800000 : ℝ) * (w 3 * w 7) + (607 / 40000000 : ℝ) * (w 3 * w 8)))) + (((1029 / 80000000 : ℝ) * (w 3 * w 9) + ((1063 / 80000000 : ℝ) * (w 3 * w 10) + (1437 / 80000000 : ℝ) * (w 3 * w 11))) + ((1209 / 80000000 : ℝ) * (w 3 * w 12) + ((1263 / 160000000 : ℝ) * (w 4 * w 4) + (113 / 8000000 : ℝ) * (w 4 * w 5))))))) + ((((((3 / 200000 : ℝ) * (w 4 * w 6) + (61 / 4000000 : ℝ) * (w 4 * w 7)) + ((647 / 40000000 : ℝ) * (w 4 * w 8) + ((1357 / 80000000 : ℝ) * (w 4 * w 9) + (1367 / 80000000 : ℝ) * (w 4 * w 10)))) + (((1173 / 80000000 : ℝ) * (w 4 * w 11) + (1153 / 80000000 : ℝ) * (w 4 * w 12)) + ((1269 / 160000000 : ℝ) * (w 5 * w 5) + ((1083 / 80000000 : ℝ) * (w 5 * w 6) + (1191 / 80000000 : ℝ) * (w 5 * w 7))))) + ((((1249 / 80000000 : ℝ) * (w 5 * w 8) + (149 / 10000000 : ℝ) * (w 5 * w 9)) + ((601 / 40000000 : ℝ) * (w 5 * w 10) + ((33 / 2000000 : ℝ) * (w 5 * w 11) + (291 / 20000000 : ℝ) * (w 5 * w 12)))) + (((1313 / 160000000 : ℝ) * (w 6 * w 6) + ((1317 / 80000000 : ℝ) * (w 6 * w 7) + (1231 / 80000000 : ℝ) * (w 6 * w 8))) + ((683 / 40000000 : ℝ) * (w 6 * w 9) + ((83 / 5000000 : ℝ) * (w 6 * w 10) + (539 / 40000000 : ℝ) * (w 6 * w 11)))))) + (((((593 / 40000000 : ℝ) * (w 6 * w 12) + (1289 / 160000000 : ℝ) * (w 7 * w 7)) + ((231 / 16000000 : ℝ) * (w 7 * w 8) + ((613 / 40000000 : ℝ) * (w 7 * w 9) + (299 / 20000000 : ℝ) * (w 7 * w 10)))) + (((581 / 40000000 : ℝ) * (w 7 * w 11) + ((619 / 40000000 : ℝ) * (w 7 * w 12) + (1149 / 160000000 : ℝ) * (w 8 * w 8))) + ((277 / 20000000 : ℝ) * (w 8 * w 9) + ((551 / 40000000 : ℝ) * (w 8 * w 10) + (307 / 20000000 : ℝ) * (w 8 * w 11))))) + ((((163 / 10000000 : ℝ) * (w 8 * w 12) + (1131 / 160000000 : ℝ) * (w 9 * w 9)) + ((1109 / 80000000 : ℝ) * (w 9 * w 10) + ((231 / 16000000 : ℝ) * (w 9 * w 11) + (1319 / 80000000 : ℝ) * (w 9 * w 12)))) + (((1071 / 160000000 : ℝ) * (w 10 * w 10) + ((1181 / 80000000 : ℝ) * (w 10 * w 11) + (1337 / 80000000 : ℝ) * (w 10 * w 12))) + ((1323 / 160000000 : ℝ) * (w 11 * w 11) + ((1191 / 80000000 : ℝ) * (w 11 * w 12) + (1139 / 160000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (mul_nonneg (by norm_num) (mul_nonneg h3 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h38)) (mul_nonneg (by norm_num) (mul_nonneg h6 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h20)) (mul_nonneg (by norm_num) (mul_nonneg h6 h21))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h40)) (mul_nonneg (by norm_num) (mul_nonneg h6 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (mul_nonneg (by norm_num) (mul_nonneg h15 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h43)) (mul_nonneg (by norm_num) (mul_nonneg h15 h44))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h45)) (mul_nonneg (by norm_num) (mul_nonneg h17 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h26)) (mul_nonneg (by norm_num) (mul_nonneg h17 h33)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h45)) (mul_nonneg (by norm_num) (mul_nonneg h18 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h45)) (mul_nonneg (by norm_num) (mul_nonneg h19 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h34)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h43)) (mul_nonneg (by norm_num) (mul_nonneg h21 h25)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h21 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h22 h43))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (mul_nonneg (by norm_num) (mul_nonneg h25 h28))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h37)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (mul_nonneg (by norm_num) (mul_nonneg h27 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h40)) (mul_nonneg (by norm_num) (mul_nonneg h29 h30))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h44)) (mul_nonneg (by norm_num) (mul_nonneg h32 h35))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h42)) (mul_nonneg (by norm_num) (mul_nonneg h32 h44)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h33 h40))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h44)) (mul_nonneg (by norm_num) (mul_nonneg h34 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h43)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h37 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h38 h45)) (mul_nonneg (by norm_num) (mul_nonneg h40 h43))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h42 h45)) (mul_nonneg (by norm_num) (mul_nonneg h44 h45)))))) (add_nonneg (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39, take035_0, take035_1, take035_2, take035_3, take035_4, take035_5, take035_6, take035_7, take035_8, take035_9, take035_10, take035_11, take035_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take035_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take035_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take035_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take035_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take035_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take035_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take035_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take035_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take035_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take035_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take035_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take035_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take035_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell035
end E128Session82f0.QFull
