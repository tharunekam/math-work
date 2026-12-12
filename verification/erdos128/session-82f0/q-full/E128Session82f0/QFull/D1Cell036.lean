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

def take036_0 (w : W) : W := fun i => match i.val with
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

def take036_1 (w : W) : W := fun i => match i.val with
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

def take036_2 (w : W) : W := fun i => match i.val with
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

def take036_3 (w : W) : W := fun i => match i.val with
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

def take036_4 (w : W) : W := fun i => match i.val with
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

def take036_5 (w : W) : W := fun i => match i.val with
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

def take036_6 (w : W) : W := fun i => match i.val with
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

def take036_7 (w : W) : W := fun i => match i.val with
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

def take036_8 (w : W) : W := fun i => match i.val with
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

def take036_9 (w : W) : W := fun i => match i.val with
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

def take036_10 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take036_11 (w : W) : W := fun i => match i.val with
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

def take036_12 (w : W) : W := fun i => match i.val with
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

theorem cell036 (w : W) (hw : ∀ i, 0 ≤ w i)
    (h13 : 0 ≤ f0 w)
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
    (_h26 : 0 ≤ f13 w)
    (h27 : 0 ≤ f14 w)
    (_h28 : 0 ≤ f15 w)
    (_h29 : 0 ≤ f16 w)
    (h30 : 0 ≤ f17 w)
    (h31 : 0 ≤ f18 w)
    (h32 : 0 ≤ f19 w)
    (h33 : 0 ≤ f20 w)
    (h34 : 0 ≤ cut0 w)
    (h35 : 0 ≤ (-(cut1 w)))
    (_h36 : 0 ≤ (-(cut12 w)))
    (h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (_h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ cut35 w)
    (h42 : 0 ≤ (-(cut36 w)))
    (h43 : 0 ≤ cut37 w)
    (h44 : 0 ≤ (-(cut38 w)))
    (h45 : 0 ≤ (-(cut39 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap0 : ∀ i, 0 ≤ take036_0 w i ∧ take036_0 w i ≤ w i := by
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
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take036_0 w) = mass w / 2 := by
    norm_num [mass, take036_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi1 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut39 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap1 : ∀ i, 0 ≤ take036_1 w i ∧ take036_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass1 : mass (take036_1 w) = mass w / 2 := by
    norm_num [mass, take036_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi2 : 0 ≤ w 2 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap2 : ∀ i, 0 ≤ take036_2 w i ∧ take036_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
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
  have mass2 : mass (take036_2 w) = mass w / 2 := by
    norm_num [mass, take036_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi3 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut38 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap3 : ∀ i, 0 ≤ take036_3 w i ∧ take036_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take036_3 w) = mass w / 2 := by
    norm_num [mass, take036_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap4 : ∀ i, 0 ≤ take036_4 w i ∧ take036_4 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take036_4 w) = mass w / 2 := by
    norm_num [mass, take036_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((-(cut1 w)) + w 10) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi5 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap5 : ∀ i, 0 ≤ take036_5 w i ∧ take036_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take036_5 w) = mass w / 2 := by
    norm_num [mass, take036_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut13 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi6 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ cut35 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap6 : ∀ i, 0 ≤ take036_6 w i ∧ take036_6 w i ≤ w i := by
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
  have mass6 : mass (take036_6 w) = mass w / 2 := by
    norm_num [mass, take036_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut38 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi7 : 0 ≤ w 7 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + ((w 5 + w 6) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap7 : ∀ i, 0 ≤ take036_7 w i ∧ take036_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take036_7 w) = mass w / 2 := by
    norm_num [mass, take036_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap8 : ∀ i, 0 ≤ take036_8 w i ∧ take036_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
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
  have mass8 : mass (take036_8 w) = mass w / 2 := by
    norm_num [mass, take036_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut39 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi9 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap9 : ∀ i, 0 ≤ take036_9 w i ∧ take036_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take036_9 w) = mass w / 2 := by
    norm_num [mass, take036_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut39 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi10 : 0 ≤ w 9 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap10 : ∀ i, 0 ≤ take036_10 w i ∧ take036_10 w i ≤ w i := by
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
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take036_10 w) = mass w / 2 := by
    norm_num [mass, take036_10] ; ring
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
  have cap11 : ∀ i, 0 ≤ take036_11 w i ∧ take036_11 w i ≤ w i := by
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
  have mass11 : mass (take036_11 w) = mass w / 2 := by
    norm_num [mass, take036_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have hi12 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ (((3 / 2 : ℝ) * (f2 w) + ((1 / 2 : ℝ) * (f5 w) + f10 w)) + (((1 / 2 : ℝ) * (f16 w) + (1 / 2 : ℝ) * (f19 w)) + ((1 / 2 : ℝ) * (cut35 w) + (1 / 2 : ℝ) * ((-(cut39 w)))))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39] ; ring
  have cap12 : ∀ i, 0 ≤ take036_12 w i ∧ take036_12 w i ≤ w i := by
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
  have mass12 : mass (take036_12 w) = mass w / 2 := by
    norm_num [mass, take036_12] ; ring
  have square0 : 0 ≤ (12373 / 10000000 : ℝ) * (((((w 0 + (w 1 + (-2) * (w 2))) + (2 * (w 3) + (2 * (w 4) + 4 * (w 5)))) + ((w 6 + ((-(w 7)) + (-8) * (w 8))) + ((-2) * (w 9) + ((-4) * (w 10) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (1093 / 2000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-2) * (w 3) + (4 * (w 4) + w 5))) + ((w 6 + ((-3) * (w 7) + w 9)) + ((-2) * (w 10) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (13 / 625000 : ℝ) * (((((5 * (w 0) + ((-4) * (w 1) + w 2)) + ((-8) * (w 3) + (8 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-4) * (w 7) + (-2) * (w 8))) + ((4 * (w 9) + (-(w 10))) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (1393 / 2500000 : ℝ) * (((((2 * (w 0) + (7 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-(w 4)) + (-(w 6))))) + ((2 * (w 7) + ((-8) * (w 8) + (-(w 9)))) + (3 * (w 10) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (609 / 2500000 : ℝ) * (((((4 * (w 0) + (3 * (w 1) + 3 * (w 2))) + ((-7) * (w 3) + (5 * (w 4) + 4 * (w 6)))) + (((-(w 7)) + ((-8) * (w 8) + 2 * (w 9))) + (w 10 + ((-7) * (w 11) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (3179 / 10000000 : ℝ) * (((((7 * (w 0) + (5 * (w 1) + 7 * (w 2))) + ((-5) * (w 3) + ((-8) * (w 4) + (-4) * (w 5)))) + (((-7) * (w 6) + (4 * (w 7) + 4 * (w 8))) + ((w 9 + w 10) + ((-3) * (w 11) + (-5) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (15057 / 10000000 : ℝ) * (((((2 * (w 2) + (-(w 4))) + (w 5 + w 7)) + (((-(w 8)) + (-3) * (w 9)) + ((-2) * (w 10) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (71 / 10000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + ((-4) * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + (-5) * (w 8))) + ((4 * (w 9) + 4 * (w 10)) + (5 * (w 11) + (-4) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square8 : 0 ≤ (36591 / 5000000 : ℝ) * (((((w 0 + w 1) + (2 * (w 4) + (2 * (w 5) + 2 * (w 6)))) + (((-(w 7)) + (-6) * (w 8)) + (2 * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square9 : 0 ≤ (9 / 78125 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + 3 * (w 2))) + ((-(w 3)) + (w 5 + w 6))) + (((-(w 7)) + ((-3) * (w 8) + (-3) * (w 9))) + ((-6) * (w 10) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square10 : 0 ≤ (29019 / 10000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (w 2 + ((-(w 3)) + (-(w 4))))) + (((-2) * (w 5) + ((-(w 6)) + 2 * (w 8))) + (2 * (w 9) + (3 * (w 10) + (-3) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square11 : 0 ≤ (41 / 10000000 : ℝ) * (((((8 * (w 0) + 2 * (w 1)) + (4 * (w 2) + ((-5) * (w 3) + (-4) * (w 4)))) + (((-2) * (w 5) + (3 * (w 7) + (-8) * (w 8))) + (2 * (w 9) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square12 : 0 ≤ (23537 / 10000000 : ℝ) * (((((3 * (w 0) + w 1) + (2 * (w 2) + ((-2) * (w 3) + (-2) * (w 4)))) + (((-(w 5)) + (w 7 + (-3) * (w 8))) + (w 9 + ((-(w 11)) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square13 : 0 ≤ (313 / 10000000 : ℝ) * (((((2 * (w 0) + ((-(w 2)) + (-3) * (w 3))) + (w 4 + ((-2) * (w 5) + (-(w 6))))) + (((-(w 7)) + (2 * (w 8) + 4 * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((6889 / 1250000 : ℝ) * (energy (take036_0 w)) + ((51719 / 625000 : ℝ) * (energy (take036_1 w)) + (13749 / 125000 : ℝ) * (energy (take036_2 w)))) + ((65361 / 1000000 : ℝ) * (energy (take036_3 w)) + ((1727397 / 10000000 : ℝ) * (energy (take036_4 w)) + (496617 / 5000000 : ℝ) * (energy (take036_5 w))))) + (((170597 / 5000000 : ℝ) * (energy (take036_6 w)) + ((177907 / 10000000 : ℝ) * (energy (take036_7 w)) + (96963 / 500000 : ℝ) * (energy (take036_8 w)))) + (((25043 / 500000 : ℝ) * (energy (take036_9 w)) + (19819 / 1000000 : ℝ) * (energy (take036_10 w))) + ((48893 / 500000 : ℝ) * (energy (take036_11 w)) + (31747 / 625000 : ℝ) * (energy (take036_12 w)))))) := by
    calc
      0 ≤ ((((((((4027397 / 10000000 : ℝ) * ((w 3) * (f8 w)) + (601137 / 10000000 : ℝ) * ((w 3) * (f10 w))) + ((40683 / 2000000 : ℝ) * ((w 3) * (cut0 w)) + ((164229 / 10000000 : ℝ) * ((w 3) * ((-(cut13 w)))) + (140299 / 2000000 : ℝ) * ((w 3) * ((-(cut30 w))))))) + (((407379 / 5000000 : ℝ) * ((w 3) * ((-(cut36 w)))) + (681947 / 10000000 : ℝ) * ((w 3) * ((-(cut39 w))))) + ((8053 / 500000 : ℝ) * ((w 6) * (f0 w)) + ((973889 / 10000000 : ℝ) * ((w 6) * (f9 w)) + (2730737 / 10000000 : ℝ) * ((w 6) * (f10 w)))))) + ((((5341 / 200000 : ℝ) * ((w 6) * (cut0 w)) + (184513 / 5000000 : ℝ) * ((w 6) * ((-(cut13 w))))) + ((936687 / 10000000 : ℝ) * ((w 6) * (cut34 w)) + ((678217 / 5000000 : ℝ) * ((w 6) * ((-(cut39 w)))) + (1532353 / 10000000 : ℝ) * ((w 8) * (f2 w))))) + (((629501 / 10000000 : ℝ) * ((w 10) * (f2 w)) + ((18809 / 1250000 : ℝ) * ((w 10) * ((-(cut1 w)))) + (152589 / 2500000 : ℝ) * ((w 11) * (f2 w)))) + ((927003 / 5000000 : ℝ) * ((f0 w) * (f2 w)) + ((561099 / 5000000 : ℝ) * ((f0 w) * (f14 w)) + (1075109 / 10000000 : ℝ) * ((f0 w) * (f20 w))))))) + (((((1201227 / 10000000 : ℝ) * ((f0 w) * (cut0 w)) + (63831 / 250000 : ℝ) * ((f1 w) * (f2 w))) + ((561997 / 5000000 : ℝ) * ((f2 w) * (f5 w)) + ((427317 / 5000000 : ℝ) * ((f2 w) * (f6 w)) + (116101 / 500000 : ℝ) * ((f2 w) * (f7 w))))) + (((135337 / 1250000 : ℝ) * ((f2 w) * (f17 w)) + (3816761 / 10000000 : ℝ) * ((f2 w) * (f18 w))) + ((474569 / 2500000 : ℝ) * ((f2 w) * (f20 w)) + ((3230201 / 10000000 : ℝ) * ((f2 w) * ((-(cut1 w)))) + (1200261 / 5000000 : ℝ) * ((f2 w) * (cut37 w)))))) + ((((533131 / 5000000 : ℝ) * ((f5 w) * (f19 w)) + (12159 / 1250000 : ℝ) * ((f5 w) * ((-(cut13 w))))) + ((45639 / 10000000 : ℝ) * ((f6 w) * (f9 w)) + ((10113 / 5000000 : ℝ) * ((f6 w) * ((-(cut38 w)))) + (28669 / 2500000 : ℝ) * ((f7 w) * (f10 w))))) + (((611687 / 10000000 : ℝ) * ((f7 w) * (cut0 w)) + ((22537 / 2000000 : ℝ) * ((f8 w) * (f20 w)) + (89427 / 625000 : ℝ) * ((f9 w) * (f20 w)))) + ((150971 / 5000000 : ℝ) * ((f9 w) * ((-(cut30 w)))) + ((278767 / 5000000 : ℝ) * ((f9 w) * (cut35 w)) + (17351 / 312500 : ℝ) * ((f10 w) * (f14 w)))))))) + ((((((527069 / 10000000 : ℝ) * ((f10 w) * (f20 w)) + (1571233 / 10000000 : ℝ) * ((f10 w) * (cut0 w))) + ((559489 / 10000000 : ℝ) * ((f10 w) * (cut35 w)) + ((122793 / 1000000 : ℝ) * ((f10 w) * ((-(cut39 w)))) + (28163 / 2000000 : ℝ) * ((f12 w) * (f14 w))))) + (((2581 / 78125 : ℝ) * ((f12 w) * (cut0 w)) + (15769 / 5000000 : ℝ) * ((f12 w) * ((-(cut30 w))))) + ((29087 / 10000000 : ℝ) * ((f12 w) * ((-(cut39 w)))) + ((57 / 25000 : ℝ) * ((f14 w) * (cut34 w)) + (255443 / 2500000 : ℝ) * ((f14 w) * ((-(cut38 w)))))))) + ((((1199183 / 10000000 : ℝ) * ((f14 w) * ((-(cut39 w)))) + (1163 / 25000 : ℝ) * ((f17 w) * (f19 w))) + ((1083867 / 10000000 : ℝ) * ((f18 w) * (f19 w)) + ((65319 / 200000 : ℝ) * ((f19 w) * ((-(cut1 w)))) + (13433 / 2000000 : ℝ) * ((f19 w) * (cut34 w))))) + (((679013 / 10000000 : ℝ) * ((f19 w) * ((-(cut38 w)))) + ((142597 / 10000000 : ℝ) * ((cut0 w) * ((-(cut1 w)))) + (81827 / 10000000 : ℝ) * ((cut0 w) * (cut37 w)))) + ((142763 / 10000000 : ℝ) * ((cut0 w) * ((-(cut39 w)))) + ((924251 / 10000000 : ℝ) * (((-(cut1 w))) * ((-(cut13 w)))) + (80557 / 2500000 : ℝ) * ((cut34 w) * (cut37 w))))))) + (((((2153 / 2000000 : ℝ) * ((cut34 w) * ((-(cut39 w)))) + (12373 / 10000000 : ℝ) * (((((w 0 + (w 1 + (-2) * (w 2))) + (2 * (w 3) + (2 * (w 4) + 4 * (w 5)))) + ((w 6 + ((-(w 7)) + (-8) * (w 8))) + ((-2) * (w 9) + ((-4) * (w 10) + 4 * (w 12)))))) ^ 2)) + ((1093 / 2000000 : ℝ) * (((((w 1 + (-(w 2))) + ((-2) * (w 3) + (4 * (w 4) + w 5))) + ((w 6 + ((-3) * (w 7) + w 9)) + ((-2) * (w 10) + ((-3) * (w 11) + 2 * (w 12)))))) ^ 2) + ((13 / 625000 : ℝ) * (((((5 * (w 0) + ((-4) * (w 1) + w 2)) + ((-8) * (w 3) + (8 * (w 4) + (-2) * (w 5)))) + ((6 * (w 6) + ((-4) * (w 7) + (-2) * (w 8))) + ((4 * (w 9) + (-(w 10))) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) + (1393 / 2500000 : ℝ) * (((((2 * (w 0) + (7 * (w 1) + 2 * (w 2))) + ((-(w 3)) + ((-(w 4)) + (-(w 6))))) + ((2 * (w 7) + ((-8) * (w 8) + (-(w 9)))) + (3 * (w 10) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2)))) + (((609 / 2500000 : ℝ) * (((((4 * (w 0) + (3 * (w 1) + 3 * (w 2))) + ((-7) * (w 3) + (5 * (w 4) + 4 * (w 6)))) + (((-(w 7)) + ((-8) * (w 8) + 2 * (w 9))) + (w 10 + ((-7) * (w 11) + 4 * (w 12)))))) ^ 2) + (3179 / 10000000 : ℝ) * (((((7 * (w 0) + (5 * (w 1) + 7 * (w 2))) + ((-5) * (w 3) + ((-8) * (w 4) + (-4) * (w 5)))) + (((-7) * (w 6) + (4 * (w 7) + 4 * (w 8))) + ((w 9 + w 10) + ((-3) * (w 11) + (-5) * (w 12)))))) ^ 2)) + ((15057 / 10000000 : ℝ) * (((((2 * (w 2) + (-(w 4))) + (w 5 + w 7)) + (((-(w 8)) + (-3) * (w 9)) + ((-2) * (w 10) + w 12)))) ^ 2) + ((71 / 10000000 : ℝ) * (((((w 0 + ((-3) * (w 1) + (-2) * (w 2))) + ((-3) * (w 3) + ((-4) * (w 4) + (-(w 5))))) + ((3 * (w 6) + (6 * (w 7) + (-5) * (w 8))) + ((4 * (w 9) + 4 * (w 10)) + (5 * (w 11) + (-4) * (w 12)))))) ^ 2) + (36591 / 5000000 : ℝ) * (((((w 0 + w 1) + (2 * (w 4) + (2 * (w 5) + 2 * (w 6)))) + (((-(w 7)) + (-6) * (w 8)) + (2 * (w 10) + ((-2) * (w 11) + 3 * (w 12)))))) ^ 2))))) + ((((9 / 78125 : ℝ) * (((((3 * (w 0) + ((-(w 1)) + 3 * (w 2))) + ((-(w 3)) + (w 5 + w 6))) + (((-(w 7)) + ((-3) * (w 8) + (-3) * (w 9))) + ((-6) * (w 10) + ((-(w 11)) + 4 * (w 12)))))) ^ 2) + (29019 / 10000000 : ℝ) * (((((w 0 + 2 * (w 1)) + (w 2 + ((-(w 3)) + (-(w 4))))) + (((-2) * (w 5) + ((-(w 6)) + 2 * (w 8))) + (2 * (w 9) + (3 * (w 10) + (-3) * (w 11)))))) ^ 2)) + ((41 / 10000000 : ℝ) * (((((8 * (w 0) + 2 * (w 1)) + (4 * (w 2) + ((-5) * (w 3) + (-4) * (w 4)))) + (((-2) * (w 5) + (3 * (w 7) + (-8) * (w 8))) + (2 * (w 9) + ((-4) * (w 11) + 3 * (w 12)))))) ^ 2) + ((23537 / 10000000 : ℝ) * (((((3 * (w 0) + w 1) + (2 * (w 2) + ((-2) * (w 3) + (-2) * (w 4)))) + (((-(w 5)) + (w 7 + (-3) * (w 8))) + (w 9 + ((-(w 11)) + w 12))))) ^ 2) + (313 / 10000000 : ℝ) * (((((2 * (w 0) + ((-(w 2)) + (-3) * (w 3))) + (w 4 + ((-2) * (w 5) + (-(w 6))))) + (((-(w 7)) + (2 * (w 8) + 4 * (w 9))) + (2 * (w 10) + ((-(w 11)) + (-(w 12))))))) ^ 2)))) + (((1013 / 40000000 : ℝ) * (w 0 * w 0) + ((4121 / 80000000 : ℝ) * (w 0 * w 1) + (4073 / 80000000 : ℝ) * (w 0 * w 2))) + ((1 / 20000 : ℝ) * (w 0 * w 3) + ((1961 / 40000000 : ℝ) * (w 0 * w 4) + (789 / 16000000 : ℝ) * (w 0 * w 5)))))))) + (((((((947 / 20000000 : ℝ) * (w 0 * w 6) + (3971 / 80000000 : ℝ) * (w 0 * w 7)) + ((2127 / 40000000 : ℝ) * (w 0 * w 8) + ((3971 / 80000000 : ℝ) * (w 0 * w 9) + (799 / 16000000 : ℝ) * (w 0 * w 10)))) + (((3949 / 80000000 : ℝ) * (w 0 * w 11) + (3887 / 80000000 : ℝ) * (w 0 * w 12)) + ((419 / 16000000 : ℝ) * (w 1 * w 1) + ((2027 / 40000000 : ℝ) * (w 1 * w 2) + (3893 / 80000000 : ℝ) * (w 1 * w 3))))) + ((((3767 / 80000000 : ℝ) * (w 1 * w 4) + (1963 / 40000000 : ℝ) * (w 1 * w 5)) + ((3897 / 80000000 : ℝ) * (w 1 * w 6) + ((263 / 5000000 : ℝ) * (w 1 * w 7) + (3851 / 80000000 : ℝ) * (w 1 * w 8)))) + (((51 / 1000000 : ℝ) * (w 1 * w 9) + ((21 / 400000 : ℝ) * (w 1 * w 10) + (1993 / 40000000 : ℝ) * (w 1 * w 11))) + ((969 / 20000000 : ℝ) * (w 1 * w 12) + ((2071 / 80000000 : ℝ) * (w 2 * w 2) + (3941 / 80000000 : ℝ) * (w 2 * w 3)))))) + (((((3711 / 80000000 : ℝ) * (w 2 * w 4) + (1951 / 40000000 : ℝ) * (w 2 * w 5)) + ((3857 / 80000000 : ℝ) * (w 2 * w 6) + ((21 / 400000 : ℝ) * (w 2 * w 7) + (4099 / 80000000 : ℝ) * (w 2 * w 8)))) + (((249 / 5000000 : ℝ) * (w 2 * w 9) + (127 / 2500000 : ℝ) * (w 2 * w 10)) + ((2033 / 40000000 : ℝ) * (w 2 * w 11) + ((951 / 20000000 : ℝ) * (w 2 * w 12) + (991 / 40000000 : ℝ) * (w 3 * w 3))))) + ((((399 / 8000000 : ℝ) * (w 3 * w 4) + (817 / 16000000 : ℝ) * (w 3 * w 5)) + ((529 / 10000000 : ℝ) * (w 3 * w 6) + ((4151 / 80000000 : ℝ) * (w 3 * w 7) + (1773 / 40000000 : ℝ) * (w 3 * w 8)))) + (((4023 / 80000000 : ℝ) * (w 3 * w 9) + ((4047 / 80000000 : ℝ) * (w 3 * w 10) + (4113 / 80000000 : ℝ) * (w 3 * w 11))) + ((4067 / 80000000 : ℝ) * (w 3 * w 12) + ((259 / 10000000 : ℝ) * (w 4 * w 4) + (4111 / 80000000 : ℝ) * (w 4 * w 5))))))) + ((((((2149 / 40000000 : ℝ) * (w 4 * w 6) + (3993 / 80000000 : ℝ) * (w 4 * w 7)) + ((921 / 20000000 : ℝ) * (w 4 * w 8) + ((829 / 16000000 : ℝ) * (w 4 * w 9) + (4033 / 80000000 : ℝ) * (w 4 * w 10)))) + (((4187 / 80000000 : ℝ) * (w 4 * w 11) + (817 / 16000000 : ℝ) * (w 4 * w 12)) + ((2087 / 80000000 : ℝ) * (w 5 * w 5) + ((4177 / 80000000 : ℝ) * (w 5 * w 6) + (249 / 5000000 : ℝ) * (w 5 * w 7))))) + ((((3659 / 80000000 : ℝ) * (w 5 * w 8) + (61 / 1250000 : ℝ) * (w 5 * w 9)) + ((61 / 1250000 : ℝ) * (w 5 * w 10) + ((2029 / 40000000 : ℝ) * (w 5 * w 11) + (1041 / 20000000 : ℝ) * (w 5 * w 12)))) + (((1029 / 40000000 : ℝ) * (w 6 * w 6) + ((3747 / 80000000 : ℝ) * (w 6 * w 7) + (1999 / 40000000 : ℝ) * (w 6 * w 8))) + ((767 / 16000000 : ℝ) * (w 6 * w 9) + ((767 / 16000000 : ℝ) * (w 6 * w 10) + (3989 / 80000000 : ℝ) * (w 6 * w 11)))))) + (((((4231 / 80000000 : ℝ) * (w 6 * w 12) + (1929 / 80000000 : ℝ) * (w 7 * w 7)) + ((857 / 16000000 : ℝ) * (w 7 * w 8) + ((377 / 8000000 : ℝ) * (w 7 * w 9) + (1941 / 40000000 : ℝ) * (w 7 * w 10)))) + (((949 / 20000000 : ℝ) * (w 7 * w 11) + ((407 / 8000000 : ℝ) * (w 7 * w 12) + (529 / 20000000 : ℝ) * (w 8 * w 8))) + ((4413 / 80000000 : ℝ) * (w 8 * w 9) + ((4237 / 80000000 : ℝ) * (w 8 * w 10) + (4087 / 80000000 : ℝ) * (w 8 * w 11))))) + ((((3601 / 80000000 : ℝ) * (w 8 * w 12) + (2041 / 80000000 : ℝ) * (w 9 * w 9)) + ((2013 / 40000000 : ℝ) * (w 9 * w 10) + ((191 / 4000000 : ℝ) * (w 9 * w 11) + (1999 / 40000000 : ℝ) * (w 9 * w 12)))) + (((421 / 16000000 : ℝ) * (w 10 * w 10) + ((189 / 4000000 : ℝ) * (w 10 * w 11) + (2011 / 40000000 : ℝ) * (w 10 * w 12))) + ((1947 / 80000000 : ℝ) * (w 11 * w 11) + ((261 / 5000000 : ℝ) * (w 11 * w 12) + (409 / 16000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h37)) (mul_nonneg (by norm_num) (mul_nonneg h3 h38))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h42)) (mul_nonneg (by norm_num) (mul_nonneg h3 h45))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h13)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h22)) (mul_nonneg (by norm_num) (mul_nonneg h6 h23)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h40)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h45)) (mul_nonneg (by norm_num) (mul_nonneg h8 h15))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h35)) (mul_nonneg (by norm_num) (mul_nonneg h11 h15)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h27)) (mul_nonneg (by norm_num) (mul_nonneg h13 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h34)) (mul_nonneg (by norm_num) (mul_nonneg h14 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h19)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h30)) (mul_nonneg (by norm_num) (mul_nonneg h15 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h35)) (mul_nonneg (by norm_num) (mul_nonneg h15 h43)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h37))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h22)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h44)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h34)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h21 h33)) (mul_nonneg (by norm_num) (mul_nonneg h22 h33)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h38)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h41)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h34))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h45)) (mul_nonneg (by norm_num) (mul_nonneg h25 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h34)) (mul_nonneg (by norm_num) (mul_nonneg h25 h38))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h40)) (mul_nonneg (by norm_num) (mul_nonneg h27 h44)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h45)) (mul_nonneg (by norm_num) (mul_nonneg h30 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (mul_nonneg (by norm_num) (mul_nonneg h32 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h44)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h35)) (mul_nonneg (by norm_num) (mul_nonneg h34 h43)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h34 h45)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h35 h37)) (mul_nonneg (by norm_num) (mul_nonneg h40 h43))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h45)) square0) (add_nonneg square1 (add_nonneg square2 square3))) (add_nonneg (add_nonneg square4 square5) (add_nonneg square6 (add_nonneg square7 square8)))) (add_nonneg (add_nonneg (add_nonneg square9 square10) (add_nonneg square11 (add_nonneg square12 square13))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, cut36, cut37, cut38, cut39, take036_0, take036_1, take036_2, take036_3, take036_4, take036_5, take036_6, take036_7, take036_8, take036_9, take036_10, take036_11, take036_12] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take036_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take036_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take036_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take036_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take036_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take036_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take036_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take036_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take036_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take036_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take036_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take036_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take036_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12]
#print axioms cell036
end E128Session82f0.QFull
