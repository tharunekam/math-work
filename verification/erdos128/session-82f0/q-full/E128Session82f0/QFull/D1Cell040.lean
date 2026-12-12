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

def take040_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => 0

def take040_1 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => w 7
  | 8 => 0
  | 9 => w 9
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))

def take040_2 (w : W) : W := fun i => match i.val with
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

def take040_3 (w : W) : W := fun i => match i.val with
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

def take040_4 (w : W) : W := fun i => match i.val with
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

def take040_5 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))
  | 9 => w 9
  | 10 => 0
  | 11 => 0
  | _ => w 12

def take040_6 (w : W) : W := fun i => match i.val with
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

def take040_7 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => w 3
  | 4 => w 4
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => w 12

def take040_8 (w : W) : W := fun i => match i.val with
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

def take040_9 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))
  | 6 => w 6
  | 7 => 0
  | 8 => w 8
  | 9 => 0
  | 10 => 0
  | 11 => w 11
  | _ => w 12

def take040_10 (w : W) : W := fun i => match i.val with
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

theorem cell040 (w : W) (hw : ∀ i, 0 ≤ w i)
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
    (_h24 : 0 ≤ f11 w)
    (h25 : 0 ≤ f12 w)
    (_h26 : 0 ≤ f13 w)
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
    (_h37 : 0 ≤ (-(cut13 w)))
    (h38 : 0 ≤ (-(cut30 w)))
    (h39 : 0 ≤ (-(cut33 w)))
    (h40 : 0 ≤ cut34 w)
    (h41 : 0 ≤ (-(cut35 w))) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10))) := by
    calc
      0 ≤ (cut34 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi0 : 0 ≤ w 5 - (mass w / 2 - ((w 2 + (w 3 + w 4)) + (w 7 + (w 9 + w 10)))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap0 : ∀ i, 0 ≤ take040_0 w i ∧ take040_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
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
  have mass0 : mass (take040_0 w) = mass w / 2 := by
    norm_num [mass, take040_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi1 : 0 ≤ w 12 - (mass w / 2 - ((w 1 + (w 2 + w 3)) + ((w 4 + w 7) + (w 9 + w 10)))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap1 : ∀ i, 0 ≤ take040_1 w i ∧ take040_1 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo1, sub_nonneg.mp hi1⟩
  have mass1 : mass (take040_1 w) = mass w / 2 := by
    norm_num [mass, take040_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11))) := by
    calc
      0 ≤ (-(cut33 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi2 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + w 5) + (w 6 + (w 8 + w 11)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap2 : ∀ i, 0 ≤ take040_2 w i ∧ take040_2 w i ≤ w i := by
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
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
  have mass2 : mass (take040_2 w) = mass w / 2 := by
    norm_num [mass, take040_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi3 : 0 ≤ w 10 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 8 + w 11)))) := by
    calc
      0 ≤ (-(cut35 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap3 : ∀ i, 0 ≤ take040_3 w i ∧ take040_3 w i ≤ w i := by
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
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass3 : mass (take040_3 w) = mass w / 2 := by
    norm_num [mass, take040_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi4 : 0 ≤ w 8 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 10 + w 11)))) := by
    calc
      0 ≤ (-(cut35 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap4 : ∀ i, 0 ≤ take040_4 w i ∧ take040_4 w i ≤ w i := by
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
    · exact ⟨lo4, sub_nonneg.mp hi4⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take040_4 w) = mass w / 2 := by
    norm_num [mass, take040_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut35 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi5 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f3 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap5 : ∀ i, 0 ≤ take040_5 w i ∧ take040_5 w i ≤ w i := by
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
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass5 : mass (take040_5 w) = mass w / 2 := by
    norm_num [mass, take040_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12))) := by
    calc
      0 ≤ (-(cut35 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi6 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 9 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f7 w + (f19 w + w 4))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap6 : ∀ i, 0 ≤ take040_6 w i ∧ take040_6 w i ≤ w i := by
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
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
    · exact ⟨hw _, le_rfl⟩
  have mass6 : mass (take040_6 w) = mass w / 2 := by
    norm_num [mass, take040_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut1 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi7 : 0 ≤ w 8 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 4) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap7 : ∀ i, 0 ≤ take040_7 w i ∧ take040_7 w i ≤ w i := by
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
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass7 : mass (take040_7 w) = mass w / 2 := by
    norm_num [mass, take040_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut30 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi8 : 0 ≤ w 2 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + ((w 6 + w 7) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap8 : ∀ i, 0 ≤ take040_8 w i ∧ take040_8 w i ≤ w i := by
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
  have mass8 : mass (take040_8 w) = mass w / 2 := by
    norm_num [mass, take040_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ (cut0 w + w 1) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi9 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + w 6) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ cut34 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap9 : ∀ i, 0 ≤ take040_9 w i ∧ take040_9 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo9, sub_nonneg.mp hi9⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass9 : mass (take040_9 w) = mass w / 2 := by
    norm_num [mass, take040_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12))) := by
    calc
      0 ≤ cut0 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have hi10 : 0 ≤ w 5 - (mass w / 2 - ((w 0 + (w 1 + w 6)) + (w 8 + (w 11 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f3 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35] ; ring
  have cap10 : ∀ i, 0 ≤ take040_10 w i ∧ take040_10 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take040_10 w) = mass w / 2 := by
    norm_num [mass, take040_10] ; ring
  have square0 : 0 ≤ (7 / 100000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((4 * (w 6) + (2 * (w 7) + (-2) * (w 8))) + (2 * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (447 / 20000 : ℝ) * ((((w 0 + (w 2 + (-(w 3)))) + ((-(w 5)) + (w 6 + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((1123 / 20000 : ℝ) * (energy (take040_0 w)) + (277 / 20000 : ℝ) * (energy (take040_1 w))) + ((29 / 6250 : ℝ) * (energy (take040_2 w)) + ((5451 / 20000 : ℝ) * (energy (take040_3 w)) + (2211 / 25000 : ℝ) * (energy (take040_4 w))))) + (((4707 / 50000 : ℝ) * (energy (take040_5 w)) + ((1779 / 100000 : ℝ) * (energy (take040_6 w)) + (99 / 10000 : ℝ) * (energy (take040_7 w)))) + ((2067 / 10000 : ℝ) * (energy (take040_8 w)) + ((1251 / 100000 : ℝ) * (energy (take040_9 w)) + (22333 / 100000 : ℝ) * (energy (take040_10 w)))))) := by
    calc
      0 ≤ ((((((((13503 / 100000 : ℝ) * ((w 0) * (f19 w)) + (3349 / 100000 : ℝ) * ((w 1) * (f9 w))) + ((37 / 20000 : ℝ) * ((w 1) * (f18 w)) + ((2611 / 10000 : ℝ) * ((w 1) * (f19 w)) + (2221 / 25000 : ℝ) * ((w 2) * (f19 w))))) + (((20231 / 100000 : ℝ) * ((w 3) * (f8 w)) + (43 / 25000 : ℝ) * ((w 3) * (f10 w))) + ((2707 / 50000 : ℝ) * ((w 3) * (f16 w)) + ((153 / 20000 : ℝ) * ((w 3) * ((-(cut30 w)))) + (11 / 400 : ℝ) * ((w 3) * (cut34 w)))))) + ((((4109 / 100000 : ℝ) * ((w 4) * (f3 w)) + (20509 / 100000 : ℝ) * ((w 4) * (f7 w))) + ((609 / 10000 : ℝ) * ((w 4) * (f12 w)) + ((16771 / 100000 : ℝ) * ((w 4) * (f20 w)) + (4819 / 100000 : ℝ) * ((w 4) * (cut34 w))))) + (((299 / 2500 : ℝ) * ((w 6) * (f1 w)) + ((3931 / 25000 : ℝ) * ((w 6) * (f2 w)) + (13327 / 50000 : ℝ) * ((w 6) * (f9 w)))) + ((7169 / 100000 : ℝ) * ((w 6) * (f10 w)) + ((4823 / 50000 : ℝ) * ((w 6) * (f17 w)) + (9883 / 100000 : ℝ) * ((w 6) * (f20 w))))))) + (((((18951 / 100000 : ℝ) * ((w 6) * (cut0 w)) + (6643 / 25000 : ℝ) * ((w 6) * (cut34 w))) + ((267 / 100000 : ℝ) * ((w 6) * ((-(cut35 w)))) + ((267 / 100000 : ℝ) * ((w 8) * (f20 w)) + (2111 / 12500 : ℝ) * ((w 12) * (f20 w))))) + (((7313 / 100000 : ℝ) * ((f0 w) * (f2 w)) + (1231 / 100000 : ℝ) * ((f0 w) * (f3 w))) + ((2219 / 20000 : ℝ) * ((f0 w) * (f14 w)) + ((2799 / 20000 : ℝ) * ((f0 w) * (f20 w)) + (2591 / 100000 : ℝ) * ((f0 w) * (cut34 w)))))) + ((((1961 / 50000 : ℝ) * ((f1 w) * (f19 w)) + (6937 / 20000 : ℝ) * ((f2 w) * (f2 w))) + ((2473 / 100000 : ℝ) * ((f2 w) * (f3 w)) + ((43 / 6250 : ℝ) * ((f2 w) * (f5 w)) + (529 / 2000 : ℝ) * ((f2 w) * (f9 w))))) + (((78699 / 100000 : ℝ) * ((f2 w) * (f10 w)) + ((14107 / 20000 : ℝ) * ((f2 w) * (f16 w)) + (297 / 50000 : ℝ) * ((f2 w) * (f17 w)))) + ((11853 / 100000 : ℝ) * ((f2 w) * (f19 w)) + ((5941 / 100000 : ℝ) * ((f2 w) * (cut34 w)) + (1143 / 20000 : ℝ) * ((f3 w) * (f6 w)))))))) + ((((((2193 / 50000 : ℝ) * ((f3 w) * (f10 w)) + (31 / 25000 : ℝ) * ((f3 w) * (f20 w))) + ((13 / 5000 : ℝ) * ((f4 w) * (f6 w)) + ((7043 / 100000 : ℝ) * ((f4 w) * (f12 w)) + (3457 / 100000 : ℝ) * ((f5 w) * (f6 w))))) + (((8187 / 50000 : ℝ) * ((f5 w) * (f20 w)) + (6103 / 50000 : ℝ) * ((f6 w) * (f6 w))) + ((5047 / 100000 : ℝ) * ((f6 w) * (f20 w)) + ((9933 / 100000 : ℝ) * ((f6 w) * ((-(cut30 w)))) + (6621 / 50000 : ℝ) * ((f7 w) * (f7 w)))))) + ((((26847 / 100000 : ℝ) * ((f7 w) * (f9 w)) + (1067 / 12500 : ℝ) * ((f7 w) * (f10 w))) + ((27003 / 100000 : ℝ) * ((f7 w) * (f16 w)) + ((246 / 3125 : ℝ) * ((f7 w) * (f20 w)) + (943 / 100000 : ℝ) * ((f7 w) * (cut34 w))))) + (((4509 / 100000 : ℝ) * ((f9 w) * (f20 w)) + ((253 / 100000 : ℝ) * ((f10 w) * (f12 w)) + (17169 / 100000 : ℝ) * ((f10 w) * (f14 w)))) + ((2993 / 50000 : ℝ) * ((f10 w) * (f19 w)) + ((1209 / 6250 : ℝ) * ((f10 w) * (cut0 w)) + (7011 / 100000 : ℝ) * ((f12 w) * ((-(cut1 w))))))))) + (((((1401 / 100000 : ℝ) * ((f12 w) * ((-(cut30 w)))) + (2421 / 100000 : ℝ) * ((f14 w) * (f16 w))) + ((1647 / 100000 : ℝ) * ((f14 w) * (f20 w)) + ((13017 / 100000 : ℝ) * ((f14 w) * ((-(cut1 w)))) + (41 / 50000 : ℝ) * ((f15 w) * (f16 w))))) + (((10693 / 50000 : ℝ) * ((f16 w) * (f19 w)) + ((7013 / 100000 : ℝ) * ((f17 w) * (f19 w)) + (1327 / 50000 : ℝ) * ((f18 w) * (f19 w)))) + ((5039 / 100000 : ℝ) * ((f19 w) * (f19 w)) + ((12123 / 100000 : ℝ) * ((f19 w) * (cut34 w)) + (4107 / 12500 : ℝ) * ((f19 w) * ((-(cut35 w)))))))) + ((((2571 / 100000 : ℝ) * ((f20 w) * ((-(cut1 w)))) + (41 / 2000 : ℝ) * ((f20 w) * ((-(cut33 w))))) + ((5267 / 50000 : ℝ) * (((-(cut35 w))) * ((-(cut35 w)))) + ((7 / 100000 : ℝ) * (((((4 * (w 0) + ((-2) * (w 1) + 3 * (w 2))) + ((-3) * (w 3) + ((-(w 4)) + (-3) * (w 5)))) + ((4 * (w 6) + (2 * (w 7) + (-2) * (w 8))) + (2 * (w 10) + ((-3) * (w 11) + (-(w 12))))))) ^ 2) + (447 / 20000 : ℝ) * ((((w 0 + (w 2 + (-(w 3)))) + ((-(w 5)) + (w 6 + (-(w 11)))))) ^ 2)))) + (((277 / 1600000 : ℝ) * (w 0 * w 0) + ((3 / 20000 : ℝ) * (w 0 * w 1) + (253 / 800000 : ℝ) * (w 0 * w 2))) + ((73 / 800000 : ℝ) * (w 0 * w 3) + ((139 / 800000 : ℝ) * (w 0 * w 4) + (87 / 800000 : ℝ) * (w 0 * w 5)))))))) + (((((((71 / 200000 : ℝ) * (w 0 * w 6) + (223 / 800000 : ℝ) * (w 0 * w 7)) + ((113 / 800000 : ℝ) * (w 0 * w 8) + ((39 / 200000 : ℝ) * (w 0 * w 9) + (21 / 80000 : ℝ) * (w 0 * w 10)))) + (((79 / 800000 : ℝ) * (w 0 * w 11) + (67 / 400000 : ℝ) * (w 0 * w 12)) + ((203 / 1600000 : ℝ) * (w 1 * w 1) + ((1 / 6250 : ℝ) * (w 1 * w 2) + (51 / 200000 : ℝ) * (w 1 * w 3))))) + ((((83 / 400000 : ℝ) * (w 1 * w 4) + (101 / 400000 : ℝ) * (w 1 * w 5)) + ((111 / 800000 : ℝ) * (w 1 * w 6) + ((69 / 400000 : ℝ) * (w 1 * w 7) + (49 / 200000 : ℝ) * (w 1 * w 8)))) + (((159 / 800000 : ℝ) * (w 1 * w 9) + ((1 / 6400 : ℝ) * (w 1 * w 10) + (21 / 80000 : ℝ) * (w 1 * w 11))) + ((177 / 800000 : ℝ) * (w 1 * w 12) + ((229 / 1600000 : ℝ) * (w 2 * w 2) + (97 / 800000 : ℝ) * (w 2 * w 3)))))) + (((((147 / 800000 : ℝ) * (w 2 * w 4) + (103 / 800000 : ℝ) * (w 2 * w 5)) + ((63 / 200000 : ℝ) * (w 2 * w 6) + ((207 / 800000 : ℝ) * (w 2 * w 7) + (121 / 800000 : ℝ) * (w 2 * w 8)))) + (((39 / 200000 : ℝ) * (w 2 * w 9) + (21 / 80000 : ℝ) * (w 2 * w 10)) + ((111 / 800000 : ℝ) * (w 2 * w 11) + ((3 / 16000 : ℝ) * (w 2 * w 12) + (237 / 1600000 : ℝ) * (w 3 * w 3))))) + ((((18311 / 800000 : ℝ) * (w 3 * w 4) + (47 / 160000 : ℝ) * (w 3 * w 5)) + ((1 / 10000 : ℝ) * (w 3 * w 6) + ((123 / 800000 : ℝ) * (w 3 * w 7) + (41 / 160000 : ℝ) * (w 3 * w 8)))) + (((19 / 100000 : ℝ) * (w 3 * w 9) + ((71 / 400000 : ℝ) * (w 3 * w 10) + (47 / 160000 : ℝ) * (w 3 * w 11))) + ((97 / 400000 : ℝ) * (w 3 * w 12) + ((177 / 1600000 : ℝ) * (w 4 * w 4) + (189 / 800000 : ℝ) * (w 4 * w 5))))))) + ((((((69 / 400000 : ℝ) * (w 4 * w 6) + (149 / 800000 : ℝ) * (w 4 * w 7)) + ((7 / 32000 : ℝ) * (w 4 * w 8) + ((77 / 400000 : ℝ) * (w 4 * w 9) + (1 / 5000 : ℝ) * (w 4 * w 10)))) + (((189 / 800000 : ℝ) * (w 4 * w 11) + (9 / 40000 : ℝ) * (w 4 * w 12)) + ((217 / 1600000 : ℝ) * (w 5 * w 5) + ((7 / 80000 : ℝ) * (w 5 * w 6) + (121 / 800000 : ℝ) * (w 5 * w 7))))) + ((((203 / 800000 : ℝ) * (w 5 * w 8) + (87 / 400000 : ℝ) * (w 5 * w 9)) + ((31 / 200000 : ℝ) * (w 5 * w 10) + ((217 / 800000 : ℝ) * (w 5 * w 11) + (3 / 12500 : ℝ) * (w 5 * w 12)))) + (((11 / 64000 : ℝ) * (w 6 * w 6) + ((107 / 400000 : ℝ) * (w 6 * w 7) + (7 / 50000 : ℝ) * (w 6 * w 8))) + ((171 / 800000 : ℝ) * (w 6 * w 9) + ((209 / 800000 : ℝ) * (w 6 * w 10) + (7 / 80000 : ℝ) * (w 6 * w 11)))))) + (((((141 / 800000 : ℝ) * (w 6 * w 12) + (37 / 320000 : ℝ) * (w 7 * w 7)) + ((147 / 800000 : ℝ) * (w 7 * w 8) + ((87 / 400000 : ℝ) * (w 7 * w 9) + (49 / 200000 : ℝ) * (w 7 * w 10)))) + (((121 / 800000 : ℝ) * (w 7 * w 11) + ((19 / 100000 : ℝ) * (w 7 * w 12) + (189 / 1600000 : ℝ) * (w 8 * w 8))) + ((1 / 5000 : ℝ) * (w 8 * w 9) + ((67 / 400000 : ℝ) * (w 8 * w 10) + (39 / 160000 : ℝ) * (w 8 * w 11))))) + ((((89 / 400000 : ℝ) * (w 8 * w 12) + (163 / 1600000 : ℝ) * (w 9 * w 9)) + ((169 / 800000 : ℝ) * (w 9 * w 10) + ((87 / 400000 : ℝ) * (w 9 * w 11) + (33 / 160000 : ℝ) * (w 9 * w 12)))) + (((191 / 1600000 : ℝ) * (w 10 * w 10) + ((33 / 200000 : ℝ) * (w 10 * w 11) + (147 / 800000 : ℝ) * (w 10 * w 12))) + ((217 / 1600000 : ℝ) * (w 11 * w 11) + ((3 / 12500 : ℝ) * (w 11 * w 12) + (167 / 1600000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h1 h22))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h31)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h32)) (mul_nonneg (by norm_num) (mul_nonneg h2 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h21)) (mul_nonneg (by norm_num) (mul_nonneg h3 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h38)) (mul_nonneg (by norm_num) (mul_nonneg h3 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h16)) (mul_nonneg (by norm_num) (mul_nonneg h4 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h25)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h33)) (mul_nonneg (by norm_num) (mul_nonneg h4 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h14)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h15)) (mul_nonneg (by norm_num) (mul_nonneg h6 h22)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h30)) (mul_nonneg (by norm_num) (mul_nonneg h6 h33))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h34)) (mul_nonneg (by norm_num) (mul_nonneg h6 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h41)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h33)) (mul_nonneg (by norm_num) (mul_nonneg h12 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h15)) (mul_nonneg (by norm_num) (mul_nonneg h13 h16))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h13 h33)) (mul_nonneg (by norm_num) (mul_nonneg h13 h40)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h32)) (mul_nonneg (by norm_num) (mul_nonneg h15 h15))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h18)) (mul_nonneg (by norm_num) (mul_nonneg h15 h22))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (mul_nonneg (by norm_num) (mul_nonneg h15 h30)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h40)) (mul_nonneg (by norm_num) (mul_nonneg h16 h19)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h23)) (mul_nonneg (by norm_num) (mul_nonneg h16 h33))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h17 h25)) (mul_nonneg (by norm_num) (mul_nonneg h18 h19))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h18 h33)) (mul_nonneg (by norm_num) (mul_nonneg h19 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h38)) (mul_nonneg (by norm_num) (mul_nonneg h20 h20)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h22)) (mul_nonneg (by norm_num) (mul_nonneg h20 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h33)) (mul_nonneg (by norm_num) (mul_nonneg h20 h40))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h22 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h25)) (mul_nonneg (by norm_num) (mul_nonneg h23 h27)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h34)) (mul_nonneg (by norm_num) (mul_nonneg h25 h35))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h25 h38)) (mul_nonneg (by norm_num) (mul_nonneg h27 h29))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h35)) (mul_nonneg (by norm_num) (mul_nonneg h28 h29))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h30 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h32)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h41)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h35)) (mul_nonneg (by norm_num) (mul_nonneg h33 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h41 h41)) (add_nonneg square0 square1))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h1)) (mul_nonneg (by norm_num) (mul_nonneg h0 h2)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h4)) (mul_nonneg (by norm_num) (mul_nonneg h0 h5))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h9)) (mul_nonneg (by norm_num) (mul_nonneg h0 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h2)) (mul_nonneg (by norm_num) (mul_nonneg h1 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h7)) (mul_nonneg (by norm_num) (mul_nonneg h1 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h10)) (mul_nonneg (by norm_num) (mul_nonneg h1 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (mul_nonneg (by norm_num) (mul_nonneg h2 h3))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h4)) (mul_nonneg (by norm_num) (mul_nonneg h2 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (mul_nonneg (by norm_num) (mul_nonneg h2 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h9)) (mul_nonneg (by norm_num) (mul_nonneg h2 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (mul_nonneg (by norm_num) (mul_nonneg h3 h3)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h4)) (mul_nonneg (by norm_num) (mul_nonneg h3 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (mul_nonneg (by norm_num) (mul_nonneg h3 h8))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (mul_nonneg (by norm_num) (mul_nonneg h3 h11)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (mul_nonneg (by norm_num) (mul_nonneg h4 h5)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h6)) (mul_nonneg (by norm_num) (mul_nonneg h4 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (mul_nonneg (by norm_num) (mul_nonneg h4 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h11)) (mul_nonneg (by norm_num) (mul_nonneg h4 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (mul_nonneg (by norm_num) (mul_nonneg h5 h7)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h8)) (mul_nonneg (by norm_num) (mul_nonneg h5 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (mul_nonneg (by norm_num) (mul_nonneg h5 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (mul_nonneg (by norm_num) (mul_nonneg h6 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (mul_nonneg (by norm_num) (mul_nonneg h6 h11))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h12)) (mul_nonneg (by norm_num) (mul_nonneg h7 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (mul_nonneg (by norm_num) (mul_nonneg h7 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut1, cut12, cut13, cut30, cut33, cut34, cut35, take040_0, take040_1, take040_2, take040_3, take040_4, take040_5, take040_6, take040_7, take040_8, take040_9, take040_10] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take040_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take040_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take040_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take040_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take040_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take040_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take040_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take040_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take040_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take040_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take040_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10]
#print axioms cell040
end E128Session82f0.QFull
