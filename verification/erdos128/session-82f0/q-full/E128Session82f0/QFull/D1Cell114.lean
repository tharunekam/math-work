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

def take114_0 (w : W) : W := fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => w 3
  | 4 => w 4
  | 5 => w 5
  | 6 => w 6
  | 7 => w 7
  | 8 => 0
  | 9 => 0
  | 10 => w 10
  | 11 => 0
  | _ => mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))

def take114_1 (w : W) : W := fun i => match i.val with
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

def take114_2 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))
  | 8 => 0
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => 0

def take114_3 (w : W) : W := fun i => match i.val with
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

def take114_4 (w : W) : W := fun i => match i.val with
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

def take114_5 (w : W) : W := fun i => match i.val with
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

def take114_6 (w : W) : W := fun i => match i.val with
  | 0 => w 0
  | 1 => w 1
  | 2 => w 2
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => w 8
  | 9 => w 9
  | 10 => 0
  | 11 => w 11
  | _ => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))

def take114_7 (w : W) : W := fun i => match i.val with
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

def take114_8 (w : W) : W := fun i => match i.val with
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

def take114_9 (w : W) : W := fun i => match i.val with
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

def take114_10 (w : W) : W := fun i => match i.val with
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
  | 10 => 0
  | 11 => mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))
  | _ => w 12

def take114_11 (w : W) : W := fun i => match i.val with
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

def take114_12 (w : W) : W := fun i => match i.val with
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

def take114_13 (w : W) : W := fun i => match i.val with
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

def take114_14 (w : W) : W := fun i => match i.val with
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

theorem cell114 (w : W) (hw : ∀ i, 0 ≤ w i)
    (_h13 : 0 ≤ f0 w)
    (h14 : 0 ≤ f1 w)
    (h15 : 0 ≤ f2 w)
    (h16 : 0 ≤ f3 w)
    (h17 : 0 ≤ f4 w)
    (h18 : 0 ≤ f5 w)
    (h19 : 0 ≤ f6 w)
    (h20 : 0 ≤ f7 w)
    (_h21 : 0 ≤ f8 w)
    (h22 : 0 ≤ f9 w)
    (h23 : 0 ≤ f10 w)
    (_h24 : 0 ≤ f11 w)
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
    (h35 : 0 ≤ (-(cut45 w)))
    (_h36 : 0 ≤ (-(cut76 w)))
    (h37 : 0 ≤ cut84 w)
    (_h38 : 0 ≤ (-(cut85 w)))
    (h39 : 0 ≤ (-(cut88 w)))
    (h40 : 0 ≤ (-(cut107 w)))
    (h41 : 0 ≤ cut115 w)
    (h42 : 0 ≤ cut116 w)
    (h43 : 0 ≤ cut117 w) : Good w := by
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
  have lo0 : 0 ≤ mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10))) := by
    calc
      0 ≤ (((1 / 2 : ℝ) * (f1 w) + ((1 / 2 : ℝ) * (f3 w) + (1 / 2 : ℝ) * (f5 w))) + ((1 / 2 : ℝ) * (f6 w) + ((1 / 2 : ℝ) * ((-(cut88 w))) + (1 / 2 : ℝ) * (w 2)))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi0 : 0 ≤ w 12 - (mass w / 2 - ((w 3 + (w 4 + w 5)) + (w 6 + (w 7 + w 10)))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap0 : ∀ i, 0 ≤ take114_0 w i ∧ take114_0 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo0, sub_nonneg.mp hi0⟩
  have mass0 : mass (take114_0 w) = mass w / 2 := by
    norm_num [mass, take114_0] ; ring
  have lo1 : 0 ≤ mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f7 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi1 : 0 ≤ w 9 - (mass w / 2 - ((w 4 + w 5) + (w 6 + (w 7 + w 11)))) := by
    calc
      0 ≤ cut117 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap1 : ∀ i, 0 ≤ take114_1 w i ∧ take114_1 w i ≤ w i := by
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
  have mass1 : mass (take114_1 w) = mass w / 2 := by
    norm_num [mass, take114_1] ; ring
  have lo2 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11))) := by
    calc
      0 ≤ (cut116 w + w 8) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi2 : 0 ≤ w 7 - (mass w / 2 - ((w 0 + w 1) + (w 2 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((-(cut88 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap2 : ∀ i, 0 ≤ take114_2 w i ∧ take114_2 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo2, sub_nonneg.mp hi2⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass2 : mass (take114_2 w) = mass w / 2 := by
    norm_num [mass, take114_2] ; ring
  have lo3 : 0 ≤ mass w / 2 - ((w 1 + w 7) + (w 9 + w 11)) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi3 : 0 ≤ w 2 - (mass w / 2 - ((w 1 + w 7) + (w 9 + w 11))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap3 : ∀ i, 0 ≤ take114_3 w i ∧ take114_3 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo3, sub_nonneg.mp hi3⟩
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
  have mass3 : mass (take114_3 w) = mass w / 2 := by
    norm_num [mass, take114_3] ; ring
  have lo4 : 0 ≤ mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi4 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + w 6) + (w 7 + (w 9 + w 11)))) := by
    calc
      0 ≤ cut117 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap4 : ∀ i, 0 ≤ take114_4 w i ∧ take114_4 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass4 : mass (take114_4 w) = mass w / 2 := by
    norm_num [mass, take114_4] ; ring
  have lo5 : 0 ≤ mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi5 : 0 ≤ w 6 - (mass w / 2 - ((w 0 + w 1) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ (-(cut45 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap5 : ∀ i, 0 ≤ take114_5 w i ∧ take114_5 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo5, sub_nonneg.mp hi5⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass5 : mass (take114_5 w) = mass w / 2 := by
    norm_num [mass, take114_5] ; ring
  have lo6 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11))) := by
    calc
      0 ≤ cut116 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi6 : 0 ≤ w 12 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 8 + (w 9 + w 11)))) := by
    calc
      0 ≤ ((f2 w + (f5 w + f10 w)) + ((f13 w + (-(cut88 w))) + ((-(cut107 w)) + w 0))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap6 : ∀ i, 0 ≤ take114_6 w i ∧ take114_6 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo6, sub_nonneg.mp hi6⟩
  have mass6 : mass (take114_6 w) = mass w / 2 := by
    norm_num [mass, take114_6] ; ring
  have lo7 : 0 ≤ mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi7 : 0 ≤ w 4 - (mass w / 2 - ((w 5 + (w 6 + w 7)) + (w 8 + (w 10 + w 11)))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap7 : ∀ i, 0 ≤ take114_7 w i ∧ take114_7 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo7, sub_nonneg.mp hi7⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass7 : mass (take114_7 w) = mass w / 2 := by
    norm_num [mass, take114_7] ; ring
  have lo8 : 0 ≤ mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi8 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 5 + w 6)) + ((w 7 + w 8) + (w 10 + w 11)))) := by
    calc
      0 ≤ (cut84 w + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap8 : ∀ i, 0 ≤ take114_8 w i ∧ take114_8 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo8, sub_nonneg.mp hi8⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
  have mass8 : mass (take114_8 w) = mass w / 2 := by
    norm_num [mass, take114_8] ; ring
  have lo9 : 0 ≤ mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12))) := by
    calc
      0 ≤ ((f2 w + f7 w) + (f13 w + f18 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi9 : 0 ≤ w 9 - (mass w / 2 - ((w 1 + w 2) + (w 3 + (w 4 + w 12)))) := by
    calc
      0 ≤ (-(cut107 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap9 : ∀ i, 0 ≤ take114_9 w i ∧ take114_9 w i ≤ w i := by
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
  have mass9 : mass (take114_9 w) = mass w / 2 := by
    norm_num [mass, take114_9] ; ring
  have lo10 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12))) := by
    calc
      0 ≤ (-(cut76 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi10 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 8 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap10 : ∀ i, 0 ≤ take114_10 w i ∧ take114_10 w i ≤ w i := by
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
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨lo10, sub_nonneg.mp hi10⟩
    · exact ⟨hw _, le_rfl⟩
  have mass10 : mass (take114_10 w) = mass w / 2 := by
    norm_num [mass, take114_10] ; ring
  have lo11 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12))) := by
    calc
      0 ≤ cut84 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi11 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + (w 3 + (w 9 + w 12)))) := by
    calc
      0 ≤ ((-(cut107 w)) + w 0) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap11 : ∀ i, 0 ≤ take114_11 w i ∧ take114_11 w i ≤ w i := by
    intro i
    fin_cases i
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨lo11, sub_nonneg.mp hi11⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨le_rfl, hw _⟩
    · exact ⟨hw _, le_rfl⟩
  have mass11 : mass (take114_11 w) = mass w / 2 := by
    norm_num [mass, take114_11] ; ring
  have lo12 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut117 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi12 : 0 ≤ w 4 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f6 w) + (f10 w + f19 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap12 : ∀ i, 0 ≤ take114_12 w i ∧ take114_12 w i ≤ w i := by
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
  have mass12 : mass (take114_12 w) = mass w / 2 := by
    norm_num [mass, take114_12] ; ring
  have lo13 : 0 ≤ mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ cut117 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi13 : 0 ≤ w 11 - (mass w / 2 - ((w 0 + (w 1 + w 2)) + ((w 3 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ ((f2 w + f5 w) + (f10 w + (f19 w + w 10))) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap13 : ∀ i, 0 ≤ take114_13 w i ∧ take114_13 w i ≤ w i := by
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
  have mass13 : mass (take114_13 w) = mass w / 2 := by
    norm_num [mass, take114_13] ; ring
  have lo14 : 0 ≤ mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12))) := by
    calc
      0 ≤ (-(cut88 w)) := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have hi14 : 0 ≤ w 2 - (mass w / 2 - (((w 0 + w 3) + (w 4 + w 5)) + ((w 6 + w 8) + (w 10 + w 12)))) := by
    calc
      0 ≤ cut115 w := by positivity
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117] ; ring
  have cap14 : ∀ i, 0 ≤ take114_14 w i ∧ take114_14 w i ≤ w i := by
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
  have mass14 : mass (take114_14 w) = mass w / 2 := by
    norm_num [mass, take114_14] ; ring
  have square0 : 0 ≤ (13 / 20000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + 7 * (w 2))) + ((-8) * (w 3) + (2 * (w 4) + (-3) * (w 5)))) + ((7 * (w 6) + (w 7 + (-4) * (w 8))) + ((-(w 9)) + ((-4) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square1 : 0 ≤ (857 / 1000000 : ℝ) * ((((w 0 + (2 * (w 2) + (-2) * (w 3))) + (((-(w 5)) + 2 * (w 6)) + ((-(w 8)) + (-(w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square2 : 0 ≤ (153 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (5 * (w 2) + ((-6) * (w 3) + w 4))) + (((-2) * (w 5) + (5 * (w 6) + (-3) * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + w 12))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square3 : 0 ≤ (6383 / 500000 : ℝ) * ((((w 3 + (-(w 4))) + ((-(w 6)) + (w 10 + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square4 : 0 ≤ (53 / 100000 : ℝ) * (((((2 * (w 0) + ((-8) * (w 1) + (-4) * (w 2))) + ((-5) * (w 3) + (3 * (w 4) + 7 * (w 6)))) + (((-2) * (w 7) + ((-(w 8)) + 5 * (w 9))) + ((-6) * (w 10) + (5 * (w 11) + (-2) * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square5 : 0 ≤ (4391 / 1000000 : ℝ) * ((((2 * (w 2) + (w 5 + w 6)) + (((-2) * (w 7) + (-(w 8))) + ((-(w 10)) + w 12)))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square6 : 0 ≤ (1153 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-(w 2)) + ((-3) * (w 3) + 2 * (w 4)))) + (((-(w 5)) + (w 6 + w 7)) + ((-2) * (w 8) + (w 10 + (-3) * (w 11)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have square7 : 0 ≤ (613 / 1000000 : ℝ) * (((((w 0 + (8 * (w 1) + 7 * (w 2))) + (6 * (w 3) + (5 * (w 5) + (-2) * (w 6)))) + (((-4) * (w 7) + ((-7) * (w 8) + (-8) * (w 9))) + ((-7) * (w 10) + ((-3) * (w 11) + 7 * (w 12)))))) ^ 2) := by
    exact (mul_nonneg (by norm_num) (sq_nonneg _))
  have average : 0 ≤ (mass w)^2 / 25 - ((((107427 / 500000 : ℝ) * (energy (take114_0 w)) + ((1421 / 12500 : ℝ) * (energy (take114_1 w)) + (40119 / 1000000 : ℝ) * (energy (take114_2 w)))) + (((751 / 125000 : ℝ) * (energy (take114_3 w)) + (25853 / 500000 : ℝ) * (energy (take114_4 w))) + ((7209 / 62500 : ℝ) * (energy (take114_5 w)) + (42461 / 500000 : ℝ) * (energy (take114_6 w))))) + ((((43639 / 1000000 : ℝ) * (energy (take114_7 w)) + (66843 / 1000000 : ℝ) * (energy (take114_8 w))) + ((8849 / 125000 : ℝ) * (energy (take114_9 w)) + (20363 / 1000000 : ℝ) * (energy (take114_10 w)))) + (((29889 / 1000000 : ℝ) * (energy (take114_11 w)) + (129587 / 1000000 : ℝ) * (energy (take114_12 w))) + ((3203 / 1000000 : ℝ) * (energy (take114_13 w)) + (9051 / 1000000 : ℝ) * (energy (take114_14 w)))))) := by
    calc
      0 ≤ ((((((((53943 / 1000000 : ℝ) * ((w 0) * (f1 w)) + (26697 / 250000 : ℝ) * ((w 0) * (f6 w))) + ((152003 / 1000000 : ℝ) * ((w 0) * (f10 w)) + ((28859 / 125000 : ℝ) * ((w 0) * (f19 w)) + (16191 / 250000 : ℝ) * ((w 0) * (f20 w))))) + (((147 / 6250 : ℝ) * ((w 0) * ((-(cut88 w)))) + (68993 / 1000000 : ℝ) * ((w 0) * ((-(cut107 w))))) + ((20331 / 500000 : ℝ) * ((w 1) * (f2 w)) + ((225737 / 1000000 : ℝ) * ((w 3) * ((-(cut88 w)))) + (4058 / 15625 : ℝ) * ((w 4) * (f2 w)))))) + ((((17301 / 250000 : ℝ) * ((w 5) * (f5 w)) + (71179 / 1000000 : ℝ) * ((w 5) * (f7 w))) + ((50777 / 1000000 : ℝ) * ((w 5) * (f10 w)) + ((4663 / 31250 : ℝ) * ((w 5) * (f14 w)) + (29037 / 1000000 : ℝ) * ((w 5) * (f18 w))))) + (((2897 / 62500 : ℝ) * ((w 5) * (f20 w)) + (153617 / 1000000 : ℝ) * ((w 5) * ((-(cut45 w))))) + ((29441 / 250000 : ℝ) * ((w 5) * (cut116 w)) + ((16639 / 1000000 : ℝ) * ((w 5) * (cut117 w)) + (73977 / 500000 : ℝ) * ((f1 w) * (f14 w))))))) + (((((2117 / 25000 : ℝ) * ((f1 w) * (f20 w)) + (35513 / 1000000 : ℝ) * ((f1 w) * (cut116 w))) + ((456103 / 1000000 : ℝ) * ((f2 w) * (f3 w)) + ((34013 / 1000000 : ℝ) * ((f2 w) * (f4 w)) + (97611 / 1000000 : ℝ) * ((f2 w) * (f7 w))))) + (((126089 / 500000 : ℝ) * ((f2 w) * (f9 w)) + (26069 / 500000 : ℝ) * ((f2 w) * (f10 w))) + ((6747 / 500000 : ℝ) * ((f2 w) * (f16 w)) + ((84569 / 125000 : ℝ) * ((f2 w) * (f18 w)) + (207301 / 1000000 : ℝ) * ((f2 w) * (cut84 w)))))) + ((((15351 / 250000 : ℝ) * ((f2 w) * ((-(cut88 w)))) + (110001 / 500000 : ℝ) * ((f2 w) * (cut115 w))) + ((2841 / 100000 : ℝ) * ((f2 w) * (cut116 w)) + ((83429 / 500000 : ℝ) * ((f3 w) * (f19 w)) + (2189 / 62500 : ℝ) * ((f5 w) * (f14 w))))) + (((101157 / 1000000 : ℝ) * ((f6 w) * (f6 w)) + ((95267 / 1000000 : ℝ) * ((f6 w) * (f7 w)) + (132353 / 500000 : ℝ) * ((f6 w) * (f18 w)))) + ((40033 / 500000 : ℝ) * ((f6 w) * (f20 w)) + ((1603 / 500000 : ℝ) * ((f6 w) * ((-(cut88 w)))) + (104631 / 1000000 : ℝ) * ((f6 w) * ((-(cut107 w)))))))))) + ((((((2617 / 1000000 : ℝ) * ((f7 w) * (f10 w)) + (9851 / 25000 : ℝ) * ((f7 w) * (f19 w))) + ((152367 / 1000000 : ℝ) * ((f7 w) * ((-(cut88 w)))) + ((25589 / 500000 : ℝ) * ((f10 w) * (f13 w)) + (184019 / 1000000 : ℝ) * ((f10 w) * (f18 w))))) + (((13411 / 125000 : ℝ) * ((f10 w) * (f20 w)) + (444871 / 1000000 : ℝ) * ((f10 w) * (cut116 w))) + ((2483 / 62500 : ℝ) * ((f13 w) * (f14 w)) + ((28509 / 1000000 : ℝ) * ((f13 w) * (f20 w)) + (60867 / 500000 : ℝ) * ((f14 w) * ((-(cut88 w)))))))) + ((((53641 / 1000000 : ℝ) * ((f14 w) * (cut117 w)) + (25919 / 1000000 : ℝ) * ((f15 w) * (f18 w))) + ((71 / 100000 : ℝ) * ((f15 w) * (cut116 w)) + ((24563 / 125000 : ℝ) * ((f16 w) * (f19 w)) + (476293 / 1000000 : ℝ) * ((f18 w) * (f19 w))))) + (((164681 / 1000000 : ℝ) * ((f18 w) * (cut84 w)) + (61 / 250000 : ℝ) * ((f18 w) * ((-(cut107 w))))) + ((3249 / 500000 : ℝ) * ((f19 w) * ((-(cut45 w)))) + ((52189 / 500000 : ℝ) * ((f19 w) * ((-(cut107 w)))) + (33829 / 200000 : ℝ) * ((f19 w) * (cut116 w))))))) + (((((102423 / 1000000 : ℝ) * ((f20 w) * ((-(cut88 w)))) + (56651 / 1000000 : ℝ) * (((-(cut45 w))) * ((-(cut88 w))))) + ((11557 / 250000 : ℝ) * ((cut84 w) * (cut116 w)) + ((2937 / 100000 : ℝ) * (((-(cut107 w))) * ((-(cut107 w)))) + (2241 / 200000 : ℝ) * ((cut116 w) * (cut116 w))))) + (((13 / 20000 : ℝ) * (((((4 * (w 0) + ((-(w 1)) + 7 * (w 2))) + ((-8) * (w 3) + (2 * (w 4) + (-3) * (w 5)))) + ((7 * (w 6) + (w 7 + (-4) * (w 8))) + ((-(w 9)) + ((-4) * (w 11) + w 12))))) ^ 2) + (857 / 1000000 : ℝ) * ((((w 0 + (2 * (w 2) + (-2) * (w 3))) + (((-(w 5)) + 2 * (w 6)) + ((-(w 8)) + (-(w 11)))))) ^ 2)) + ((153 / 1000000 : ℝ) * (((((3 * (w 0) + (-(w 1))) + (5 * (w 2) + ((-6) * (w 3) + w 4))) + (((-2) * (w 5) + (5 * (w 6) + (-3) * (w 8))) + ((-(w 9)) + ((-3) * (w 11) + w 12))))) ^ 2) + ((6383 / 500000 : ℝ) * ((((w 3 + (-(w 4))) + ((-(w 6)) + (w 10 + w 12)))) ^ 2) + (53 / 100000 : ℝ) * (((((2 * (w 0) + ((-8) * (w 1) + (-4) * (w 2))) + ((-5) * (w 3) + (3 * (w 4) + 7 * (w 6)))) + (((-2) * (w 7) + ((-(w 8)) + 5 * (w 9))) + ((-6) * (w 10) + (5 * (w 11) + (-2) * (w 12)))))) ^ 2))))) + ((((4391 / 1000000 : ℝ) * ((((2 * (w 2) + (w 5 + w 6)) + (((-2) * (w 7) + (-(w 8))) + ((-(w 10)) + w 12)))) ^ 2) + (1153 / 1000000 : ℝ) * (((((w 0 + 2 * (w 1)) + ((-(w 2)) + ((-3) * (w 3) + 2 * (w 4)))) + (((-(w 5)) + (w 6 + w 7)) + ((-2) * (w 8) + (w 10 + (-3) * (w 11)))))) ^ 2)) + ((613 / 1000000 : ℝ) * (((((w 0 + (8 * (w 1) + 7 * (w 2))) + (6 * (w 3) + (5 * (w 5) + (-2) * (w 6)))) + (((-4) * (w 7) + ((-7) * (w 8) + (-8) * (w 9))) + ((-7) * (w 10) + ((-3) * (w 11) + 7 * (w 12)))))) ^ 2) + ((2506923 / 64000000 : ℝ) * (w 0 * w 0) + (4639 / 32000000 : ℝ) * (w 0 * w 1)))) + (((349871 / 6400000 : ℝ) * (w 0 * w 2) + ((1011 / 6400000 : ℝ) * (w 0 * w 3) + (4679 / 32000000 : ℝ) * (w 0 * w 4))) + ((4951 / 32000000 : ℝ) * (w 0 * w 5) + ((4611 / 32000000 : ℝ) * (w 0 * w 6) + (4459 / 32000000 : ℝ) * (w 0 * w 7)))))))) + (((((((4551 / 32000000 : ℝ) * (w 0 * w 8) + (4647 / 32000000 : ℝ) * (w 0 * w 9)) + ((4283 / 32000000 : ℝ) * (w 0 * w 10) + ((4887 / 32000000 : ℝ) * (w 0 * w 11) + (4803 / 32000000 : ℝ) * (w 0 * w 12)))) + (((7379 / 64000000 : ℝ) * (w 1 * w 1) + (6847 / 32000000 : ℝ) * (w 1 * w 2)) + ((6739 / 32000000 : ℝ) * (w 1 * w 3) + ((4219 / 32000000 : ℝ) * (w 1 * w 4) + (1167 / 6400000 : ℝ) * (w 1 * w 5))))) + ((((3351 / 32000000 : ℝ) * (w 1 * w 6) + (3967 / 32000000 : ℝ) * (w 1 * w 7)) + ((3291 / 32000000 : ℝ) * (w 1 * w 8) + ((447 / 6400000 : ℝ) * (w 1 * w 9) + (3791 / 32000000 : ℝ) * (w 1 * w 10)))) + (((3499 / 32000000 : ℝ) * (w 1 * w 11) + (6519 / 32000000 : ℝ) * (w 1 * w 12)) + ((5867 / 64000000 : ℝ) * (w 2 * w 2) + ((6527 / 32000000 : ℝ) * (w 2 * w 3) + (4423 / 32000000 : ℝ) * (w 2 * w 4)))))) + (((((5751 / 32000000 : ℝ) * (w 2 * w 5) + (3459 / 32000000 : ℝ) * (w 2 * w 6)) + ((4043 / 32000000 : ℝ) * (w 2 * w 7) + ((3591 / 32000000 : ℝ) * (w 2 * w 8) + (2823 / 32000000 : ℝ) * (w 2 * w 9)))) + (((3771 / 32000000 : ℝ) * (w 2 * w 10) + (779 / 6400000 : ℝ) * (w 2 * w 11)) + ((6083 / 32000000 : ℝ) * (w 2 * w 12) + ((1079 / 12800000 : ℝ) * (w 3 * w 3) + (4699 / 32000000 : ℝ) * (w 3 * w 4))))) + ((((5259 / 32000000 : ℝ) * (w 3 * w 5) + (843 / 6400000 : ℝ) * (w 3 * w 6)) + ((4319 / 32000000 : ℝ) * (w 3 * w 7) + ((3227 / 32000000 : ℝ) * (w 3 * w 8) + (23 / 256000 : ℝ) * (w 3 * w 9)))) + (((4079 / 32000000 : ℝ) * (w 3 * w 10) + ((3339 / 32000000 : ℝ) * (w 3 * w 11) + (6071 / 32000000 : ℝ) * (w 3 * w 12))) + ((4707 / 64000000 : ℝ) * (w 4 * w 4) + ((4819 / 32000000 : ℝ) * (w 4 * w 5) + (979 / 6400000 : ℝ) * (w 4 * w 6))))))) + ((((((4551 / 32000000 : ℝ) * (w 4 * w 7) + (967 / 6400000 : ℝ) * (w 4 * w 8)) + ((4931 / 32000000 : ℝ) * (w 4 * w 9) + ((4311 / 32000000 : ℝ) * (w 4 * w 10) + (5139 / 32000000 : ℝ) * (w 4 * w 11)))) + (((4479 / 32000000 : ℝ) * (w 4 * w 12) + (1063 / 12800000 : ℝ) * (w 5 * w 5)) + ((4559 / 32000000 : ℝ) * (w 5 * w 6) + ((843 / 6400000 : ℝ) * (w 5 * w 7) + (3539 / 32000000 : ℝ) * (w 5 * w 8))))) + ((((3507 / 32000000 : ℝ) * (w 5 * w 9) + (3687 / 32000000 : ℝ) * (w 5 * w 10)) + ((4131 / 32000000 : ℝ) * (w 5 * w 11) + ((5647 / 32000000 : ℝ) * (w 5 * w 12) + (5211 / 64000000 : ℝ) * (w 6 * w 6)))) + (((4643 / 32000000 : ℝ) * (w 6 * w 7) + ((1043 / 6400000 : ℝ) * (w 6 * w 8) + (5727 / 32000000 : ℝ) * (w 6 * w 9))) + ((4339 / 32000000 : ℝ) * (w 6 * w 10) + ((5711 / 32000000 : ℝ) * (w 6 * w 11) + (3931 / 32000000 : ℝ) * (w 6 * w 12)))))) + (((((5099 / 64000000 : ℝ) * (w 7 * w 7) + (223 / 1280000 : ℝ) * (w 7 * w 8)) + ((5447 / 32000000 : ℝ) * (w 7 * w 9) + ((1119 / 6400000 : ℝ) * (w 7 * w 10) + (4983 / 32000000 : ℝ) * (w 7 * w 11)))) + (((3971 / 32000000 : ℝ) * (w 7 * w 12) + (1159 / 12800000 : ℝ) * (w 8 * w 8)) + ((6179 / 32000000 : ℝ) * (w 8 * w 9) + ((6167 / 32000000 : ℝ) * (w 8 * w 10) + (4883 / 32000000 : ℝ) * (w 8 * w 11))))) + ((((3391 / 32000000 : ℝ) * (w 8 * w 12) + (6883 / 64000000 : ℝ) * (w 9 * w 9)) + ((1163 / 6400000 : ℝ) * (w 9 * w 10) + ((1143 / 6400000 : ℝ) * (w 9 * w 11) + (2943 / 32000000 : ℝ) * (w 9 * w 12)))) + (((6603 / 64000000 : ℝ) * (w 10 * w 10) + ((4903 / 32000000 : ℝ) * (w 10 * w 11) + (3539 / 32000000 : ℝ) * (w 10 * w 12))) + ((4931 / 64000000 : ℝ) * (w 11 * w 11) + ((803 / 6400000 : ℝ) * (w 11 * w 12) + (6107 / 64000000 : ℝ) * (w 12 * w 12))))))))) := by
        exact (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h14)) (mul_nonneg (by norm_num) (mul_nonneg h0 h19))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h32)) (mul_nonneg (by norm_num) (mul_nonneg h0 h33))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h39)) (mul_nonneg (by norm_num) (mul_nonneg h0 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h15)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h39)) (mul_nonneg (by norm_num) (mul_nonneg h4 h15)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h18)) (mul_nonneg (by norm_num) (mul_nonneg h5 h20))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h23)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h27)) (mul_nonneg (by norm_num) (mul_nonneg h5 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h33)) (mul_nonneg (by norm_num) (mul_nonneg h5 h35))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h43)) (mul_nonneg (by norm_num) (mul_nonneg h14 h27))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h14 h33)) (mul_nonneg (by norm_num) (mul_nonneg h14 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h16)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h17)) (mul_nonneg (by norm_num) (mul_nonneg h15 h20))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h22)) (mul_nonneg (by norm_num) (mul_nonneg h15 h23))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h29)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h31)) (mul_nonneg (by norm_num) (mul_nonneg h15 h37)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h39)) (mul_nonneg (by norm_num) (mul_nonneg h15 h41))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h15 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h16 h32)) (mul_nonneg (by norm_num) (mul_nonneg h18 h27))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h19)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h20)) (mul_nonneg (by norm_num) (mul_nonneg h19 h31)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h33)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h19 h39)) (mul_nonneg (by norm_num) (mul_nonneg h19 h40)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h23)) (mul_nonneg (by norm_num) (mul_nonneg h20 h32))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h20 h39)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h26)) (mul_nonneg (by norm_num) (mul_nonneg h23 h31))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h23 h33)) (mul_nonneg (by norm_num) (mul_nonneg h23 h42))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h27)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h26 h33)) (mul_nonneg (by norm_num) (mul_nonneg h27 h39)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h27 h43)) (mul_nonneg (by norm_num) (mul_nonneg h28 h31))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h28 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h29 h32)) (mul_nonneg (by norm_num) (mul_nonneg h31 h32))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h31 h37)) (mul_nonneg (by norm_num) (mul_nonneg h31 h40))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h35)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h32 h40)) (mul_nonneg (by norm_num) (mul_nonneg h32 h42))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h33 h39)) (mul_nonneg (by norm_num) (mul_nonneg h35 h39))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h37 h42)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h40 h40)) (mul_nonneg (by norm_num) (mul_nonneg h42 h42))))) (add_nonneg (add_nonneg square0 square1) (add_nonneg square2 (add_nonneg square3 square4)))) (add_nonneg (add_nonneg (add_nonneg square5 square6) (add_nonneg square7 (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h0)) (mul_nonneg (by norm_num) (mul_nonneg h0 h1))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h3)) (mul_nonneg (by norm_num) (mul_nonneg h0 h4)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h5)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h6)) (mul_nonneg (by norm_num) (mul_nonneg h0 h7))))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h8)) (mul_nonneg (by norm_num) (mul_nonneg h0 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0 h11)) (mul_nonneg (by norm_num) (mul_nonneg h0 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h1)) (mul_nonneg (by norm_num) (mul_nonneg h1 h2))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h3)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h4)) (mul_nonneg (by norm_num) (mul_nonneg h1 h5)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h6)) (mul_nonneg (by norm_num) (mul_nonneg h1 h7))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h8)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h9)) (mul_nonneg (by norm_num) (mul_nonneg h1 h10))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h1 h11)) (mul_nonneg (by norm_num) (mul_nonneg h1 h12))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h2)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h3)) (mul_nonneg (by norm_num) (mul_nonneg h2 h4))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h5)) (mul_nonneg (by norm_num) (mul_nonneg h2 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h8)) (mul_nonneg (by norm_num) (mul_nonneg h2 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h10)) (mul_nonneg (by norm_num) (mul_nonneg h2 h11))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h2 h12)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h3)) (mul_nonneg (by norm_num) (mul_nonneg h3 h4)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h5)) (mul_nonneg (by norm_num) (mul_nonneg h3 h6))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h8)) (mul_nonneg (by norm_num) (mul_nonneg h3 h9))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h3 h11)) (mul_nonneg (by norm_num) (mul_nonneg h3 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h4)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h5)) (mul_nonneg (by norm_num) (mul_nonneg h4 h6)))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h7)) (mul_nonneg (by norm_num) (mul_nonneg h4 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h10)) (mul_nonneg (by norm_num) (mul_nonneg h4 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h4 h12)) (mul_nonneg (by norm_num) (mul_nonneg h5 h5))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h6)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h7)) (mul_nonneg (by norm_num) (mul_nonneg h5 h8)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h9)) (mul_nonneg (by norm_num) (mul_nonneg h5 h10))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h5 h12)) (mul_nonneg (by norm_num) (mul_nonneg h6 h6))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h7)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h8)) (mul_nonneg (by norm_num) (mul_nonneg h6 h9)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h6 h11)) (mul_nonneg (by norm_num) (mul_nonneg h6 h12))))))) (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h7)) (mul_nonneg (by norm_num) (mul_nonneg h7 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h10)) (mul_nonneg (by norm_num) (mul_nonneg h7 h11))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h7 h12)) (mul_nonneg (by norm_num) (mul_nonneg h8 h8))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h9)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h10)) (mul_nonneg (by norm_num) (mul_nonneg h8 h11)))))) (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h8 h12)) (mul_nonneg (by norm_num) (mul_nonneg h9 h9))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h9 h11)) (mul_nonneg (by norm_num) (mul_nonneg h9 h12))))) (add_nonneg (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h10)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h10 h11)) (mul_nonneg (by norm_num) (mul_nonneg h10 h12)))) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h11)) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg h11 h12)) (mul_nonneg (by norm_num) (mul_nonneg h12 h12))))))))))
      _ = _ := by
        norm_num [mass, energy, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19, f20, cut0, cut45, cut76, cut84, cut85, cut88, cut107, cut115, cut116, cut117, take114_0, take114_1, take114_2, take114_3, take114_4, take114_5, take114_6, take114_7, take114_8, take114_9, take114_10, take114_11, take114_12, take114_13, take114_14] ; ring
  by_contra fail
  have bad0 : (mass w)^2 / 25 < energy (take114_0 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap0, mass0, h⟩)
  have bad1 : (mass w)^2 / 25 < energy (take114_1 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap1, mass1, h⟩)
  have bad2 : (mass w)^2 / 25 < energy (take114_2 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap2, mass2, h⟩)
  have bad3 : (mass w)^2 / 25 < energy (take114_3 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap3, mass3, h⟩)
  have bad4 : (mass w)^2 / 25 < energy (take114_4 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap4, mass4, h⟩)
  have bad5 : (mass w)^2 / 25 < energy (take114_5 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap5, mass5, h⟩)
  have bad6 : (mass w)^2 / 25 < energy (take114_6 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap6, mass6, h⟩)
  have bad7 : (mass w)^2 / 25 < energy (take114_7 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap7, mass7, h⟩)
  have bad8 : (mass w)^2 / 25 < energy (take114_8 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap8, mass8, h⟩)
  have bad9 : (mass w)^2 / 25 < energy (take114_9 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap9, mass9, h⟩)
  have bad10 : (mass w)^2 / 25 < energy (take114_10 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap10, mass10, h⟩)
  have bad11 : (mass w)^2 / 25 < energy (take114_11 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap11, mass11, h⟩)
  have bad12 : (mass w)^2 / 25 < energy (take114_12 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap12, mass12, h⟩)
  have bad13 : (mass w)^2 / 25 < energy (take114_13 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap13, mass13, h⟩)
  have bad14 : (mass w)^2 / 25 < energy (take114_14 w) :=
    lt_of_not_ge (fun h => fail ⟨_, cap14, mass14, h⟩)
  linarith only [average, bad0, bad1, bad2, bad3, bad4, bad5, bad6, bad7, bad8, bad9, bad10, bad11, bad12, bad13, bad14]
#print axioms cell114
end E128Session82f0.QFull
